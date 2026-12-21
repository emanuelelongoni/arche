# Level-0 commission, round 2: atoms for the uniform-fibres inquiry

**Status: 21 December 2026. A triage, not a review, and not yet accepted by the owner.** The seven developments of the first inquiry each filed one issue of atom requests (543, 544, 545, 546, 552, 554, 556). Astra triaged all of them in one read-only run against this branch, searching the catalogue independently of the requesters, and then one late request in an addendum. The report is reproduced below unedited, addendum last. Astra ran no builds, validators or replays.

How to read it: Part A lists the atoms to write (W01 to W39, and W40 onwards in the addendum), Part B the edits to existing atoms (E01 to E54), Part C the requests declined or already served, Part D the doubts. Where the addendum changes a count or an entry, the addendum wins.

Two things have changed since Astra read the branch, and they override Parts D1 and D2:

- **The schema now holds the contract's fields.** `title`, `gist`, `parts`, `hypotheses`, technique `span`, `grain`, `components`, `exercises`, `cue` and `difficulty` are in `schema/atom.schema.json` and checked by the validator. Write them as [library/CONTRACT.md](../../library/CONTRACT.md) describes. Where this report says a technique's "parts", the field is `components`.
- **All eight developments are on this branch**, under `library/developments/`, with their checks and proof-structure sidecars. Search them here before retiring or splitting an ID.

---

Astra triage of atom requests at a23834d57591553fdc73c0d6d6f46f166287021c

# Summary

I recommend commissioning **39 items of new mathematical content**, including several extractions of mathematics currently buried in proofs. The most important corrections concern the normality condition in #544 A4, the multiplication fibres in #552 item 2, the interpretation of the product formula in #554 B4, and the fixing-pair construction in #556 B2.

| Issue | Development | WRITE | USE EXISTING | MERGE | DECLINE | DO | SPLIT–MERGE | DECLINE edit |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| #543 | hk-size | 3 | 1 | 0 | 0 | 11 | 1 | 0 |
| #544 | double-cosets | 7 | 2 | 0 | 0 | 13 | 1 | 0 |
| #545 | orbit-map | 7 | 1 | 0 | 0 | 11 | 0 | 1 |
| #546 | lagrange | 4 | 0 | 0 | 0 | 11 | 1 | 0 |
| #552 | torsors | 6 | 1 | 0 | 0 | 8 | 2 | 0 |
| #554 | index | 8 | 0 | 1 | 0 | 11 | 1 | 0 |
| #556 | burnside | 4 | 1 | 0 | 0 | 7 | 0 | 0 |
| **Total** | | **39** | **6** | **1** | **0** | **72** | **6** | **1** |

**Counting convention.** Counts are decisions on requests, before consolidation across issues. I separate independently useful conclusions in #544 A3 and techniques in #554 B6. I count the alternative solution in #544 B8 as new work, the new assertions requested in #552 items 9 and 10 and #554 A3 as new work, and the four relation requests in #544 C individually. A requested result corrected to a true statement counts under the accepted outcome. Companion proofs, witnesses and structural extractions do not inflate the WRITE count. The E numbers below consolidate overlapping edit requests.

## Scope of the review

I read the seven saved issues, the repository instructions, the atom README and schema, the change-request proposal and the second gluing contract. I searched the 21,594 atom files in this checkout, including problems and solutions, inspected nearby targets and the migration records, and checked the open GitHub searches. The open PR search returned the seven development PRs, the inquiry umbrella and two broader PRs. The open `atom-request` label search returned no issues. The saved requests are therefore the basis of the cross-issue comparison.

Only `dev.grp.cosets.product-formula.ambiguity` is present under `library/developments` in this checkout. I distinguish actual local callers from the seven requesting developments throughout.

I have made no changes, posted nothing, and run no builds, validators or computational replays. The mathematical judgments below are a triage assessment. In particular, a declaration read in Lean is not a successful fresh Lean check.

## Reading the specifications

For compactness, the following are exact ID-prefix abbreviations throughout this report. They expand mechanically, including in the lists of callers.

| Prefix | Expansion |
|---|---|
| `C.` | `grp.cosets.` |
| `A.` | `grp.actions.` |
| `H.` | `grp.homs.` |
| `O.` | `grp.order.` |
| `F.` | `grp.foundations.` |
| `P.` | `grp.products.` |
| `Z.` | `grp.zoo.` |
| `T.` | `tech.` |
| `x.C.`, `x.A.`, `x.T.` | `x.grp.cosets.`, `x.grp.actions.`, `x.tech.` |

The development names in the table identify the full requesting IDs as follows.

| Short name | Development ID |
|---|---|
| hk-size | `dev.grp.cosets.product-formula.size` |
| double-cosets | `dev.grp.cosets.double-cosets.count` |
| orbit-map | `dev.grp.actions.orbit-map.fibres-are-cosets` |
| lagrange | `dev.grp.cosets.lagrange.equal-cosets` |
| torsors | `dev.grp.actions.torsors.fibre-of-multiplication` |
| index | `dev.grp.cosets.product-formula.without-finiteness` |
| burnside | `dev.grp.actions.burnside.counting-orbits` |

**Common writing instructions for Part A.** The proposed IDs in bold are new. All other IDs used as existing neighbours are catalogue IDs. Each statement is to receive a separate proof with ID `<statement-id>.proof-<route>` using the route specified below. Its `proves` is exactly that statement. A new proof of an existing statement names that existing target explicitly. Examples and explanations carry `about` where indicated. Each proof requires its statement at `read`, in addition to the stated mathematical prerequisites. A witness requires its claim at `read`.

The prerequisite pairs below use the proposed seven-word vocabulary. Reading the definitions of the objects explicitly introduced is implicit when those definitions are already included in the listed prerequisites.

Each new record should have a title, gist, independently readable body, tagged references and an identifiable source. Proofs need declarative step outputs, hypothesis uses and technique spans. Techniques need a cue, grain, ordered constituent moves where applicable, prerequisites and real occurrences. All remain drafts. The schema currently requires a compatibility solution for several of these fields, discussed in Part D.

Evidence abbreviations:

- **L** — Lean certificate required, following the specified argument.
- **S** — Sage replay required for the concrete finite data.
- **L/S** — both.
- **—** — no independent proof or finite calculation is being claimed. Mathematical assertions used by the record must be supported by their own targets.

# Part A. Atoms to write

## Techniques

### W01. **`tech.trivialise-uniform-fibres`**

**#546 item 15 · lagrange.** Technique, `techniques`, strategy.

Given \(f:X\to Y\), a set \(D\) and a specified family of bijections \(\beta_y:f^{-1}(y)\to D\) for \(y\in f(X)\), construct
\[
x\longmapsto(f(x),\beta_{f(x)}(x)).
\]
Recover \(x\) by \(\beta_y^{-1}(d)\). Distinguish being given the family from choosing one. No finiteness is needed.

- Requires `(O.uniform-fibres, apply)`, `(O.kernel-of-a-map, read)`.
- `uses` O.uniform-fibres part 1, `contrasts-with` T.count-by-fibres, `catalogue-instance` C.index-multiplicative.proof-refine-the-partition and A.sections-of-a-family-of-torsors.proof-measure-against-one-section.
- Nearest three — O.uniform-fibres, T.count-by-fibres, T.partition-and-compare-sizes. None is the choice-dependent construction as a reusable strategy.
- Evidence — **—**. The underpinning bijection is already a statement.

### W02. **`tech.absorb-a-subgroup-element`**

**#546 item 16 · lagrange.** Technique, `techniques`, move.

For \(H\le G\), \(h\in H\), replace \(ahH\) by \(aH\), or \(Hha\) by \(Ha\). Give both inclusions of \(hH=H\). Closure under products gives one, and \(k=h(h^{-1}k)\) gives the other using inverses.

- Requires `(F.subgroup, apply)`, `(C.set-product-laws, apply)`.
- `uses` C.set-product-laws rule 5, `catalogue-instance` C.coset-equality.proof-absorb-into-h and C.index-multiplicative.proof-refine-the-partition, `confusable-with` T.turn-coset-equality-into-membership.
- Nearest three — C.set-product-laws, C.set-product-laws.proof-unwind-the-definitions, C.coset-equality.proof-absorb-into-h.
- Evidence — **—**. The existing proof of rule 5 already gives the two inclusions explicitly. Do not commission another proof of that rule.

### W03. **`tech.separate-the-subgroup-factors`**

**#544 A5 · double-cosets.** Also wanted by the existing ambiguity development. Technique, `techniques`, tactic.

From
\[
hgk=h'gk'
\]
with \(h,h'\in H\), \(k,k'\in K\), isolate
\[
h^{-1}h'=g(kk'^{-1})g^{-1}\in H\cap gKg^{-1}.
\]
Recover the second pair from the first and the correction factor. Include \(g=e\) as the untwisted case. The order of multiplication matters.

- Requires `(F.subgroup, apply)`, `(F.inverse-of-product, apply)`, `(C.conjugate-subgroup, read)`.
- `catalogue-instance` C.product-fibres.proof-solve-for-the-overlap and C.double-coset-fibres.proof-solve-for-the-overlap, `same-idea-as` T.fibres-are-cosets only with an explanation of the common operation of comparing two solutions.
- Nearest three — C.product-fibres.proof-solve-for-the-overlap, C.double-coset-fibres.proof-solve-for-the-overlap, T.evaluate-a-product-two-ways.
- Evidence — **—**. The existing proofs carry the algebra.

### W04. **`tech.test-a-subgroup-product-by-its-size`**

**#543 item 14 · hk-size.** Technique, `techniques`, strategy.

For \(H,K\le G\) with \(G\) finite, compute \(n=|H||K|/|H\cap K|\). If \(n\nmid |G|\), reject subgrouphood. If \(n=|G|\), conclude \(HK=G\). A proper divisor alone supplies no general sufficient condition. Continue with the permutability test.

Do not assert that every arithmetically possible proper divisor occurs in both kinds of example. An instructive comparison uses the same \(D_4\), the same orders \(2,2\), and trivial intersection. The reflection pairs \(\langle s\rangle,\langle sr^2\rangle\) and \(\langle s\rangle,\langle sr\rangle\) give opposite outcomes.

- Requires `(C.product-formula, apply)`, `(C.lagrange, apply)`, `(C.product-is-subgroup, apply)`.
- `uses` C.factorisation-criterion's finite successor, `contrasts-with` C.false-product-size-divides-means-subgroup, `catalogue-instance` C.eg-products-in-s3 and x.C.product-of-subgroups.01.solution.
- Nearest three — C.false-product-size-divides-means-subgroup, C.eg-products-in-s3, T.compare-sizes-to-force-equality.
- Evidence — **S** for the paired example. A general proof certificate is due if the implications are reintroduced as independent statements.

### W05. **`tech.bound-a-subgroup-intersection-by-orders`**

**#543 item 15 · hk-size.** Technique, `techniques`, strategy.

For subgroups of a finite group, enumerate possible positive divisors \(d\) of \(\gcd(|H|,|K|)\) satisfying
\[
d\ge |H||K|/|G|.
\]
A unique candidate determines the intersection order. Equality at the lower bound forces \(HK=G\). For orders \(6,10,30\), \(d=2\).

- Requires `(C.intersection-lower-bound, apply)`, `(C.coprime-orders-meet-trivially, apply)`, `(C.product-formula, apply)`.
- `uses` T.product-set-too-big, `catalogue-instance` x.C.product-of-subgroups.12.solution, `contrasts-with` T.squeeze-by-coprime-divisibility.
- Nearest three — C.coprime-orders-meet-trivially, C.intersection-lower-bound, x.C.product-of-subgroups.12.solution. The first already includes the gcd divisibility conclusion.
- Evidence — **S** for any exhibited group. Pure arithmetic here needs no fresh general theorem.

### W06. **`tech.determine-an-equivariant-map-at-one-point`**

**#552 item 4 · torsors.** Technique, `techniques`, move.

For a nonempty transitive \(G\)-set \(X\) and equivariant \(f,f':X\to Y\), agreement at \(x_0\) implies agreement everywhere by evaluating at \(gx_0\). To construct a map with a prescribed value \(y\), additionally check \(G_{x_0}\le G_y\). Transitivity alone does not permit arbitrary prescribed values.

- Requires `(A.transitive-action, apply)`, `(A.equivariant-map, apply)`.
- `catalogue-instance` A.torsor-choice-of-origin.proof-compare-orbit-maps, `uses` A.maps-between-coset-spaces, `confusable-with` T.pin-down-a-map-by-generator-images.
- Nearest three — A.maps-between-coset-spaces, A.torsor-choice-of-origin.proof-compare-orbit-maps, T.pin-down-a-map-by-generator-images.
- Evidence — **—** for the technique. The existing Lean `Torsors.equivariant_ext` concerns equivariant endomorphisms; it does not by itself certify arbitrary codomains.

### W07. **`tech.factor-an-index-through-a-subgroup`**

**#554 B6, first move · index.** Technique, `techniques`, strategy.

Given \(K\le H\le G\), express \([G:K]\) as \([G:H][H:K]\). Choose the intermediate subgroup to make one factor known and the other accessible to an injection or divisibility argument. Include cardinal products and the finite-index conditions needed before cancellation.

- Requires `(C.index, read)`, `(C.index-multiplicative, apply)`.
- `catalogue-instance` C.poincare.proof-tower-then-inject and C.index-of-intersection-divides.proof-two-towers, `contrasts-with` T.bound-the-index-of-an-intersection.
- Nearest three — C.index-multiplicative, C.poincare.proof-tower-then-inject, T.bound-the-index-of-an-intersection.
- Evidence — **—**.

### W08. **`tech.invert-a-product-of-subgroups`**

**#554 B6, second move · index.** Technique, `techniques`, move.

For arbitrary subgroups, use the inclusion-preserving involution on subsets \(S\mapsto S^{-1}\) and \((HK)^{-1}=KH\). Transfer an equality or inclusion involving \(HK\), including \(HK=G\) and \(HK\subseteq KH\). Inversion is not generally a group homomorphism.

- Requires `(C.set-product-laws, apply)`, `(F.inverse-of-product, apply)`.
- `catalogue-instance` C.product-is-subgroup.proof-inversion-swaps-the-factors and the inversion successor in E06.
- Nearest three — C.set-product-laws, C.product-is-subgroup.proof-inversion-swaps-the-factors, C.factorisation-criterion.proof-count-and-invert.
- Evidence — **—**.

### W09. **`tech.squeeze-a-common-multiple`**

**#554 B6, third move · index.** Technique, `techniques`, tactic.

For positive integers \(m,n,N\) with \(\gcd(m,n)=1\), \(m\mid N\), \(n\mid N\), \(N\le mn\), infer \(N=mn\). Write \(N=mt\), obtain \(n\mid t\) using coprimality, then use positivity. More generally the lower bound is \(\operatorname{lcm}(m,n)\).

- Requires `(C.index-multiplicative, apply)` for the principal occurrence and elementary integer divisibility. The latter needs an appropriate arithmetic prerequisite if a live one is available.
- `catalogue-instance` C.coprime-indices.proof-both-indices-divide, `contrasts-with` T.squeeze-by-coprime-divisibility.
- Nearest three — T.squeeze-by-coprime-divisibility, C.coprime-indices.proof-both-indices-divide, x.C.product-of-subgroups.17.solution.
- Evidence — **—** for the technique. The indicated proof has a matching Lean route.

### W10. **`tech.reduce-an-additive-identity-to-one-orbit`**

**#556 B4 · burnside.** Technique, `techniques`, strategy.

For functions of finite \(G\)-sets additive under invariant disjoint unions, prove their equality on transitive \(G\)-sets and sum over orbits. Check the empty set as well. If a quantity is an average over the group, the denominator must be common to all pieces.

- Requires `(A.decomposition-into-transitive-actions, apply)`, `(A.orbits-partition, apply)`.
- `catalogue-instance` A.orbit-counting.proof-reduce-to-one-orbit, `confusable-with` T.sum-over-orbits, `uses` T.count-two-ways in the Burnside occurrence.
- Nearest three — T.sum-over-orbits, A.orbit-counting.proof-reduce-to-one-orbit, A.decomposition-into-transitive-actions.
- Evidence — **—**.

## Cosets

### W11. **`grp.cosets.coset-map`**

**#546 item 13 · lagrange.** Definition, `cosets`.

For a group \(G\) and \(H\le G\), define the surjective set map \(\pi_H:G\to G/H\), \(g\mapsto gH\). Include the independently addressable fibre statement **`grp.cosets.coset-map-fibres`**, with
\[
\pi_H^{-1}(\{aH\})=aH\qquad(a\in G).
\]
No normality is assumed.

- Proof `proof-coset-equality` uses \(gH=aH\iff g\in aH\).
- Requires `(C.coset-space, read)`, `(C.coset-equality, apply)`, `(O.kernel-of-a-map, read)`.
- Definition `about` C.coset-space, statement `specialises` O.kernel-of-a-map, `illuminates` C.coset-partitions and `contrasts-with` C.quotient-group.
- Nearest three — C.coset-space, A.coset-action, T.count-by-fibres. The third already describes this map and its fibres as an occurrence.
- Evidence — **L** for the fibre statement.

### W12. **`grp.cosets.coset-map-through-a-subgroup`**

**#546 item 14 · lagrange; #554 B3 · index.** Statement, `cosets`.

For \(K\le H\le G\),
\[
\rho:G/K\longrightarrow G/H,\qquad gK\longmapsto gH
\]
is well defined and onto. Its fibre over \(gH\) is the set of \(K\)-cosets contained in \(gH\). The map \(hK\mapsto ghK\) from \(H/K\) to this fibre is a bijection. Its inverse is translation by \(g^{-1}\). The fibre is canonical; its displayed parametrisation generally depends on the representative \(g\).

- Proof `proof-translate-the-fibre` checks representative independence, image, inverse.
- Requires `(C.coset-equality, apply)`, `(C.coset-space, read)`, `(C.set-product-laws, apply)`.
- `specialises` A.maps-between-coset-spaces part 3, `illuminates` C.index-multiplicative and its refining proof.
- Nearest three — A.maps-between-coset-spaces, x.A.actions-on-cosets.13.solution, C.index-multiplicative.proof-refine-the-partition. The solution contains a more general equivariant-fibre argument but assumes finite index for its count.
- Evidence — **L**.

**Dependent work for the same commission.** Add `grp.cosets.index-multiplicative.proof-uniform-fibres`, proving C.index-multiplicative via W12 and O.uniform-fibres part 1. Its prerequisites are `(W12, apply)`, `(O.uniform-fibres, apply)`, `(O.axiom-of-choice, apply)` when simultaneous choices are made. Include the finite equivalence, iterated tower and trivial-subgroup conclusions of the existing target. **L**.

Expand the existing tower comparison rather than create a separate comparison. With representatives \(\sigma(C)\), the refining proof's \(\Phi(C,hK)=\sigma(C)hK\) is exactly the inverse of the uniform-fibres bijection. For #554 B3 take \(K\) in W12 to be \(H\cap K\) in the Poincaré notation. The occupied cells in every row are consequently in bijection with \(H/(H\cap K)\). See E22.

### W13. **`grp.cosets.eg-product-cosets-in-z12`**

**#543 item 13 · hk-size.** Example, `cosets`, `about` C.product-formula.

In \(\mathbb Z/12\), take \(H=\langle2\rangle\), \(K=\langle3\rangle\). Show the three rows
\[
\begin{array}{c|c}
\text{representatives in }H&\text{elements of the coset}\\\hline
0,6&0,3,6,9\\
2,8&2,5,8,11\\
4,10&1,4,7,10
\end{array}
\]
and identify \(H\cap K=\{0,6\}\). Count \(3\cdot4=6\cdot4/2=12\).

- Requires `(C.coset-equality, apply)`, `(C.set-product, read)`, `(C.product-formula, recognise)`.
- `example-of` C.product-formula, `illuminates` C.product-formula.proof-count-cosets-of-k-in-hk steps 3–5.
- Nearest three — C.product-formula.proof-count-cosets-of-k-in-hk, C.eg-d4-product-of-normal-abelian, x.C.cosets.01.
- Evidence — **L/S**. The optional dihedral version can instead be an additional part of C.eg-d4-product-of-normal-abelian.

### W14. **`grp.cosets.index-of-intersection-onto`**

**#554 A3 · index.** Statement, `cosets`.

For any group and subgroups \(H,K\), the canonical injection
\[
\varphi:H/(H\cap K)\to G/K,\qquad h(H\cap K)\mapsto hK
\]
is surjective, equivalently bijective, exactly when \(HK=G\).

- Proof `proof-identify-the-image` uses the image description of C.index-of-intersection and the covering property of the cosets of \(K\). No cardinal cancellation.
- Requires `(C.index-of-intersection, apply)`, `(C.coset-partitions, apply)`, `(C.set-product, read)`.
- `implies-in-context` C.index-of-intersection's finite equality criterion, `equivalent-to` A.transitive-subgroup-factorisation part 3 in the coset action.
- Nearest three — C.index-of-intersection.proof-inject-cosets, C.index-of-intersection, A.transitive-subgroup-factorisation.
- Evidence — **L**, already supplied for this conclusion by `Poincare.cosetsInsideFirstSubgroupOntoIff`. Retain the old assertion and give this stronger assertion a new ID.

### W15. **`grp.cosets.false-relative-index-equality-without-finiteness`**

**#554 B1 · index.** Refuted claim, `cosets`, and **`.witness`**, witness, `refutes` the new claim.

Claim that for arbitrary subgroups the cardinal equality \([H:H\cap K]=[G:K]\) forces \(HK=G\). Witness \(G=\mathbb Z\), \(H=2\mathbb Z\), \(K=\{0\}\). Both indices are \(\aleph_0\). The canonical injection misses every odd singleton and \(H+K=2\mathbb Z\).

- Requires `(C.index, read)`, `(C.index-of-intersection, apply)`, `(W14, apply)`.
- `contrasts-with` C.false-equality-criterion-infinite-index and T.compare-sizes-to-force-equality. Link T.test-against-infinite-groups.
- Nearest three — C.false-equality-criterion-infinite-index.witness, C.index-of-intersection, C.eg-infinite-index.
- Evidence — **L** for the general cardinal witness and non-surjectivity. No finite replay can establish the infinite cardinal claim.

### W16. **`grp.cosets.coset-pair-map-onto`**

**#554 B2 · index.** Statement, `cosets`.

For \(H,K\le G\), the canonical injection
\[
\psi:G/(H\cap K)\longrightarrow G/H\times G/K
\]
sending \(g(H\cap K)\) to \((gH,gK)\) has image the pairs \((aH,bK)\) satisfying \(a^{-1}b\in HK\). In particular it is surjective exactly when \(HK=G\), with no finiteness assumption.

- Proof `proof-meeting-cosets` identifies membership in the image with nonempty intersection and takes \(a=e\) for necessity.
- Requires `(C.intersection-of-cosets, apply)`, `(C.coset-equality, apply)`.
- `equivalent-to` W14 as surjectivity criteria, `implies-in-context` C.index-of-intersection-equality when both indices are finite.
- Nearest three — C.index-of-intersection-equality.proof-onto-pairs, C.pair-4z-6z-and-3z-4z, x.C.poincare.08.solution.
- Evidence — **L**. The existing Lean `cosetPairInImageIffMeet` is an intermediate result. The unrestricted final equivalence still needs a declaration.

### W17. **`grp.cosets.product-formula-orders-and-indices`**

**#554 B4 · index.** Comparison, `cosets`, `about` C.product-formula.

For finite \(G\), set \(I=H\cap K\). Give the exact dictionary
\[
\frac{[G:H][G:K]}{[G:I]}=\frac{|G|}{|HK|}.
\]
Consequently the Poincaré inequality and its equality case are respectively \(|HK|\le |G|\) and \(|HK|=|G|\). When \(HK\) is a subgroup, the right side is the subgroup index \([G:HK]\).

**Correction.** The ratio can be an integer even if \(HK\) is not a subgroup. The \(D_4\) witness in #543 proves this. What requires subgrouphood is interpreting it as the index of the particular subset \(HK\). Do not assert an equivalence between numerical divisibility and subgrouphood.

Compare the two coprimality theorems using \(C_{30}\). Subgroups of orders \(2,3\) have indices \(15,10\), trivial intersection, and product order \(6\). Subgroups of orders \(6,10\) have indices \(5,3\), intersection order \(2\), and product order \(30\).

- Requires `(C.product-formula, apply)`, `(C.lagrange, apply)`, `(C.poincare, apply)`, `(C.coprime-indices, apply)`, `(C.coprime-orders-meet-trivially, apply)`.
- `illuminates` C.index-of-intersection-divides and C.index-of-intersection-equality, `contrasts-with` C.false-product-size-divides-means-subgroup.
- Nearest three — x.C.poincare.04.solution, C.index-of-intersection-divides, C.intersection-lower-bound.
- Evidence — **L/S**, including the exact dictionary and both cyclic examples.

### W18. **`grp.cosets.eg-product-in-the-infinite-dihedral-group`**

**#554 B5 · index.** Example, `cosets`, `about` C.product-formula.

Use Z.infinite-dihedral's integer model \(s(x)=-x,\ t(x)=1-x\), extended to real isometries if desired. Set \(H=\langle s\rangle\), \(K=\langle t\rangle\). Their intersection is trivial, \(HK=\{1,s,t,st\}\), and \(st(x)=x-1\) has infinite order. In particular \((st)^2\notin HK\).

- Requires `(Z.infinite-dihedral, read)`, `(C.product-formula, apply)`, `(F.subgroup, apply)`.
- `example-of` C.finite-subgroup-product-cardinality, `non-example-of` subgrouphood via C.product-is-subgroup, `illuminates` T.test-against-infinite-groups.
- Nearest three — Z.infinite-dihedral, Z.infinite-dihedral-models, C.finite-subgroup-product-cardinality.
- Evidence — **L/S**, with the replay restricted to the explicit maps and finite product set.

### W19. **`grp.cosets.double-coset-overlap-conjugate`**

**#544 A2 · double-cosets.** Statement, `cosets`.

For \(H,K\le G\), \(g\in G\), \(a\in H\), \(b\in K\), write \(I_g=H\cap gKg^{-1}\). Then \(I_{agb}=aI_ga^{-1}\). Hence the \(H\)-conjugacy class, cardinality and index in \(H\) of \(I_g\) are independent of the representative of \(HgK\).

- Proof `proof-conjugate-the-intersection` uses \(bKb^{-1}=K\), \(aHa^{-1}=H\), and preservation of intersections. Give the stabiliser interpretation as an alternative explanation.
- Requires `(C.conjugate-subgroup, read)`, `(C.conjugation-respects-meets-and-joins, apply)`, `(C.double-coset, read)`.
- `specialises` A.stabilisers-conjugate through A.orbits-on-cosets-are-double-cosets, `illuminates` C.double-coset-counting.
- Nearest three — A.stabilisers-conjugate, A.orbits-on-cosets-are-double-cosets, C.conjugation-respects-meets-and-joins.
- Evidence — **L**. This establishes representative independence. It does not assert that the subgroup must vary.

### W20. **`grp.cosets.double-coset-size-divisibility`**

**#544 A3, arithmetic part · double-cosets.** Statement, `cosets`.

For finite subgroups \(H,K\) of any group and \(g\in G\),
\[
\operatorname{lcm}(|H|,|K|)\mid |HgK|\mid |H||K|.
\]
No assumption on the order of the ambient group.

- Proof `proof-divide-by-the-overlap` uses \(|I_g|\mid |H|\) and \(|I_g|\mid |K|\) and the existing size formula.
- Requires `(C.double-coset-fibres, apply)`, `(C.lagrange, apply)`, `(C.conjugation-preserves-structure, apply)`.
- `contrasts-with` C.false-double-coset-size-divides-order, `specialises` C.double-coset-fibres.
- Nearest three — C.double-coset-fibres, x.A.actions-on-cosets.07.solution, C.false-double-coset-size-divides-order.
- Evidence — **L**.

### W21. **`grp.cosets.double-coset-coprime-orders`**

**#544 A3, coprime part · double-cosets.** Statement, `cosets`.

For finite subgroups of relatively prime orders, every \(g\in G\) satisfies \(H\cap gKg^{-1}=\{e\}\). Consequently \((h,k)\mapsto hgk\) is bijective onto \(HgK\), which has \(|H||K|\) elements.

- Proof `proof-trivial-overlap` applies the coprime intersection theorem to \(H,gKg^{-1}\) and the fibre description.
- Requires `(C.coprime-order-intersection, apply)`, `(C.conjugation-preserves-structure, apply)`, `(C.double-coset-fibres, apply)`.
- `specialises` W20 and C.double-coset-fibres.
- Nearest three — C.coprime-order-intersection, C.double-coset-fibres, C.trivial-intersection-product-size.
- Evidence — **L**.

### W22. **`grp.cosets.double-cosets-with-a-normal-factor`**

**#544 A3, normal part · double-cosets.** Statement, `cosets`.

For \(H,K\le G\):

- If \(H\trianglelefteq G\), then \(HK\le G\) and \(HgK=gHK\).
- If \(K\trianglelefteq G\), then \(HK\le G\) and \(HgK=HKg\).

In either case all double cosets are equipotent with \(HK\), including in infinite groups.

- Proof `proof-move-the-normal-factor` uses normality on the appropriate side, then translation.
- Requires `(C.subgroup-times-normal, apply)`, `(C.normal-subgroup-equivalences, apply)`, `(C.cosets-same-size, apply)`.
- `illuminates` A.normal-subgroup-orbits-equal-size for normal \(H\) on \(G/K\), with an exchanged or right-action interpretation for normal \(K\).
- Nearest three — C.subgroup-times-normal, C.double-coset-fibres, A.normal-subgroup-orbits-equal-size.
- Evidence — **L**.

## Actions — orbit maps and torsors

### W23. **`grp.actions.transporter-is-right-coset`**

**#545 B1 · orbit-map.** Statement, `actions`.

For a left action of \(G\) on \(X\), \(x\in X\), \(h\in G\), \(y=h\cdot x\),
\[
\{g:g\cdot x=y\}=hG_x=G_yh.
\]

- Proof `proof-conjugate-the-stabiliser` uses \(G_y=hG_xh^{-1}\) and the left-coset description.
- Requires `(A.transporter-is-coset, apply)`, `(A.stabilisers-conjugate, apply)`, `(C.coset, read)`.
- `equivalent-to` the appropriate transporter description with conjugacy, `contrasts-with` T.fibres-are-cosets.false-a-right-coset-of-the-stabiliser.
- Nearest three — A.transporter-is-coset, A.eg-cosets-and-transporters-are-torsors, T.fibres-are-cosets.false-a-right-coset-of-the-stabiliser.witness.
- Evidence — **L**. The conclusion is already in two bodies, but a standalone statement is justified.

### W24. **`grp.actions.homomorphism-as-orbit-map`**

**#545 B2 · orbit-map.** Statement, `actions`.

For a group homomorphism \(f:G\to H\), the formula \(g\cdot y=f(g)y\) defines a left action on the underlying set of \(H\), and \(\omega_{e_H}=f\), \(G_{e_H}=\ker f\).

An orbit map at a point with nonnormal stabiliser cannot be a homomorphism to a group structure on its target. If it were, the image of \(e_G\) would be that group's identity, and its kernel would be \(G_x\).

- Proof `proof-translate-through-the-homomorphism` verifies the two laws, evaluates at the identity, and applies kernel normality.
- Requires `(H.homomorphism, apply)`, `(A.action, apply)`, `(A.orbit-map, read)`, `(H.kernel-normal, apply)`.
- `specialises` A.transporter-is-coset to H.fibres-of-homomorphism.
- Nearest three — A.orbit-map, H.fibres-of-homomorphism, A.kernel-is-intersection-of-stabilisers.
- Evidence — **L**.

### W25. **`grp.actions.homomorphism-and-orbit-map-fibres`**

**#545 B3 · orbit-map.** Comparison, `actions`, `about` A.transporter-is-coset.

Match the two arguments on \(a,b\in G\):
\[
f(a)=f(b)\iff a^{-1}b\in\ker f,\qquad
a\cdot x=b\cdot x\iff a^{-1}b\in G_x.
\]
Compare preservation of multiplication with equivariance \(\omega_x(hg)=h\cdot\omega_x(g)\). Use W24 to exhibit the specialisation and W23 to explain the different right-coset descriptions. Kernel normality permits the same subgroup on both sides. A point stabiliser need not be normal.

- Requires `(W23, apply)`, `(W24, apply)`, `(H.fibres-of-homomorphism, apply)`, `(A.transporter-is-coset.proof-translate-back, explain)`.
- `same-idea-as` T.fibres-are-cosets, `illuminates` both fibre theorems.
- Nearest three — H.fibres-of-homomorphism, A.transporter-is-coset.proof-translate-back, T.fibres-are-cosets.
- Evidence — **L** for the displayed correspondence and specialisation. No finite computation is necessary.

### W26. **`grp.actions.eg-orbit-map-at-a-transposition`**

**#545 B4 · orbit-map.** Example, `actions`, `about` A.orbit-map.

For conjugation in \(S_3\) at \(t=(1\,2)\), the map \(g\mapsto gtg^{-1}\) sends \(e\) to \(t\), and therefore is not a group homomorphism. Its image is the three transpositions. Its fibres are the left cosets of \(\{e,t\}\). Exhibit representatives \(e,(1\,3),(2\,3)\), with images \((1\,2),(2\,3),(1\,3)\) respectively.

- Requires `(A.conjugation-action, read)`, `(A.eg-conjugation-in-s3, apply)`, `(A.conjugator-fibre, apply)`, `(H.homomorphism, recognise)`.
- `example-of` A.orbit-map and A.conjugator-fibre, `contrasts-with` W24.
- Nearest three — A.eg-conjugation-in-s3, A.conjugator-fibre, A.eg-conjugacy-class-as-coset-space.
- Evidence — **L/S**.

### W27. **`grp.actions.orbit-map-through-transporters`**

**#545 B5 · orbit-map.** Statement, `actions`.

For a left action, \(x\in X\), and a given family \(h_y\cdot x=y\) for \(y\in G\cdot x\),
\[
g\longmapsto(g\cdot x,h_{g\cdot x}^{-1}g)
\]
is a bijection \(G\to(G\cdot x)\times G_x\) with inverse \((y,k)\mapsto h_yk\). The elements \(h_y\) constitute a left transversal of \(G_x\). Different transporters give different coordinate maps. Choice is unnecessary when the family is given.

- Proof `proof-measure-against-a-transporter` checks both compositions and the coset correspondence.
- Requires `(A.transporter-is-coset, apply)`, `(O.uniform-fibres, apply)`, `(C.transversal-unique-factorisation, apply)`.
- `specialises` O.uniform-fibres part 1, `same-idea-as` C.transversal-unique-factorisation, `illuminates` A.orbit-stabiliser-finite-count.
- Nearest three — C.transversal-unique-factorisation, A.sections-of-a-family-of-torsors, A.orbit-stabiliser-bijection.
- Evidence — **L**.

### W28. **`grp.cosets.lagrange.proof-action-on-the-coset-space`**

**#545 B6 · orbit-map.** Proof, `cosets`, `proves` C.lagrange. Placed here because the route depends on actions.

For finite \(G\), let \(G\) act on \(G/H\). The orbit of \(H\) is the whole coset space and its stabiliser is \(H\). Invoke the fibre-counting proof of finite orbit–stabiliser to obtain \(|G|=[G:H]|H|\), deduce divisibility and the quotient formula, then apply inversion for the number of right cosets. If retaining the introductory congruence in the target, discharge it with C.coset-equality and C.coset-partitions.

- Requires `(A.coset-action, apply)`, `(A.orbit-stabiliser.proof-count-fibres, reconstruct)`, `(A.orbit-stabiliser-finite-count, apply)`, `(C.left-right-bijection, apply)`.
- `same-idea-as` C.lagrange.proof-cosets-equal-size, `contrasts-with` C.lagrange.proof-free-action.
- Nearest three — C.lagrange.proof-free-action, A.orbit-stabiliser.proof-count-fibres.comparison, A.lagrange-and-orbit-stabiliser-which-proves-which.
- Evidence — **L**. The proof must not use a finite orbit–stabiliser argument that itself uses Lagrange.

### W29. **`grp.actions.monoid-orbit-and-stabiliser`**

**#545 B7 · orbit-map.** Definition, `actions`.

For a monoid \(M\) acting on \(X\) on the left with identity and multiplication laws, define \(Mx=\{m\cdot x:m\in M\}\) and \(M_x=\{m:m\cdot x=x\}\). The stabiliser is a submonoid. The expression “orbit” here denotes the forward orbit. Forward orbits need not partition \(X\).

- Requires `(cat.graphs.monoid-action, read)`, `(A.orbit, read)`, `(A.stabiliser, read)`.
- `generalises` the corresponding group definitions, `illuminates` A.false-monoid-orbit-stabiliser and A.false-monoid-acts-by-permutations.
- Nearest three — cat.graphs.monoid-action, A.false-monoid-orbit-stabiliser, A.false-monoid-acts-by-permutations.
- Evidence — **L** for the submonoid assertion if retained as a proved consequence. No duplicate definition of an \(M\)-set.

### W30. **`grp.actions.torsor-difference-laws`**

**#552 item 9 · torsors.** Statement, `actions`.

For a left \(G\)-torsor \(X\) and \(\delta(y,x)\cdot x=y\), prove
\[
\delta(z,y)\delta(y,x)=\delta(z,x),\qquad
\delta(x,y)=\delta(y,x)^{-1},
\]
and, for \(a,b\in G\),
\[
\delta(a\cdot y,b\cdot x)=a\delta(y,x)b^{-1}.
\]
Simultaneous translation conjugates the difference. It does not generally leave it unchanged.

- Proof `proof-uniqueness-of-the-difference` evaluates both sides at the appropriate source point and uses uniqueness.
- Requires `(A.torsor, apply)`, `(A.action, apply)`.
- `illuminates` A.torsor-choice-of-origin and A.eg-expressions-of-a-product-form-a-torsor.
- Nearest three — A.torsor, A.torsor-choice-of-origin, A.eg-expressions-of-a-product-form-a-torsor.
- Evidence — **L**. These assertions extend the definition's current contents, so give them a new ID.

### W31. **`grp.actions.equivariant-automorphisms-act-regularly`**

**#552 item 10(a) · torsors.** Statement, `actions`.

For a left \(G\)-torsor \(X\), evaluation gives a free transitive left action of \(\operatorname{Aut}_G(X)\) on \(X\), commuting with the given \(G\)-action. Equivalently, for every \(x,y\in X\) there is exactly one equivariant automorphism carrying \(x\) to \(y\).

- Proof `proof-determine-by-one-value` uses W06 for uniqueness and \(\Theta_x(\delta(y,x)^{-1})\) for existence.
- Requires `(A.torsor-choice-of-origin, apply)`, `(A.equivariant-map, read)`, `(W06, apply)`.
- `implies-in-context` the change-of-origin interpretation of A.torsor-choice-of-origin, `example-of` A.regular-action.
- Nearest three — A.torsor-choice-of-origin, A.torsor-choice-of-origin.proof-compare-orbit-maps, A.regular-is-the-group-itself.
- Evidence — **L**. Existing `theta` and `classify` support the proof but do not state the resulting regular action.

### W32. **`grp.actions.eg-linear-equation-as-a-torsor`**

**#552 item 1 · torsors.** Example, `actions`, `about` A.torsor.

Let \(T:V\to W\) be linear over a field and \(b\in\operatorname{im}T\). Then \(T^{-1}(\{b\})\) is a torsor under addition by \(\ker T\). Show closure, freeness, and the unique difference \(v'-v\). A chosen solution \(v_0\) parametrises the solutions by \(v_0+\ker T\). For \(b\notin\operatorname{im}T\), the empty fibre is not a torsor under the adopted convention.

- Requires `(A.torsor, apply)`, `(H.fibres-of-homomorphism, apply)`, `(F.abelian-group, read)`. State the needed additive linearity explicitly.
- `example-of` A.torsor and H.fibres-of-homomorphism, `illuminates` A.torsor-choice-of-origin.
- Nearest three — H.fibres-of-homomorphism, A.eg-cosets-and-transporters-are-torsors, A.torsor-choice-of-origin.
- Evidence — **L**. **S** if a finite-field worked equation is included.

### W33. **`grp.actions.product-fibre-is-a-coset-iff-abelian-overlap`**

**#552 item 2 · torsors.** Statement, `actions`.

Let \(H,K\le G\), \(I=H\cap K\), and \(g=hk\in HK\). For the ordinary direct product group \(H\times K\), the following are equivalent:

1. \(F_g=\{(u,v)\in H\times K:uv=g\}\) is a left coset of a subgroup.
2. It is a right coset of a subgroup.
3. \(I\) is abelian.

In particular \(F_e\) is a subgroup exactly when \(I\) is abelian.

**The claim is true.** The indispensable calculation is
\[
F_g=(h,1)\{(x,x^{-1}):x\in I\}(1,k).
\]
Translation on both sides preserves the property of being a coset of some subgroup. As the middle set contains the identity, being a coset is equivalent to being a subgroup. Its multiplication law would require \(x^{-1}y^{-1}=(xy)^{-1}\) for all \(x,y\in I\), precisely commutativity.

- Proof `proof-translate-to-the-antidiagonal` must establish the two-sided translation argument, not silently treat the fibre as the translate by \((h,k)\) of the same fixed subgroup.
- Requires `(P.direct-product, read)`, `(C.product-fibre-inverse, apply)`, `(C.conjugate-of-coset, apply)`, `(F.abelian-group, read)`.
- `contrasts-with` P.multiplication-homomorphism-iff-commute, `illuminates` A.eg-expressions-of-a-product-form-a-torsor.
- Nearest three — C.product-fibre-inverse, P.multiplication-homomorphism-iff-commute, A.eg-expressions-of-a-product-form-a-torsor.
- Evidence — **L/S**. Replay an abelian overlap and a nonabelian overlap, including \(H=K=S_3\). The multiplication map being a homomorphism is substantially stronger.

### W34. **`grp.actions.eg-two-actions-on-a-product-fibre`**

**#552 item 3 · torsors.** Example, `actions`, `about` A.eg-expressions-of-a-product-form-a-torsor.

For \(g\in HK\), \(I=H\cap K\), \(J=H\cap gKg^{-1}\), define
\[
a*(h,k)=(ah,kg^{-1}a^{-1}g),\qquad a\in J.
\]
This is a left action on \(F_g\) commuting with \(x\cdot(h,k)=(hx^{-1},xk)\) for \(x\in I\). It is free and transitive. For \(g=hk\), \(J=hIh^{-1}\).

The explicit unique element taking \((h,k)\) to \((h',k')\) is \(a=h'h^{-1}\). Since \(g^{-1}ag=k'^{-1}k\), its second coordinate is \(k'\). The action homomorphism \(J\to\operatorname{Aut}_I(F_g)\) is an isomorphism by W31 and evaluation at one point.

- Requires `(A.eg-expressions-of-a-product-form-a-torsor, apply)`, `(W19, apply)`, `(W31, apply)`, `(A.equivariant-map, read)`.
- `example-of` W31, `same-idea-as` A.eg-cosets-and-transporters-are-torsors, `illuminates` C.double-coset-fibres.
- Nearest three — A.eg-expressions-of-a-product-form-a-torsor, A.eg-cosets-and-transporters-are-torsors, A.torsor-choice-of-origin.
- Evidence — **L/S**. Include a noncommutative example. The two left actions commute without an assumption of abelianness.

## Actions — double cosets and counting

### W35. **`grp.actions.two-sided-stabiliser`**

**#544 A1 · double-cosets.** Statement, `actions`.

For \(H,K\le G\) acting by \((h,k)\cdot x=hxk^{-1}\), the stabiliser of \(g\) is
\[
\{(x,g^{-1}xg):x\in H\cap gKg^{-1}\}.
\]
Projection to the first coordinate and \(x\mapsto(x,g^{-1}xg)\) are mutually inverse group isomorphisms.

- Proof `proof-solve-the-fixing-equation` derives the second coordinate, checks both subgroup conditions, and verifies multiplication.
- Requires `(A.double-cosets, apply)` after E24, `(A.stabiliser, read)`, `(P.direct-product, read)`, `(C.conjugation-preserves-structure, apply)`.
- `same-idea-as` C.double-coset-fibres with the second-coordinate inversion explained, `illuminates` C.product-formula.proof-orbit-of-h-times-k.
- Nearest three — C.product-formula.proof-orbit-of-h-times-k, A.double-cosets, A.orbits-on-cosets-are-double-cosets.
- Evidence — **L**. The old remark proves the set parametrisation but has a different proof target and does not check the isomorphism.

### W36. **`x.grp.actions.orbit-counting.09.solution-double-coset-sum`**

**#544 A6 and B8 · double-cosets.** Solution, `actions`, `solves` x.A.orbit-counting.09.

Use the double-coset sum and exhibited representatives, with no orbit-counting theorem.

- In \(S_3\), the identity gives size \(2\). For \(g=(1\,3)\) the two order-two groups meet trivially, giving size \(4\). These distinct double cosets exhaust \(6\).
- In \(S_4\), the identity gives size \(8\). For \(g=(2\,3)\), the two stabilisers of pair partitions meet in the Klein four-group consisting of \(e\) and all three double transpositions. The second size is \(64/4=16\). The sum is \(24\).

Requires `(C.double-coset-counting, apply)`, `(C.double-coset-fibres, apply)`, `(C.double-coset, recognise)`. `contrasts-with` x.A.orbit-counting.09.solution.

Nearest three — x.A.orbit-counting.09, x.A.orbit-counting.09.solution, x.T.count-two-ways.09.solution.

Evidence — **L/S**. In each part verify that the exhibited representative is outside the identity double coset. This commission serves A6 without another problem.

### W37. **`grp.actions.sum-of-stabilisers-on-an-orbit`**

**#556 B1 · burnside.** Statement, `actions`.

Let a finite group \(G\) act on any set \(X\) and let \(O\) be one orbit. Then \(O\) is finite and nonempty and
\[
\sum_{y\in O}|G_y|=|G|.
\]

- Proof `proof-equal-stabiliser-orders` obtains \(|G_y|=|G|/|O|\) for each \(y\in O\) and sums. Avoid assuming \(X\) finite.
- Requires `(A.orbit-stabiliser-finite-count, apply)`, `(A.orbit, read)`.
- `illuminates` A.orbit-counting.proof-reduce-to-one-orbit and A.orbit-counting.proof-count-pairs-two-ways, `catalogue-instance` via T.sum-over-orbits.
- Nearest three — x.A.orbit-counting.04, x.A.orbit-counting.04.solution, A.orbit-counting.proof-reduce-to-one-orbit.
- Evidence — **L**. The lesson's `oneOrbitTotal` needs scope comparison before reuse because its domain is a finite transitive action.

### W38. **`grp.actions.fixing-pairs-over-an-orbit`**

**#556 B2 · burnside.** Statement, `actions`.

For a group acting on \(X\), let \(F=\{(g,y):g\cdot y=y\}\). Map it to the orbit set by \((g,y)\mapsto G\cdot y\). For a specified \(x\in O\) and \(t_y\cdot x=y\) for each \(y\in O\), the fibre \(F_O\) is bijective to \(G\) by
\[
(g,y)\longmapsto gt_y.
\]
The inverse sends \(a\) to \((at_{a\cdot x}^{-1},a\cdot x)\).

The construction itself needs no finiteness. For finite \(G,X\) it gives \(|F|=|G|\,|X/G|\).

- Proof `proof-choose-transporters` checks the inverse lands in \(F_O\), both compositions, and the finite count.
- Requires `(A.orbit-map, apply)`, `(A.stabiliser, read)`, `(A.fixing-pairs-count, read)` for the finite occurrence, `(O.uniform-fibres, apply)`.
- `specialises` O.uniform-fibres, `illuminates` W37 and A.orbit-counting.
- Nearest three — A.fixing-pairs-count, A.orbit-counting.proof-count-pairs-two-ways, A.eg-cosets-and-transporters-are-torsors.
- Evidence — **L/S**.

**Required qualifications.** The two ordinary projections need not be uniform. They can be uniform, for example for suitable trivial actions. The transported regular action depends on the bijection. The canonical action \((g,y)\mapsto(aga^{-1},a\cdot y)\) preserves \(F_O\) and need not be transitive. For a nontrivial group acting on one point, the identity is a separate conjugacy orbit. Do not claim that a choice-free regular action is impossible in every instance.

### W39. **`grp.actions.double-cosets-by-orbit-counting.proof-two-sided-action`**

**#556 B3 · burnside.** Proof, `actions`.

For finite \(G\) and \(H,K\le G\), apply Burnside to the action of \(H\times K\) on \(G\). Its fixing pairs are exactly the triples satisfying \(hg=gk\), and \(k=g^{-1}hg\) is uniquely determined when it lies in \(K\). Hence
\[
|H\backslash G/K|
=\frac{|\{(h,g)\in H\times G:g^{-1}hg\in K\}|}{|H||K|}.
\]

The exact `proves` target must be the finite pair-count successor in E34. This proof does not establish the existing theorem's more general first part. Include the fixed-coset numerator equality if the chosen successor includes that assertion.

- Requires `(A.double-cosets, apply)` after E24, `(A.orbit-counting, apply)`, `(W35, apply)`, `(P.direct-product, read)`.
- `same-idea-as` A.double-cosets-by-orbit-counting.proof-count-orbits-on-cosets, with the explicit correspondence between triples and surviving pairs.
- Nearest three — A.double-cosets-by-orbit-counting, A.double-cosets-by-orbit-counting.proof-count-orbits-on-cosets, C.product-formula.proof-orbit-of-h-times-k.
- Evidence — **L**. The existing `DoubleCosetCount.count_pairs` proves the formula by the other route.

# Part B. Edits to make

Unless marked **assertion change**, the following are wording, structure, links, presentation, or evidence metadata. Existing IDs and existing callers remain valid in those cases. The callers named for such edits are the directly affected consumers or places requiring an outgoing-link repair. For splits I give the local incoming caller inventory separately.

## Cosets — definitions, product sets and factorisations

### E01. `grp.cosets.set-product`, `grp.cosets.product-set`, `grp.cosets.product-set-basic-identities`, `grp.cosets.set-product-laws`

**#543 items 1–2 · DO.**

Confirmed. The first definition lacks an introduction of \(G\). The three presentations of the laws have different scopes and numbering.

Make C.set-product the canonical definition, beginning with a group \(G\), with separately headed `products-and-inverse` and `notation-warning` parts. Make C.set-product-laws the canonical numbered statement. Give its existing five rules stable part names `associativity`, `identity`, `inverse`, `translation`, `absorption`.

Keep C.product-set available as an introductory composite during migration. Replace its duplicated portions with tagged references to the definition and laws, retaining its additional information on containment, permuting and factorisation. Keep the four-identity statement C.product-set-basic-identities as a restricted statement, explicitly related to the larger one. Its existing proof must continue to target its exact four identities.

This preserves the existing composite's mathematical coverage and the ambiguity development's reading. Do not mechanically redirect every C.product-set citation to C.set-product, which would lose the laws.

**Callers with body citations needing immediate repair** — C.eg-products-in-s3, C.product-is-subgroup.proof-inversion-swaps-the-factors, C.factorisation-criterion.proof-count-and-invert, C.dedekind-law.proof-chase-an-element, C.join-of-permuting-family.proof-shorten-words, C.join-of-permuting-family.proof-build-up-from-pairs, x.C.product-of-subgroups.03.solution and `.16.solution`.

The ambiguity development displays C.product-set and its check-01 names it. Retain the ID and check target unless that development is migrated in the same change.

### E02. `grp.cosets.product-is-subgroup` and its two proofs

**#543 item 3 · DO.**

Introduce a group \(G\) and \(H,K\le G\). Preserve all five equivalences and the join assertion. Add an addressable core consisting of (a) and (e), with links to C.false-product-is-subgroup and C.false-product-size-divides-means-subgroup.

On `.proof-inversion-swaps-the-factors`, record the existing argument as steps for inversion, necessity, sufficiency, the two inclusions, reverse subgrouphood and the join. The first three must read independently. The body already has most of the logical divisions.

On `.proof-one-step-test`, record the general \(BA\subseteq AB\) lemma, closure under \(xy^{-1}\), reverse inclusion, necessity, exchanged factors and the join. The claim that both proofs cite the numbered product-set rules is overstated. The inversion proof does; the one-step proof has a different route.

**Affected callers** — x.C.product-of-subgroups.03.solution, `.08.solution`, C.false-product-size-divides-means-subgroup.witness, the hk-size development. No assertion change.

### E03. `grp.cosets.intersection-lower-bound` and `.proof-product-set-fits-in-g`

**#543 item 4 · DO.**

Begin with “Let \(H,K\) be subgroups of a finite group \(G\).” Keep both the inequality and nontrivial-intersection consequence.

Record the steps \(HK\subseteq G\), substitution of the product formula, rearrangement using positive orders, and the strict case. Remove the source-history sentence following the square. Preserve the useful injection comparison in a remark outside the argument or before the ending square.

**Affected callers** — x.C.product-of-subgroups.11.solution, `.12.solution` and W05. Restores implicit hypotheses, without changing the intended assertion.

### E04. `grp.cosets.eg-products-in-s3`

**#543 items 2 and 7 · DO.**

Set out the cases separately — trivial or whole factor, repeated factor, distinct transposition subgroups, and \(A_3\) with a transposition subgroup. Link the product formula at the calculation of \(4\) and the absorption rule at \(XX=X\).

**Affected callers** — x.C.product-of-subgroups.07.solution and the hk-size development. No assertion change.

### E05. `grp.cosets.false-product-size-divides-means-subgroup.witness` and `x.grp.cosets.product-of-subgroups.01` with its solution

**#543 item 6 · DO.**

Introduce the object explicitly. Cite **Z.d4**, whose definition actually gives \(r^4=s^2=e\) and \(rs=sr^3\). Z.d4-elements-and-classes is less direct.

Replace “\(S_3\) was just described” with the local argument that distinct transposition subgroups give order \(4\), which does not divide \(6\), and all other products are subgroups. Link C.eg-products-in-s3. Preserve the lower-order argument through `grp.classification.order-up-to-7`.

Add the same D4 convention to problem 01 and its solution. The problem already identifies the quarter-turn and a reflection. What is missing is the reference.

**Affected callers** — W04 and hk-size. No assertion change.

### E06. `grp.cosets.factorisation-criterion` and `.proof-count-and-invert`

**#543 item 5 · SPLIT–MERGE. Assertion change.**

The missing definitions already occur in C.product-set part 4. Extract them into **`grp.cosets.factorisation`**, definition, for \(H,K\le G\), \(G=HK\), exact when additionally \(H\cap K=\{e\}\). Reference it from C.eg-a5-as-a-product, C.eg-factorisations-of-s4 and C.product-set.

Replace the compound criterion and proof with the following successors.

| Successor | Exact content |
|---|---|
| `grp.cosets.factorisation-reverses` | Any \(H,K\le G\), \(G=HK\iff G=KH\). |
| `grp.cosets.factorisation-reverses.proof-invert` | Apply W08 and C.set-product-laws. |
| `grp.cosets.factorisation-iff-count` | Finite \(G\), \(G=HK\iff |H||K|=|G||H\cap K|\). |
| `grp.cosets.factorisation-iff-count.proof-product-formula` | Apply C.product-formula and equality of finite subset size with ambient size. |

Record the old IDs' successors. Move the permutability consequence into a preceding remark. Both results already have matching Lean declarations in `Arche.Lessons.Cosets.SubgroupProducts`, `factorisationReversesByInversion` and `factorisationIffCount`.

**All twelve current callers of the old statement**

- Inversion — C.false-factorisation-needs-normal-factor.witness, x.C.product-of-subgroups.07.solution, `.14.solution`.
- Count — C.eg-factorisations-of-s4, C.index-of-intersection-equality, x.C.poincare.02.solution, x.grp.order.sets-families-multisets.18.solution, x.T.count-two-ways.02.solution.
- Review historical references and retain only the used result — x.C.product-of-subgroups.03.solution, `.11.solution`, x.C.index-two.08.solution. In particular the missing-reason exercise 03 actually needs the product-set laws.
- Replace C.factorisation-criterion.proof-count-and-invert with the two targeted proofs.

No local development cites the old criterion directly.

### E07. `x.grp.cosets.product-of-subgroups.08.solution`

**#543 item 8 · DO.**

Replace “Proof B” with C.product-is-subgroup.proof-one-step-test, and “Proof A” with C.product-is-subgroup.proof-inversion-swaps-the-factors. The descriptions agree with the actual routes. Preserve the observation about finiteness.

### E08. `grp.cosets.product-formula` and `.proof-count-cosets-of-k-in-hk`

**#543 item 9, #554 A4 · DO.**

Relate the statement to O.uniform-fibres and the proof's `s5` to the two precise maps

\[
H\to\{hK:h\in H\},\quad h\mapsto hK,
\qquad
HK\to\{hK:h\in H\},\quad x\mapsto xK.
\]

The first fibres are \(H\cap K\)-cosets in \(H\), the second are \(K\)-cosets. The current proof invokes Lagrange for the first count, so describe this as an explicit equivalent reading unless the proof is rewritten to invoke uniform fibres twice.

At `s2` and `s5`, use C.coset-partitions where the fact consumed is uniqueness or disjointness. Preserve the existing five step IDs.

The Lean definition `Arche.Lessons.Cosets.SubgroupProducts.cosetsInProductByIntersection` is an actual equivalence for arbitrary subgroups. It gives the bijection onto the **image** of \(H\) in \(G/K\). The private `cosetPreimageOfSubgroupImage` identifies the preimage with \(HK\). The public `productCountByCosets` proves both finite arithmetic identities. Improve the scope text to name all three and distinguish the private intermediate result. The current public count declaration alone does not cover the whole statement.

## Cosets — foundational statements and proofs

### E09. `grp.cosets.coset-partitions`, `grp.cosets.left-cosets-partition`, `grp.cosets.right-cosets-partition`

**#546 item 3, #556 A3 · DO.**

Title and typeset the two-sided statement with \(H\le G\). Retain separate left and right IDs as the one-sided results. Relate each to the corresponding part of C.coset-partitions. They are logically weaker than the bundled assertion.

The three proofs targeting C.coset-partitions are C.coset.proof-equivalence-relation, C.coset.proof-overlapping-cosets-coincide and C.coset.proof-orbits-of-right-multiplication. The two narrower statements also have their own `.proof` records. Do not redirect these proofs indiscriminately.

**Affected callers** include C.lagrange.proof-cosets-equal-size, A.double-cosets-by-orbit-counting.proof-count-orbits-on-cosets, W11 and W14.

### E10. `grp.cosets.coset-space`

**#546 item 7 · DO.**

Give separately addressable parts for left and right coset sets, index and counting consequences, and \(X/H\). The first part should define \(G/H\) and \(H\backslash G\) as sets of subsets, with the normal quotient remark optional. A reader must be able to display it without seeing Lagrange.

No assertion change. W11 and W12 are direct new consumers.

### E11. `grp.cosets.index`

**#543 item 10, #546 item 6, #554 A5 · DO.**

Make the definition independently displayable. Introduce a group \(G\), \(H\le G\), and \([G:H]=|G/H|\), allowing infinite cardinals. Give separate sections for the right-coset equality, the finite formula, index one, and the trivial-subgroup index.

Reference C.index-left-right-cardinal, C.left-right-bijection and C.lagrange for the existing consequences. Preserve the current ID and all conclusions through parts. A wholesale retirement here would unnecessarily disturb **94** exact incoming atom references.

**Affected developments** — hk-size, lagrange, index.

### E12. `grp.cosets.transversal` and `grp.cosets.transversal-unique-factorisation`

**#546 item 4, #552 item 13 · SPLIT–MERGE. Assertion change to the former composite.**

Keep C.transversal as the definition of left and right transversals, including the optional choice of \(e\). Remove its duplicated proposition into the existing C.transversal-unique-factorisation. Title and typeset the latter, retaining the bijection \(t\mapsto tH\) and both handedness conventions. The existing C.transversal.proof-one-representative-per-coset already targets the right statement.

Record the changed composite's two successors.

**Fourteen exact incoming callers**

- Definition remains sufficient — `grp.order.transversal`, `x.grp.order.sets-families-multisets.08.solution`, `x.grp.extensions.representations-and-maschke.13.solution`, C.transversal-unique-factorisation, C.transversal-product, C.product-through-transversals, C.eg-residue-classes.
- Add or retarget to the unique-factorisation statement — `grp.series.order-from-factors.proof-normal-form-from-transversals`, C.lagrange.proof-free-action.comparison, x.C.cosets.11.solution, C.transversal-product.proof-unique-factorisation, C.product-through-transversals.proof-factor-in-h, C.product-formula.proof-choose-representatives, C.index-multiplicative.proof-refine-the-partition. Keep the definition as well where the proof actually chooses representatives.

No local development directly cites this ID. The two new developments need their displays adjusted on integration.

### E13. `grp.cosets.lagrange`

**#546 item 5 · DO.**

Separate the congruence discussion from the three counted conclusions. Its first part can cite C.coset-equality and C.coset.proof-equivalence-relation. The theorem part states the finite group, subgroup, number \(m\) of left cosets, order equality, divisibility, quotient formula and right-coset count.

Keep the assertion and ID intact with addressable parts. There are **627** exact incoming atom references and two existing proofs. W28 supplies a third proof.

### E14. `grp.cosets.lagrange.proof-cosets-equal-size`

**#546 item 1 · DO.**

Confirmed wrong citation. Replace C.coset by C.coset-partitions where the partition is invoked, including `requires`, `cited_uses`, reference lists and the corresponding source annotation where appropriate.

Record seven outputs:

1. There are finitely many distinct left cosets.
2. Their disjoint union is \(G\).
3. Their sizes sum to \(|G|\).
4. Each size equals \(|H|\) by translation.
5. The sum equals \(m|H|\).
6. Positivity gives divisibility and the quotient formula.
7. The right partition gives the same count.

Attach finiteness and subgroup hypotheses exactly where used. No assertion change.

### E15. Five coset proof records

**#546 item 2 · DO.**

All five lack recorded `steps`. Preserve their existing proof targets.

| Proof | Required step outputs |
|---|---|
| C.coset-equality.proof-absorb-into-h | Absorption gives equality, equality gives membership, membership gives the difference criterion, inversion exchanges differences, and the right-handed criterion follows. |
| C.coset.proof-equivalence-relation | Reflexivity, symmetry, transitivity, identification of classes, then the right-handed counterpart. |
| C.cosets-same-size.proof-translation-is-a-bijection | Translation lands in the coset, inverse translation lands in \(H\), both compositions are identities, and the right version follows. |
| C.transversal.proof-one-representative-per-coset | Representative gives existence, representative and cancellation give uniqueness, unique decomposition gives one representative, then the bijection and right version. |
| C.index-multiplicative.proof-refine-the-partition | Choice of representatives, definition, well-definedness, injectivity, surjectivity, cardinal identity, finite equivalence, iterated tower, trivial-subgroup case. |

Record the use of choice in the last proof. Do not make the finite count a prerequisite for its cardinal argument.

### E16. `grp.cosets.pair-residues-and-s3`

**#546 item 9 · DO.**

The prompt and folded answer are present. Reclassify as an `example` with independently presentable cases and observation. Retain the prompt and answer as labelled pedagogical parts while the content format lacks a guided-activity kind. Preserve the comparison between sides as an explicit relation.

**Caller** — C.eg-cosets-in-s3. No mathematical assertion change.

### E17. `x.grp.cosets.cosets.19.solution`, `grp.cosets.false-translates-of-any-subset-partition`

**#546 items 10–11 · DO.**

- Replace “Exercise 7(d)” with x.C.cosets.07 part (d). The same solution also contains references to exercises 6(b) and 7(b). Link x.C.cosets.06 and x.C.cosets.07 in those places.
- Replace the unnecessarily strong sufficient condition in the temptation paragraph by “For \(S\ne\varnothing\), choose \(s\in S\). Every \(x\in G\) belongs to \((xs^{-1})S\).” The refuted equal-or-disjoint claim is unchanged.

## Cosets — the index arguments

### E18. `grp.cosets.index-of-intersection`, `grp.cosets.product-formula`, `grp.homs.diamond-indices`

**#554 A3–A4 · SPLIT–MERGE.**

Use C.index-of-intersection as the canonical statement for the injection, with image the left cosets of \(K\) meeting \(H\), equivalently those contained in \(HK\). Introduce \(G,H,K\) explicitly. Keep the finite consequence and link W14 as the unrestricted surjectivity criterion.

C.product-formula part 1 should state the resulting decomposition and cite the canonical correspondence. Preserve its mathematical coverage, both parts, and its direct counting proof. Do not redirect its 231 incoming atom references to a statement about one part.

Extract **`grp.homs.diamond-index-equality`**, statement, with \(H,K\le G\), \(HK\le G\), and
\[
[HK:K]=[H:H\cap K].
\]
No normality or finiteness is needed. Its proof **`.proof-match-cosets`** specialises the canonical injection's image description to \(HK\). This is an equality of indices and a bijection of coset sets. It is not a second-isomorphism theorem of quotient groups without normality.

Make H.diamond-indices a transition record retaining its existing three conclusions through tagged parts, or record the three successors C.index-of-intersection, C.product-formula and H.diamond-index-equality upon retirement. Record the proof successor as well.

**Thirteen exact incoming callers of H.diamond-indices**

| Route | Callers |
|---|---|
| Coset correspondence | H.complement-copies-quotient.proof-from-the-diamond, H.false-product-of-subgroups-is-subgroup.witness, C.index-of-intersection |
| Finite product count | H.eg-dihedral-quotients, H.diamond-indices-finite, x.grp.homs.second-isomorphism.07.solution |
| Index equality or its exchanged form | H.false-diamond-other-side, H.false-index-below-n.witness, H.second-isomorphism.proof-check-by-hand.comparison, x.grp.homs.second-isomorphism.09.solution, `.13.solution` |
| Inspect the particular diamond comparison and preserve its needed parts | x.grp.homs.butterfly.12.solution |
| Replace the proof's compound target | H.diamond-indices.proof-match-cosets |

The proof of correspondence must not acquire a prerequisite on a product formula proved by that same correspondence. The new equality needs **L**.

### E19. Poincaré proof structure

**#554 A1–A2 · DO.**

Confirmed missing steps and post-square material.

| Proof | Step sequence |
|---|---|
| C.index-of-intersection.proof-inject-cosets | Equality criterion in \(H\), well-definedness, injection, image, unrestricted surjectivity, finite bound, equality by finite cardinality. |
| C.poincare.proof-tower-then-inject | Relative injection and its finite bound, tower identity, multiplication of bounds, induction on the finite family. |
| C.poincare.proof-inject-into-pairs-of-cosets | Intersection criterion, well-definedness, injectivity, size of the finite target, tuple extension. |
| C.index-of-intersection-equality.proof-tower | Tower factorisation, cancellation of a positive finite index, relative equality, factor reversal. |
| C.coprime-indices.proof-both-indices-divide | Finite upper bound, first tower, second tower, coprime divisibility, positive-multiple squeeze, factorisation. |

Use W07–W09 on the corresponding spans. In C.coprime-indices.proof-both-indices-divide, preserve the mathematical variant about the relative index as a preceding remark and remove the source author's claim about other proofs. In C.index-of-intersection-divides.proof-two-towers, preserve the hypothesis discussion before the terminal square.

The finite-index assumption in the first proof belongs to the last two steps. The surjectivity equivalence must remain free of it.

### E20. `x.grp.cosets.poincare.15.solution`, `.07.solution`, and the Poincaré problem titles

**#554 A6–A8 · DO.**

- In `.15.solution`, replace “by Exercise 14” with x.C.poincare.14 and cite the conclusion that a finite-index subgroup contains a finite-index normal subgroup.
- In `.07.solution`, replace “In the witness below” with “In the following \(S_3\) example” or directly introduce the example. This is an internal presentation edit.
- Give all sixteen x.C.poincare problems short descriptive titles. In particular `.07` should be identifiable as “Finding the error in an index-divisibility argument”.

**Affected caller** — C.false-index-of-intersection-divides-product.witness explicitly cites `.07`.

### E21. `grp.cosets.pair-4z-6z-and-3z-4z`, `grp.cosets.coprime-order-intersection`

**#554 A10–A11 · DO.**

The residue-pair atom has a prompt and folded answer. Reclassify as an example with two separately displayable tables and an observation. Preserve the occupied-pair calculation and cite W16 in the unrestricted conclusion.

Title and typeset C.coprime-order-intersection with finite \(H,K\) and arbitrary ambient group. Relate it as the coprime special case of C.coprime-orders-meet-trivially. Its existing proof is C.coprime-orders-meet-trivially.proof-element-orders.

**Callers** — C.false-index-of-intersection-is-product.witness for the pair, and the proof just named for the coprime statement.

### E22. `grp.cosets.poincare.proof-inject-into-pairs-of-cosets.comparison` and `grp.cosets.index-multiplicative.proof-divide-orders.comparison`

**#554 B3, #546 item 14 · DO.**

The Poincaré comparison currently gives only the row over \(H\). Add the exact family
\[
h(H\cap K)\mapsto gh(H\cap K)\mapsto(gH,ghK).
\]
For a fixed \(gH\), the last entries range precisely over occupied cells and are distinct modulo \(H\cap K\). Cite W12. Extend the tower comparison with the explicit inverse identification specified in W12.

These are explanations of the existing correspondences. No proof retargeting is needed.

### E23. Lean links for the index development

**#554 A12 and C · DO, subject to the following scopes.**

I read the declarations in `lean/Arche/Lessons/Cosets/Poincare.lean`. In the table, `PC` expands to `Arche.Lessons.Cosets.Poincare`. The current `lean` field permits one declaration and a scope string. Use the principal declaration and identify the remaining declarations in the scope or evidence record. Do not disguise several partial results as a single theorem proving the entire bundle.

| Atom or proof | Declaration | Scope to record |
|---|---|---|
| C.intersection-of-cosets and `.proof-translate-a-common-point` | `PC.commonRepresentativeIntersection`, `PC.sameCosetOfIntersection`, `PC.intersectionCosetRenamed`, `PC.cosetsMeetIffDifferenceInProduct` | Together establish the common translate, equality criterion, nonempty intersection as a coset, and the precise product-membership condition. |
| C.index-of-intersection and `.proof-inject-cosets` | `PC.cosetsInsideFirstSubgroup`, `PC.cosetsInsideFirstSubgroupRange`, `PC.indexInsideFirstSubgroup` | Embedding and range without finiteness. Relative-index finiteness, bound and equality criterion under `K.index ≠ 0`. |
| W14 | `PC.cosetsInsideFirstSubgroupOntoIff` | Exact unrestricted surjectivity equivalence. |
| C.poincare and `.proof-tower-then-inject` | `PC.poincareByTower`, `PC.poincareSeveralByInduction` | Two finite indices, finite intersection index and bound. The second supplies the finite-family consequence. |
| C.poincare.proof-inject-into-pairs-of-cosets | `PC.cosetPairEmbedding`, `PC.poincareByPairs`, `PC.poincareSeveralByTuples` | Injection without finiteness, finite two-factor bound, finite tuple version. |
| C.index-of-intersection-equality and `.proof-tower` | `PC.poincareEqualityByTower` | Both finite-index equivalences, including \(HK=G\iff KH=G\). |
| C.index-of-intersection-equality.proof-onto-pairs | `PC.cosetPairInImageIffMeet`, `PC.poincareEqualityByPairs` | Pair image criterion unrestricted. Finite cardinal equality iff \(HK=G\). The final exchange of factors requires `SubgroupProducts.factorisationReversesByInversion`. |
| C.index-of-intersection-divides and `.proof-two-towers` | `PC.poincareDivisibilityByTwoTowers` | Equation and divisibility when \(L=HK\) is a subgroup, under finite index of \(K\). The atom assumes both indices finite. The declaration's result does not explicitly return `L.index ≠ 0`. |
| C.coprime-indices and `.proof-both-indices-divide` | `PC.poincareCoprimeByBothTowers` | Both finite indices coprime, intersection index equals the product, and both ordered products fill \(G\). Follows the two-tower route. |
| Relative-index variant of that proof | `PC.poincareCoprimeByRelativeIndex` | Relative-index equality and \(HK=G\). Does not separately state \(KH=G\). |
| C.false-equality-criterion-infinite-index.witness | `PC.countablyInfiniteEqualCosetCountsWithoutSurjectivity` | The existing \(H=K=\{0\}\) witness, cardinal products and diagonal injection. **Does not certify W15.** |
| C.false-infinite-intersection-finite-index.witness | `PC.positiveMultiplesHaveTrivialInfiniteIntersection` | Sequence \((n+1)\mathbb Z\), the finite indices, trivial intersection and infinite quotient. |
| C.false-index-of-intersection-divides-product.witness | `PC.symmetricThreeLcmAndDivisibilityWitness` | The specified transposition subgroups, indices \(3,3,6\), failure of divisibility and product size \(4\). The general exclusion of all abelian witnesses needs the divisibility theorem as well. |
| C.pair-4z-6z-and-3z-4z | `PC.openingTwelveResidueTables`, `PC.openingIntegerSubgroupData` | The displayed finite residue data and their subgroup calculations. Exclude general folded commentary from this scope. |
| C.coprime-order-intersection and C.coprime-orders-meet-trivially.proof-element-orders | `Arche.Lessons.Cosets.Lagrange.coprimeIntersectionByElementOrders` | Arbitrary ambient group, finite subgroups and coprime orders. Exact trivial-intersection conclusion. |
| W17's inequality translation | `PC.exercise04OrderEquivalent` | Equivalence of the finite index inequality with the inequality of orders. This is one part of W17. |

For a natural-number `Subgroup.index`, the `≠ 0` convention matters. Do not use any of the finite-index arithmetic lemmas as certificates of equalities of arbitrary infinite cardinals.

## Actions — double cosets

### E24. `grp.actions.double-cosets` and `.proof-project-the-two-sided-orbits`

**#544 B2, #556 A3 · SPLIT–MERGE. Assertion change.**

Retain A.double-cosets for the two-sided action alone. State that \((h,k)\cdot g=hgk^{-1}\) is an action of \(H\times K\) with orbits \(HgK\), partitioning \(G\). Type the argument in TeX with steps for identity, composition, the orbit and coverage.

The remaining orbit-correspondence conclusion belongs to A.orbits-on-cosets-are-double-cosets part 1. Keep the projection argument as an alternative proof of that correspondence, with its own narrow target if part-level `proves` is unsupported. Do not discard the proof's inverse-image argument.

Record the old composite's successors. The Lean declaration `Arche.Lessons.Actions.DoubleCosetCount.orbitLabel_eq` proves equality of the projected orbit labels iff equality of double-coset labels. Its scope is that equivalence, not the entire two-sided action theorem.

**All four exact incoming atom callers**

- C.double-coset and C.product-formula.proof-orbit-of-h-times-k need the two-sided action and remain on A.double-cosets.
- x.grp.linear.borel-and-bruhat.10.solution should also cite the projected-orbit correspondence where that is intended in its related-use note.
- A.double-cosets.proof-project-the-two-sided-orbits needs the proof-target separation above.

No local development directly names the old ID.

### E25. `grp.cosets.double-coset`

**#544 B1, #556 A3 · DO.**

Title it “Double coset”. Introduce \(H,K\le G\), \(g\in G\), and
\[
HgK=\{hgk:h\in H,k\in K\},\qquad H\backslash G/K=\{HgK:g\in G\}.
\]
Give \(HeK=HK\), \(\{e\}gK=gK\), and \(Hg\{e\}=Hg\) as examples. No assertion change.

### E26. `grp.cosets.double-coset-counting` and `.proof-sum-over-the-partition`

**#544 B3, C4, #556 A3 · DO.**

State the index formula first for \([G:K]<\infty\), allowing infinite \(G,H,K\). State the order formula separately for finite \(G\). For representatives \(R\),
\[
[G:K]=\sum_{g\in R}[H:H\cap gKg^{-1}],\qquad
|G|=\sum_{g\in R}\frac{|H||K|}{|H\cap gKg^{-1}|}.
\]

The proof omits why a double-coset representative yields precisely one orbit representative. Insert this as the first step, using A.orbits-on-cosets-are-double-cosets. Then record the stabiliser, orbit size, orbit sum, multiplication by \(|K|\) and application of Lagrange in \(H\). Link W19 for independence of representatives.

Add `specialises` A.orbit-equation and put the reciprocal link on A.orbit-equation.

**Affected callers** — x.A.actions-on-cosets.17.solution, A.double-cosets-by-orbit-counting, C.double-coset-fibres, C.false-double-coset-size-divides-order, x.T.count-two-ways.09.solution and the proof itself.

### E27. `grp.actions.orbits-on-cosets-are-double-cosets` and `.proof-read-off-orbit-and-stabiliser`

**#544 B4, #556 C · DO.**

Preserve the three mathematical parts as independently addressable statements inside the existing record. The first gives the bijection by union, the second the stabiliser and orbit index, the third the size and sum. In the third, prefer direct links to C.double-coset-fibres and C.double-coset-counting while retaining the precise conclusions.

Record proof steps for restriction of the action, orbit union, recovery of the orbit from its union, the partition, the stabiliser, orbit index, finite double-coset size and finite-index sum. Replace the cited C.coset at the overlapping-cosets step with C.coset-equality or C.coset-partitions.

The issue accurately reports missing Lean coverage. `DoubleCosetCount.orbitLabel_eq` and `DoubleCosetFibres.finiteSize` cover pieces. Neither proves this whole argument. A new route-matched certificate remains due.

**Callers.** Preserving the ID avoids breaking all nineteen incoming atom references, including A.double-cosets, the double-coset count and fibre records, `grp.linear.bruhat-cell-size.proof-intersect-b-with-its-conjugate`, x.A.actions-on-cosets.07.solution, `.12.solution`, `.17.solution`, x.A.orbit-counting.06.solution, `.09.solution`, `.11.solution`, x.A.classes-and-subgroups.15.solution, x.grp.linear.borel-and-bruhat.01.solution, x.T.count-two-ways.09.solution and T.count-two-ways.false-double-coset-size.witness. The ambiguity development displays the whole statement.

### E28. Double-coset relations and false-claim companions

**#544 B5, B10, C1–C3 · DO.**

- A.false-subgroup-orbits-equal-size should cite A.normal-subgroup-orbits-equal-size part 2, and identify part 1 as the point where normality supplies the transport of orbits.
- C.product-formula.proof-orbit-of-h-times-k should replace its long post-square calculation by a preceding remark linking W35 and C.double-coset-fibres.
- C.double-coset-fibres and W35 should have a `same-idea-as` relation. Inverting the second coordinate identifies the fibre over \(g\) of \((h,k)\mapsto hgk\) with the stabiliser of \(g\). This inversion is a set bijection. It is not in general a group homomorphism.
- A.normal-subgroup-orbits-equal-size should point to W22, with the normal-left-factor hypothesis specified.
- A.false-subgroup-orbits-equal-size.witness and C.false-double-coset-size-divides-order.witness should be related through A.pair-cosets-of-s3-and-d4. The equivariant identification is \(aH\mapsto a(3)\) for \(H=\langle(1\,2)\rangle\). Orbit sizes \(1,2\) turn into double-coset sizes \(2,4\) after multiplication by \(|H|=2\).
- Also relate T.count-two-ways.false-double-coset-size.witness, which uses the very same \(S_3,H,g\) and refutes a different false formula. Do not merge the refuted claims.

### E29. `x.grp.actions.actions-on-cosets.17.solution`, `x.tech.count-two-ways.09.solution`

**#544 B6–B7 · DO.**

The first solution's “By the pair” means A.pair-cosets-of-s3-and-d4, first case. Replace “Exercise 7” with x.A.actions-on-cosets.07. Replace the second solution's “false statement on double cosets above” with T.count-two-ways.false-double-coset-size. The latter is the false claim about using \(H\cap K\), distinct from the false divisibility claim.

### E30. `x.grp.actions.orbit-counting.09.solution`

**#544 B11 · DO. Mathematical correction, same solution ID.**

The error is confirmed. Replace the sentence with:

> The identity and the three double transpositions form a normal Klein four-subgroup \(V\) of \(S_4\) contained in \(D\). Each element of \(V\) therefore fixes all three cosets.

Use “double transpositions” or “products of two disjoint transpositions”. The original wording without “disjoint” is also inaccurate.

The fixed-coset sum \(16\), number of orbits \(2\), and double-coset sizes \(8,16\) are correct. Preserve the problem and solution IDs. The intended solution and answer are unchanged, with a corrected intermediate assertion. No other atom cites this solution directly. W36 supplies the alternative route.

## Actions — orbit maps and orbit–stabiliser

### E31. Titles, typesetting and conventions

**#544 B9, #545 A2, A6, A10, #552 items 6–8, #556 A3 · DO.**

| Atom | Exact revision |
|---|---|
| A.stabiliser-is-subgroup | Title “The stabiliser is a subgroup”. Introduce the action, the point and \(G_x\le G\). |
| A.orbit-stabiliser-bijection | Title “Orbit–stabiliser bijection”. State the left action, point and \(gG_x\mapsto g\cdot x\). |
| A.orbit-stabiliser-index | Title “Orbit size as an index”. Explicitly preserve cardinal equality and arbitrary group. |
| A.orbit-stabiliser-finite-count | Title “Finite orbit–stabiliser formula”. Require finite \(G\), arbitrary \(X\), and \(x\in X\). |
| A.natural-action-s3 | Title “The natural action of \(S_3\)”. Preserve right-to-left composition. |
| Z.smallest-nonabelian-group | Title and TeX for both the least order and the uniqueness up to isomorphism at order six. |
| A.orbit-stabiliser.proof-coset-bijection-count and `.proof-coset-bijection-index` | Add target titles, normalise `Step n:` to the renderer's `Step n.` form. Move their post-square hypothesis and independence remarks before the terminal square. |
| A.regular-is-the-group-itself and `.proof-use-the-orbit-map` | Typeset the equivariant bijection. Proof steps are surjectivity by transitivity, injectivity by freeness, and equivariance by the action law. Add the terminal square. |
| A.regular-action and A.free-action | Introduce a left action of \(G\) on \(X\) before defining the property. |
| A.eg-translations-of-the-line | Replace the two positional theorem references with A.orbit-stabiliser-bijection and A.orbit-stabiliser-finite-count. |
| A.orbit-map | Change “nonempty” to “non-empty” consistently in body and corresponding explanatory text. |

No assertion change. These edits chiefly affect link rendering in orbit-map, double-cosets, torsors and burnside.

### E32. `grp.actions.orbit-stabiliser.proof-count-fibres`, `.proof-coset-bijection`, `grp.actions.transporter-is-coset.proof-translate-back`

**#545 A3–A5 · DO.**

- Count-fibres — remove the dependency on the square table from the idea. Give the partition as a new first step, retain `fibres` for identifying and sizing each transporter, and `count` for the final sum. The square example can remain an optional illustration.
- Coset-bijection — change `use equality criterion` to `apply`. Retain `transporter` for the equivalence \(gG_x=hG_x\iff g\cdot x=h\cdot x\). Give independent steps for well-definedness, injectivity and surjectivity. Retain `bijection` as the concluding step or compatibility anchor. Specify that well-definedness uses the forward implication and injectivity the reverse.
- Translate-back — title the proof with A.transporter-is-coset. Match `undo` to applying \(h^{-1}\), and `recover` to applying \(h\) and recovering \(hG_x\).

These edits preserve the existing mathematical arguments. Existing step names should remain resolvable wherever already used.

### E33. Monoid claim and witness

**#545 A7, B8 · DO.**

In A.false-monoid-orbit-stabiliser, put the actual false claim in its own part, namely that a finite monoid acting on a set always satisfies \(|M|=|Mx||M_x|\). Cite W29 here and on A.false-monoid-acts-by-permutations.

In `.witness`, head the existing object and failure analysis separately. Before the counterexample, explain the two facts that do survive:
\[
hM_x\subseteq\{g:g\cdot x=h\cdot x\},
\]
and the fibres of the orbit map partition its domain. The existing monoid \(\{\mathrm{id},c_q,c_r\}\) already separates the two failures, using \(h=c_q\) for strict containment and \(h=c_r\) for noninjectivity. Preserve its further observation that an alternative choice of representatives can repair the first issue without repairing the count.

This serves B8 without another explanation atom. The universal claim refuted is unchanged.

### E34. `grp.actions.double-cosets-by-orbit-counting`

**#556 A6, B3 · DO with an independently targeted finite consequence.**

The numerical example is indeed problem x.A.orbit-counting.09(a) with its answer. Replace it with \(H=A_3\), \(K=\langle(1\,2)\rangle\) in \(S_3\). The identity fixes three cosets and each nonidentity element of \(A_3\) fixes none. The average is \(1\), so there is one double coset.

Retain the original general theorem and both current conclusions. Extract the finite pair formula as **`grp.actions.double-cosets-by-fixing-pairs`**, statement, with \(G\) finite, \(H,K\le G\), and the displayed final pair formula in W39. This is the narrow proof target W39 needs. The original theorem retains its finite numerator relation and cites the extracted consequence.

**Caller** — A.double-cosets-by-orbit-counting.proof-count-orbits-on-cosets is the sole current exact incoming atom reference. It continues proving the original two-part theorem. Preserve its ID.

The finite formula already has a Lean declaration in `Arche.Lessons.Actions.DoubleCosetCount.count_pairs`. W39 needs its own proof-route evidence.

### E35. `grp.actions.transporter-is-coset`, `tech.fibres-are-cosets` and its false right-coset companion

**#545 A8 · DO for links and ledger repair.**

- Add a `contrasts-with` edge from A.transporter-is-coset to T.fibres-are-cosets.false-a-right-coset-of-the-stabiliser, and link W23 as the correct right-handed result.
- Add an actions-facing catalogue relation for that claim and witness.
- Replace the obsolete `grp.actions.orbit-stabiliser` instance in T.fibres-are-cosets by A.orbit-stabiliser.proof-count-fibres, with A.transporter-is-coset as the underlying result.
- Remove only the resolved T.fibres-are-cosets entry from `pending-technique-links.json`. The same historical target also has entries for T.ask-what-the-proof-used and T.let-the-group-act. Their intended successors need separate assessment.

The old compound orbit–stabiliser ID already has three recorded successors. No new compound target is warranted. See Part C for the requested relocation.

### E36. `grp.actions.lagrange-and-orbit-stabiliser-which-proves-which`

**#545 A9 · DO.**

Remove the library-status sentence about the coset-space argument existing only inside a comparison. After W28, name that proof explicitly. Preserve the distinction between the route through Lagrange and the independent counting-by-fibres route.

Update A.orbit-stabiliser.proof-count-fibres.comparison and C.lagrange.proof-free-action.comparison to point to W28 where appropriate. Their historical descriptions should not continue to imply there are only two recorded arguments.

## Actions — torsors and linear actions

### E37. `grp.actions.eg-cosets-and-transporters-are-torsors`

**#546 item 8, #552 major Lean note · DO.**

The two headings already exist. What is missing is a separately selectable part. Expose `coset` and `transporter`. Add the action-free calculation to the former. If \(g'=ga\), \(a\in H\), then the two labellings satisfy \(\lambda_{g'}(h)=\lambda_g(ah)\). Thus a different representative changes coordinates by left translation.

Avoid claiming that no external structure could ever distinguish a point. The subgroup action alone supplies no distinguished representative in the general case.

The existing `Arche.Lessons.Actions.Torsors.transporter_torsors` proves nonemptiness, freeness and transitivity of the two transporter actions. Its type does **not** state that they commute or assert the separate coset result. Retain its honest scope. Commission those two missing formal checks with this edit.

**Affected consumers** — W23, W34 and the lagrange and torsors developments.

### E38. `grp.actions.torsor` and `grp.actions.torsor-choice-of-origin`

**#552 items 9–10 · DO for links and structure.**

Keep the existing difference definition and \(\delta(x,x)=e\) on A.torsor. Link W30 for the additional laws. In A.torsor-choice-of-origin expose `identify`, `change-origin`, `automorphisms` and the change-of-origin calculation independently. Link W31 from the automorphisms part. Its action is canonical even though the displayed isomorphism \(\Theta_{x_0}\) depends on \(x_0\) in general.

These structural edits preserve assertions. W30 and W31 are the new mathematical successors.

### E39. Torsor proofs and their step interfaces

**#552 item 11 · DO.**

On A.torsor-choice-of-origin.proof-compare-orbit-maps, preserve and render the six existing step IDs `identify`, `translate`, `one-value`, `homomorphism`, `isomorphism`, `change-point`. Match the numbered run-in headings to them. Attach W06 to the steps using evaluation at one point.

On A.sections-of-a-family-of-torsors.proof-measure-against-one-section, record the current logical order `fibres`, `lifts`, `trivialise`, `recover`, with the statement-part number separately indicated. The proof currently establishes part 3 before parts 1–2. That order is legitimate. Avoid rearranging it solely to match printed numbering if the trivialisation argument consumes the result about differences.

`Arche.Lessons.Actions.Torsors.origin`, `classify`, `theta`, `theta_iso_apply` and `theta_change` exist. `origin` identifies a particular torsor with its group, and `theta` is an isomorphism to equivariant permutations. Neither alone is a proof of the requested development-specific transfer of a choice answer. See D4.

### E40. `grp.actions.sections-of-a-family-of-torsors`

**#552 item 12 · SPLIT–MERGE. Assertion change to the composite.**

Extract **`grp.actions.family-of-torsors`**, definition, with surjection \(p:E\to B\), free left \(D\)-action on \(E\) whose orbits are exactly the fibres, section \(ps=\mathrm{id}_B\), and lift \(p\widetilde u=u\). Define the standard left action on \(B\times D\).

Retain A.sections-of-a-family-of-torsors as the theorem, with the definitions supplied by reference and its three parts independently selectable. Preserve all conclusions:

1. A section gives an equivariant bijection over \(B\).
2. Every equivariant map over \(B\) from \(B\times D\) arises from a unique section.
3. Given one lift, all lifts differ from it by a unique function into \(D\).

Record the two successors. The new definition requires `(A.torsor, read)` and `(cat.cancel.section, read)` only when the categorical bridge is actually used. Do not assume a section exists without a hypothesis or an appropriate choice principle.

**Sole existing atom caller** — A.sections-of-a-family-of-torsors.proof-measure-against-one-section. Add the new definition prerequisite while preserving its theorem target. No local development refers to the old ID.

### E41. `grp.linear.regular-action-on-bases`

**#552 item 14 · SPLIT–MERGE by additive extraction.**

Extract **`grp.linear.ordered-bases-are-a-torsor`**, statement in `linear`. For a field \(F\) and \(n\ge1\), \(GL_n(F)\) acts regularly on the set of ordered bases of \(F^n\) by applying the matrix to every vector. The orbit map at the standard basis is the columns bijection.

Give it a proof by existence and uniqueness of the linear automorphism carrying one ordered basis to another, with `(A.regular-action, read)` and `(A.torsor, read)`. **L** is needed for this exact conclusion.

Retain the old statement's broader conclusions about independent tuples and subspaces. Replace its first part with a reference preserving the statement, leaving the old proof target available for the bundle. This is a new narrower assertion ID. Existing callers of the broad theorem need no substitution. The torsors development should cite the extracted statement.

### E42. `cat.cancel.section`, `grp.actions.eg-free-not-transitive`

**#552 item 15 and item 5 · DO.**

- In cat.cancel.section add the set-level translation: in **Set**, an arrow is a function and \(p(s(b))=b\). Preserve the categorical definition. Link the new family definition reciprocally where appropriate.
- In A.eg-free-not-transitive retain the floor calculation and add a separately headed reading as a family of \(\mathbb Z\)-torsors. For \(p:\mathbb R\to\mathbb R/\mathbb Z\), use the representative \(s([t])=t-\lfloor t\rfloor\). The inverse trivialisation is \(t\mapsto([t],\lfloor t\rfloor)\), or \((t-\lfloor t\rfloor,\lfloor t\rfloor)\) after identifying the base with \([0,1)\). Add `example-of` A.sections-of-a-family-of-torsors.

The distinction between the quotient class and its representative matters. The example's existing calculation supplies the needed facts.

## Actions — counting

### E43. Four counting proofs

**#556 A1–A2 · DO.**

Preserve the recorded IDs. They already exist. The defect is the connection between those IDs, the displayed headings, and the outputs.

| Atom | Required headings and outputs |
|---|---|
| A.fixing-pairs-count.proof-sort-the-pairs | `rows` gives the fixed-point count for each row, `columns` the stabiliser count for each column, `columnSize` gives \(|G_x|=|G|/|Gx|\), `fixingPairs` gives all three equal totals. |
| A.orbit-counting.proof-count-pairs-two-ways | `orbitWeight` gives one unit of reciprocal weight per orbit, `totalWeight` gives total \(N\), `countFirst` gives \(\sum_g|\mathrm{Fix}(g)|=N|G|\) and the average. |
| A.orbit-counting.proof-reduce-to-one-orbit | `splitRow` gives the fixed-point partition, `splitRows` gives the exchanged double sum, `oneOrbitTotal` gives \(|G|\) on each transitive piece, `splitFirst` gives the average for all \(N\) pieces. |
| A.double-cosets-by-orbit-counting.proof-count-orbits-on-cosets | `orbits`, `average`, `fixed`, `finite` already have declarative outputs. Add numbered headings in their current order. |

The blanket complaint about imperative outputs does not apply to the fourth proof. The first three contain the quoted imperatives. Add W10 to the reduction proof and connect W37–W38 to the appropriate spans.

### E44. `grp.actions.fixing-pairs-count`

**#556 A5 · DO.**

Expose `rows`, `columns` and `reciprocal-weight` parts, with the first two displayable together. The first two are incidence-grid counts once \(F\) is defined. The third uses finite orbit–stabiliser. Record that distinction in the proof's hypothesis uses.

Preserve the existing three-part mathematical claim and the Lean link on `.proof-sort-the-pairs`. No new theorem is needed merely to control when the third formula is shown.

### E45. `grp.actions.false-orbits-number-size-over-order.witness`

**#556 A4 · DO.**

Open with “The object.” Keep the explicit two orbits and the nonintegral quotient \(3/2\). Remove the anticipatory sentence using the Burnside average from this first part. It can be a final observation after the failure analysis. No assertion change.

### E46. `grp.actions.orbit-counting` and its positional references

**#556 A7 · DO.**

| Location | Replacement |
|---|---|
| x.A.orbit-counting.15 and `.15.solution` | x.A.orbit-counting.07 part (c), the affine action over \(\mathbb F_5\). |
| x.A.orbit-counting.15.solution | x.A.orbit-counting.16 for the general lower bound. |
| x.A.orbit-counting.16.solution | x.A.orbit-counting.07 part (b), the \(A_4\) action, and x.A.orbit-counting.15 for the stronger hypothesis. |
| A.orbit-counting relation reason | x.A.orbit-counting.06 part (c). |
| A.orbit-counting.proof-diagonal relation reason | A.orbit-counting.proof-count-pairs-two-ways, already the actual relation target. |
| A.orbit-counting.proof-trace-of-the-averaging-operator Lean scope | Name the trace-of-averaging proof descriptively instead of “Proof C”. |

The obsolete map complaint about T.count-two-ways is not actionable on this revision. Do not restore an already removed dangling instance.

### E47. `grp.actions.commuting-pairs` and its two proofs

**#556 C · DO for scoped evidence.**

The existing proofs lack `lean` fields.

`Arche.Lessons.Cosets.CentreAndCentralisers.centreExercise17CommutingPairsByClasses` in `lean/Arche/Lessons/Cosets/CentreAndCentralisers.lean` establishes for a finite group
\[
|\{(x,y):xy=yx\}|=|\mathrm{ConjClasses}(G)|\,|G|.
\]
It constructs the centraliser fibres and counts by classes. This supports the principal conclusion of A.commuting-pairs and the route of `.proof-add-centraliser-orders-class-by-class`.

Include a scope note that the declaration does not separately assert the rational average and probability formulas. It does not certify `.proof-orbit-counting-for-conjugation`, whose route uses Burnside. A separate certificate is due for that route.

## Order and techniques

### E48. `grp.order.uniform-fibres`

**#543 item 11, #545 A1 · DO.**

Give the plain title “Uniform fibres” and retain the numbered parts:

1. The bijection.
2. The count.

Indent the displays into their list items, or use numbered headings with separate blocks. Preserve the statement's choice qualifications and finite hypotheses, and the existing `pairEachPoint` evidence binding.

**Affected consumers** — all developments citing part 1 or 2, C.double-coset-fibres.proof-solve-for-the-overlap, W01, W12, W27 and W38.

### E49. Four foundational techniques

**#546 item 12 · DO.**

The bodies are short and unsuitable for standalone presentation. Some cues already exist in `details`, so reuse them rather than overwrite them.

| Technique | Required content |
|---|---|
| T.translate-by-an-element | Fixed left and right translations, their inverses, and when they compare subset sizes. Occurrence C.cosets-same-size.proof-translation-is-a-bijection. |
| T.turn-coset-equality-into-membership | Both handedness conventions, reversing the substitution, and a worked instance from C.index-of-intersection.proof-inject-cosets. |
| T.partition-and-compare-sizes | Disjointness and coverage before summation, equal-size condition, and its finite multiplication consequence. Occurrence C.lagrange.proof-cosets-equal-size. |
| T.choose-a-transversal | One representative per coset, existence versus supplied choice, unique coordinates and dependence on representatives. Occurrence C.index-multiplicative.proof-refine-the-partition. |

Give each a title, cue, required facts, grain, actual occurrence and nearest confusable move. No assertion change.

### E50. `tech.test-against-infinite-groups`, `tech.compare-sizes-to-force-equality`

**#554 A9, B6 · DO.**

T.test-against-infinite-groups should explain how to locate the first inference relying on finiteness, then choose a test that attacks that inference.

- The inclusion \(2\mathbb Z\hookrightarrow\mathbb Z\) tests equal infinite cardinalities and failure of surjectivity. Cite W15.
- The diagonal injection tests the Poincaré cardinal equality. Cite C.false-equality-criterion-infinite-index.witness.
- The sequence \(n\mathbb Z\) tests extending finite induction to arbitrary intersections. Cite C.false-infinite-intersection-finite-index.witness.
- The additive group \(\mathbb Q\) tests unwarranted existence of proper finite-index subgroups. Cite x.C.index.10 and the associated explanation.

Groups can remain examples of test objects, but the `catalogue-instance` links must identify actual mathematical uses.

T.compare-sizes-to-force-equality should add C.index-of-intersection.proof-inject-cosets as an occurrence and C.false-equality-criterion-infinite-index as a failure case. State the finite-set requirement explicitly.

### E51. `tech.count-by-fibres`

**#556 B5 · DO for discoverability.**

The finite equal-fibre product is already in the body and recorded as the `product` step, alongside `partition` and `equal`. Add a direct link to O.uniform-fibres part 2, and an occurrence for W38 or its application in the Burnside proof. Link W01 as the choice-dependent bijection version.

No separate finite product technique is needed.

## Problem metadata

### E52. Product-of-subgroups problem family

**#543 item 12 · DO.**

All nineteen `x.grp.cosets.product-of-subgroups.01`–`.19` problem records lack the requested contract metadata. Give each its own `exercises`, `cue` and `difficulty`, not a copy of the lesson's prerequisites. The following is the initial assignment of principal targets. Problems containing multiple tasks can carry multiple capability pairs.

| Problems | Principal exercise targets |
|---|---|
| 01–03 | C.set-product `apply`, C.product-is-subgroup `recognise` or `apply`, C.set-product-laws `apply` |
| 04–06 | C.product-formula `apply`, C.index-of-intersection `apply`, C.lagrange `select` |
| 07–09 | C.factorisation-reverses `apply`, C.product-is-subgroup `explain`, C.product-formula part 1 `reconstruct` |
| 10–12 | C.product-fibres `apply`, C.intersection-lower-bound `select`, W05 `apply` |
| 13–15 | C.intersection-lower-bound `select`, C.factorisation-iff-count `apply`, C.product-is-subgroup `recognise` |
| 16–19 | C.product-is-subgroup `apply`, C.coprime-indices `select`, W04 `apply`, C.product-formula `explain` and its limitations for three factors |

Retain existing problem levels as historical metadata. The blank and ordering exercises are cued reconstruction. Open searches for examples or proofs need separate cue judgments. Verify the per-part assignments against the complete solutions before publication.

### E53. Orbit–stabiliser problem family

**#545 A11 · DO.**

All sixteen `x.grp.actions.orbit-stabiliser.01`–`.16` lack the requested metadata.

| Problems | Principal exercise targets |
|---|---|
| 01–03 | A.orbit, A.stabiliser and A.orbit-stabiliser-finite-count `apply`, with coordination of several objects |
| 04–06 | A.orbit-equation and A.orbit-stabiliser-finite-count `select`, testing admissible orbit sizes |
| 07–09 | A.orbit-stabiliser-finite-count `select`, C.product-formula `reconstruct`, A.conjugation-action `apply` |
| 10–12 | A.stabilisers-conjugate `explain`, A.orbit-stabiliser-bijection `reconstruct`, A.stabiliser-is-subgroup `reconstruct` |
| 13–14 | A.conjugation-action and A.orbit-stabiliser-finite-count `select` or `apply` |
| 15–16 | A.stabilisers-conjugate `apply`, A.orbit-equation `select`, A.orbit-stabiliser-finite-count `apply` |

For each problem record cue presence from the actual wording, and separate notation, length, idea and coordination difficulty. A problem in the orbit–stabiliser family need not announce that method.

### E54. Five problems in the torsors development

**#552 item 16 · DO.**

| Problem | Intended link and capability |
|---|---|
| x.A.transitive-and-regular.10 | A.free-action `apply`, A.orbit `apply`, `illuminates` A.eg-cosets-and-transporters-are-torsors |
| x.A.transitive-and-regular.16 | A.regular-action `apply`, A.torsor-choice-of-origin `explain` |
| x.C.cosets.07 | C.transversal `apply`, A.sections-of-a-family-of-torsors `recognise` for part (d) |
| x.C.cosets.12 | C.conjugate-of-coset `apply`, A.eg-cosets-and-transporters-are-torsors `recognise` |
| x.C.cosets.16 | H.fibres-of-homomorphism `apply`, A.torsor `recognise` for the **nonempty** solution set |

Add `illuminates` on `.07` and `.16` to the appropriate torsor results. The condition \(x^n=c\) may have no solutions. In an abelian group its **nonempty** solution set is a coset of \(A[n]\) and a torsor for \(A[n]\). Do not change the actual problem into one that presupposes a solution.

# Part C. Declined or already served

These are the new-atom requests for which commissioning another record in the requested form would duplicate existing mathematics or another commission.

| Request | Verdict | Three nearest existing atoms | Reason and action |
|---|---|---|---|
| #543 item 5, definition of factorisation and exact factorisation | **USE EXISTING** | C.product-set, C.eg-a5-as-a-product, C.eg-factorisations-of-s4 | Both definitions occur verbatim in part 4 of C.product-set. Extract them in E06 rather than independently reauthoring them. |
| #544 A4, translating a double coset | **USE EXISTING**, with correction | C.conjugate-of-coset, A.false-subgroup-orbits-equal-size.witness, A.normal-subgroup-orbits-equal-size | C.conjugate-of-coset part 2 gives \(aH=(aHa^{-1})a\). Multiplying by \(gK\) gives the requested identity. Add the specialisation as a remark and link. The proposed necessity of normality is false. |
| #544 A6, another problem on double-coset sums | **USE EXISTING** | x.A.orbit-counting.09, x.A.actions-on-cosets.07, x.T.count-two-ways.09 | The first problem already asks for exactly the right output in two examples. What is missing is the alternative solution W36. |
| #545 B8, monoid fibre-count explanation | **USE EXISTING** | A.false-monoid-orbit-stabiliser.witness, A.transporter-is-coset.proof-translate-back, A.orbit-stabiliser.proof-count-fibres | The witness already separately diagnoses both failed implications, including the representative-choice qualification. Add the surviving inclusion and partition in E33. |
| #552 item 5, integer and fractional parts | **USE EXISTING** | A.eg-free-not-transitive, A.eg-translations-of-the-line, A.sections-of-a-family-of-torsors | The unique representative and decomposition are already computed. E42 supplies the torsor reading and correct codomain. |
| #554 B3, rows of the Poincaré grid | **MERGE WITH #546 item 14** | C.index-multiplicative.proof-refine-the-partition, C.poincare.proof-inject-into-pairs-of-cosets.comparison, x.A.actions-on-cosets.13.solution | This is W12 with the intermediate subgroup \(H\) and lower subgroup \(H\cap K\). Add the correspondence to the existing comparison in E22. |
| #556 B5, uniform product technique | **USE EXISTING** | T.count-by-fibres, O.uniform-fibres, T.partition-and-compare-sizes | The premise that T.count-by-fibres contains only a sum is incorrect at HEAD. Its body and `product` step explicitly contain the product. E51 improves its discoverability. |

## Other declined or qualified requests

**#544 A4 — the claimed necessity of normality.** The identity
\[
aHgK=(aHa^{-1})(ag)K
\]
is correct. It explains why multiplying on the left need not preserve the partition into double cosets of a fixed pair. It does not prove that preservation forces \(H\trianglelefteq G\). Take a nonnormal subgroup \(H\le S_3\) and \(K=G\). The double-coset partition has one member and is preserved by every left translation. Normality of \(H\) is sufficient. The unrestricted necessity should be declined.

**#545 A8 — move the false right-coset pair to new actions IDs. DECLINE.** The existing claim and witness are real, accurately targeted atoms. Their location reflects the technique catalogue's organisation. The discoverability failure can be repaired through E35 without duplicating them, retiring their IDs, or changing their refutation target. If the owner later adopts subject-based cluster ownership across the entire techniques catalogue, that is a separate curation decision.

**#543 format notes.** The lack of a capability specifically for applying a proof step before displaying it does not justify a mathematical atom. An `apply` check on an independently named premise or construction is preferable. The proposed `principles` field is a proof-structure issue. The two instances themselves belong in E08.

**#546 item 16, requested proof of absorption.** C.set-product-laws.proof-unwind-the-definitions rule 5 already proves both inclusions with precisely the different closure assumptions requested. Only the reusable technique W02 and the accessibility of the existing proof step are missing.

**#552 item 10(b).** The need to cite parts of the theorem is genuine, and E38 addresses it. It is not a reason to duplicate the change-of-origin isomorphism.

**#556 introductory historical defects.** The seven positional references and the dangling technique instance mentioned in the older map should not be refiled based solely on that map. The defects still identifiable at HEAD are those in E43–E46.

# Part D. Doubts

### D1. The second gluing contract is ahead of the schema

The schema read at HEAD has `additionalProperties: false` at the atom level. It does not admit the proposed top-level `title`, `gist`, `parts`, `hypotheses`, `grain`, `exercises`, `cue` or `difficulty` fields. `steps` admits only its current fixed properties.

Consequently many DO verdicts are mathematically ready but await either a compatible schema extension or a documented representation using existing `details` and `task` objects. Adding arbitrary top-level fields now would violate the supplied schema. A body heading alone also cannot deliver independent part selection.

The contract's claims about the allowed capabilities should be checked against the validator itself when implementing the migration. The current schema's `capability` property is a nonempty string, and the existing `use equality criterion` illustrates the historical mismatch.

### D2. Caller inventories reflect the pinned catalogue

The seven requesting developments are in PRs rather than the checked-out `library/developments` directory. I could inspect the actual ambiguity development and its check references, but the other developments' exact sidecar and check dependencies are represented here by their saved issue reports.

Before retiring an ID, repeat the caller search on the combined revision containing those developments. This particularly affects E01, E06, E12, E18, E24, E27, E34 and E40. Retaining an old composite through stable parts is the lower-disruption option where the assertion is unchanged.

### D3. New assertions and extracted proof targets

A theorem that proves only part of an older bundled statement cannot receive the whole old ID as its `proves`. W39 is the clearest instance. The same issue arises for the unrestricted surjectivity results W14 and W16 and the new diamond index result.

The migration crosswalk already records some historical composites and their successors, including C.transversal and C.product-set. The target-status entry for `grp.actions.orbit-stabiliser` already records the bijection, index and finite-count split. The historical double-coset-size target points into A.orbits-on-cosets-are-double-cosets. These records should be reconciled with the new extractions, preserving historical crosswalk information.

### D4. Lean work that should remain explicitly open

The following cannot be closed by adding an existing declaration name alone.

- **#543 item 9** — a public theorem or assembled certificate matching all of the coset-decomposition argument, including the characterisation of its target.
- **#544 A1** — group-isomorphism verification of the graph stabiliser.
- **#545 B6** — the new Lagrange route, avoiding circular dependence.
- **#552 items 2–3** — both new multiplication-fibre arguments, including their directions and coordinate conventions.
- **#552 check 06** — transfer of the actual check answer from the model \(S_3\)-torsor to arbitrary \(S_3\)-torsors. `origin`, `classify` and `theta` provide ingredients. The check and its choice alternatives must still be inspected together.
- **#552 coset/transporters example** — the right coset torsor and commutation of the two transporter actions, beyond `transporter_torsors`.
- **#554 B1–B2** — the distinct \(2\mathbb Z\) witness and the unrestricted pair-map surjectivity theorem.
- **#556 B1–B3** — the arbitrary-ambient-set orbit sum, the transporter-dependent fixing-pair bijection and the two-sided Burnside proof.
- **#556 C** — the whole projected double-coset theorem and Burnside proof of commuting pairs, as distinct from the existing fragments and class-by-class calculation.

I did not build any of these declarations or inspect the seven PRs' development check certificates as if they were already integrated lesson declarations.

### D5. Prerequisite coverage outside group theory

The linear-equation example has a clean group-theoretic proof using additive homomorphisms. I found no satisfactory general standalone linear-map definition in the searched catalogue that I would confidently make its prerequisite. State the minimal conventions in the example and resolve the linear-algebra dependency separately.

Similarly W09 needs elementary arithmetic divisibility and Euclid's lemma. The current group-theory argument supplies the calculation. A writer should not invent an arithmetic prerequisite ID to make the record look complete.

### D6. Problem metadata requires a final per-part reading

The absence of metadata on the three requested problem collections is confirmed. The assignments in E52–E54 are a curation specification, not a finished independent mathematical review of every solution to those forty problems. In particular `select` versus `apply` depends on the actual cue in each part, and difficulty has several independent dimensions.

### D7. Commissioning priority

The first batch should contain W01–W03, W11–W12, W14, W19, W23 and W35, together with the shared presentation repairs. These supply the common mathematical dependencies across the developments. I would correct E30 immediately, independently of the schema work.

The most substantial genuinely new arguments are W33, W34 and W38. Each deserves an independent proof review after its certificate is written. They are mathematically sound under the hypotheses given here, but the distinction between a coset, a torsor and a set put in bijection with a group is precisely where an imprecise proof would damage the inquiry.


---

Astra triage, addendum for #554 item B7

**Summary change:** #554 WRITE 8 → 10, total WRITE 39 → 41. All other counts unchanged.

# Part A. Atoms to write

## Cosets — cardinal indices

### W40. **`grp.cosets.poincare-cardinal`**

**#554 B7, first statement · index (`dev.grp.cosets.product-formula.without-finiteness`), section 4.** WRITE. Statement, `cosets`.

**Title:** Poincaré's inequality for cardinal indices.

Let \(G\) be any group and \(H,K\le G\). Then
\[
[G:H\cap K]\le [G:H][G:K]
\]
as cardinal numbers. Neither subgroup need have finite index.

**Proof:** **`grp.cosets.poincare-cardinal.proof-inject-into-pairs-of-cosets`**, `proves` `grp.cosets.poincare-cardinal`.

Record three steps:

1. For \(g,g'\in G\),
   \[
   g(H\cap K)=g'(H\cap K)
   \iff gH=g'H\ \text{and}\ gK=g'K.
   \]
2. Consequently the function
   \[
   \psi:G/(H\cap K)\longrightarrow G/H\times G/K,
   \qquad g(H\cap K)\longmapsto(gH,gK)
   \]
   is well defined and injective.
3. The injection establishes the cardinal inequality directly, since the cardinal product is the cardinality of the Cartesian product.

No choice of representatives, simultaneous or otherwise, is required. No finiteness hypothesis is used.

**Prerequisites**

- `(grp.cosets.index, read)` — interpretation of the three indices as cardinals.
- `(grp.cosets.coset-space, read)` — domain and codomain.
- `(grp.cosets.intersection-of-cosets, apply)` — part 2 supplies the equivalence in step 1.

**Relations**

- `generalises` `grp.cosets.poincare` for its two-subgroup inequality.
- `same-idea-as` `grp.cosets.poincare.proof-inject-into-pairs-of-cosets`.
- `illuminates` W16, `grp.cosets.coset-pair-map-onto`.
- `contrasts-with` `grp.cosets.false-equality-criterion-infinite-index`, because equality of the cardinals does not imply that the displayed injection is onto.
- Record `tech.bound-the-index-of-an-intersection` over the injection argument.

**Nearest three existing atoms**

| Atom | Why it does not serve |
|---|---|
| `grp.cosets.poincare` | Explicitly assumes both indices finite and includes a finite-family consequence. |
| `grp.cosets.poincare.proof-inject-into-pairs-of-cosets.comparison` | Explicitly observes that the injection needs no finiteness, but is a comparison rather than an independently targeted statement. |
| `grp.cosets.poincare-several-subgroups` | Gives the tuple injection and bound for a finite family of finite-index subgroups. Its equality criterion also depends on finiteness. |

The nearby proof `grp.cosets.poincare.proof-inject-into-pairs-of-cosets` targets the finite-index theorem. The crosswalk preserves that target. No separate cardinal successor was found in the target-status or pending ledgers.

**Evidence — Lean required, Sage replay unnecessary.** `Arche.Lessons.Cosets.Poincare.cosetPairEmbedding` already supplies precisely the unrestricted embedding. A short cardinal theorem obtained from that embedding and the cardinality of a product is still needed. `poincareByPairs` assumes both natural-number indices are nonzero and therefore has the wrong scope for W40.

**Relationship to earlier commissions.** Do not merge with W16. W40 establishes injectivity and the cardinal bound. W16 identifies the image and characterises surjectivity. They share a construction, and W16 should reuse W40's injection. Neither conclusion subsumes the other as a teaching target.

### W41. **`grp.cosets.index-of-intersection-product-cardinal`**

**#554 B7, second statement · index (`dev.grp.cosets.product-formula.without-finiteness`), section 6.** WRITE. Statement, `cosets`.

**Title:** The cardinal index identity for a subgroup product.

Let \(G\) be a group and \(H,K\le G\). Suppose the product set \(HK\) is a subgroup of \(G\). Then
\[
\boxed{[G:H][G:K]=[G:H\cap K][G:HK]}
\]
as cardinal numbers.

No finiteness or normality assumption is needed.

**Proof:** **`grp.cosets.index-of-intersection-product-cardinal.proof-two-towers`**, `proves` `grp.cosets.index-of-intersection-product-cardinal`.

Put \(I=H\cap K\) and \(L=HK\).

1. The subgroup hypothesis gives \(K\le L\le G\). By the cardinal tower law,
   \[
   [G:K]=[G:L][L:K].
   \]
2. The coset correspondence
   \[
   H/I\longrightarrow L/K,\qquad hI\longmapsto hK
   \]
   is a bijection. Every left \(K\)-coset in \(L=HK\) has a representative in \(H\). Thus
   \[
   [L:K]=[H:I].
   \]
3. The second tower \(I\le H\le G\) gives
   \[
   [G:I]=[G:H][H:I].
   \]
4. Substitute and rearrange cardinal products:
   \[
   \begin{aligned}
   [G:H][G:K]
   &=[G:H][G:L][L:K]\\
   &=[G:H][H:I][G:L]\\
   &=[G:I][G:L].
   \end{aligned}
   \]

The argument uses associativity and commutativity of cardinal multiplication. It does not divide or cancel cardinals. The cardinal tower law inherits the choice convention already made explicit in its refining-partition proof.

**Prerequisites**

- `(grp.cosets.index, read)` — cardinal interpretation.
- `(grp.cosets.set-product, read)` — the subgroup product and its underlying set.
- `(grp.cosets.index-multiplicative, apply)` — both cardinal towers.
- `(grp.homs.diamond-indices, apply)` — part 3 supplies the unrestricted relative-index equality. Once E18 is implemented, use `(grp.homs.diamond-index-equality, apply)` instead.

**Relations**

- `generalises` `grp.cosets.index-of-intersection-divides` for its multiplicative identity.
- `uses` the diamond equality in E18.
- `same-idea-as` `grp.cosets.index-of-intersection-divides.proof-two-towers`.
- `illuminates` W17, `grp.cosets.product-formula-orders-and-indices`, as the portion of its index dictionary that survives arbitrary cardinalities.
- `contrasts-with` `grp.cosets.false-index-of-intersection-divides-product`, whose witness drops the subgroup hypothesis.
- Record W07, `tech.factor-an-index-through-a-subgroup`, over both tower applications.

**Nearest three existing atoms**

| Atom | Why it does not serve |
|---|---|
| `grp.cosets.index-of-intersection-divides` | Contains exactly this identity under finite-index hypotheses and adds integer divisibility. |
| `grp.cosets.index-of-intersection-divides.proof-two-towers` | Contains the argument's structure but explicitly invokes a finite-index result to establish the intermediate equality. Its `proves` target is the finite-index statement. |
| `grp.homs.diamond-indices` | Part 3 already establishes the unrestricted equality \([HK:K]=[H:H\cap K]\). It does not state the resulting equality between the four ambient indices. |

The independent search also found `grp.cosets.index-multiplicative`, which already supplies the unrestricted tower law. The crosswalk and target-status and pending ledgers contain no separate successor for the requested cardinal identity.

**Evidence — Lean required, Sage replay unnecessary.** `Arche.Lessons.Cosets.Index.towerByRefiningPartitions` in `lean/Arche/Lessons/Cosets/Index.lean` already proves the cardinal tower equality with the required unrestricted scope. Use it twice, together with the coset equivalence for step 2.

`Arche.Lessons.Cosets.Poincare.poincareDivisibilityByTwoTowers` does not supply the requested certificate. It assumes `K.index ≠ 0` and concludes equalities and divisibility of natural-number indices. The new declaration must use `Cardinal.mk` of the coset spaces, including when those spaces are infinite.

**Relationship to earlier commissions.** Do not merge with W14, W16 or W17. W14 concerns surjectivity of one relative coset injection. W16 concerns surjectivity of the pair map. W17 compares finite orders and indices using numerical quotients. W41 is an unrestricted multiplicative identity with a subgroup hypothesis. It uses the extraction already commissioned in E18.

# Part B. Edits to make

### E19 — additional proof-structure requirement

**#554 B7 · DO. No assertion change.**

In `grp.cosets.index-of-intersection-divides.proof-two-towers`, replace the current appeal to statement 2 of `grp.cosets.index-of-intersection` inside \(L=HK\) with the unrestricted diamond correspondence from E18.

Separate the cardinal multiplication argument from the finite arithmetic conclusion. The latter establishes that the relevant indices are positive integers and permits the divisibility interpretation. Cite W41 for the unrestricted identity.

This preserves the existing finite proof's target and makes the precise use of finiteness visible. No caller needs retargeting.

### E22 — additional comparison links

**#554 B7 · DO. No assertion change.**

In `grp.cosets.poincare.proof-inject-into-pairs-of-cosets.comparison`, link the existing unrestricted-injection observation to W40. Explicitly restrict the displayed subtraction formula describing the number of unoccupied cells to finite indices.

In W17's specification, link the subgroup-product identity to W41. Keep the ratio
\[
\frac{[G:H][G:K]}{[G:H\cap K]}
\]
within W17's finite setting.

### E23 — additional Lean scope distinction

**#554 B7 · DO. Evidence metadata only.**

Retain the existing finite-index declarations against their finite targets. Add the unrestricted embedding and cardinal tower declarations as supporting evidence for W40 and W41 respectively. Neither is by itself a complete certificate of the corresponding new statement.

# Part D. Doubts

### D8. The requester's diagnosis of the second proof needs qualification

Both requested statements are true. The observation that the second argument need never divide or cancel is mathematically correct, but the existing proof cannot simply have its finite hypotheses deleted.

Its second paragraph explicitly uses finiteness of \([L:K]\) to invoke the finite equality criterion. That dependency must be replaced by the unrestricted bijection in `grp.homs.diamond-indices` part 3, or by its E18 successor.

There is also a foundational distinction worth preserving. W40 follows directly from a canonical injection. W41's proposed proof invokes the cardinal tower law, whose existing proof chooses representatives. In the library's established choice convention both results are valid with the hypotheses stated above.

Finally, W41 does not restore the finite equality criterion. For \(G=\mathbb Z\), \(H=K=\{0\}\), its identity reads
\[
\aleph_0\cdot\aleph_0=\aleph_0\cdot\aleph_0,
\]
while \(H+K\ne G\). Cancelling an infinite cardinal would give an invalid inference. This is precisely the boundary already exhibited by `grp.cosets.false-equality-criterion-infinite-index.witness`.
