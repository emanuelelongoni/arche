# Topology, category theory and homological algebra: 43 atoms that the readings need

Taken from the list "Atoms still to be written" of the proposal on levels 1 to 6 (pull request 1169) on 24 December 2026. It covers the sections "Topology", "Category theory" and "Homological algebra, Lie algebras and their relatives" of that list. The rules are those of [the commission](README.md) and of [the guide for cloud sessions](cloud.md). Lean by Opus 5.6 subagents.

The short texts of the list were not checked by anyone but their author. Where the right statement differs from the short text, the last column says how.

| Cluster | Atom | Item of the list | Changed |
|---|---|---|---|
| top-coverings | `top.coverings.equivalence` | Coverings are sets with an action of the fundamental group | The base need only be path connected, locally path connected and semilocally simply connected. |
| grp-cohomology | `grp.cohomology.baer-sum.comparison` | Baer sum of modules and sum of cocycles | The sum of group extensions was not in the library, so it is written as `grp.cohomology.baer-sum`. |
| cat-derived | `cat.derived.category` | The derived category, with triangles from cones | |
| mod-homological | `mod.homological.acyclic` | Derived functors by acyclic resolutions | |
| mod-spectral | `mod.spectral.sequence` | The spectral sequence of a filtered complex | |
| mod-spectral | `mod.spectral.double` | The two spectral sequences of a double complex, balance of Tor | |
| grp-cohomology | `grp.cohomology.five-term` | Lyndon, Hochschild and Serre in low degrees | Proved with cocycles; the spectral sequence itself is quoted. |
| cat-abelian | `cat.abelian.freyd-mitchell` | The embedding theorem (quoted) | |
| ring-quivers | `ring.quivers.eg-kronecker` | Representations of the Kronecker quiver | |
| mod-exact | `mod.exact.false-unique-decomposition` | Decompositions into indecomposable modules need not be unique | |
| ring-morita | `ring.morita.theorem` | Morita's theorem | The definition is `ring.morita.progenerator`. |
| ring-morita | `ring.morita.centre`, `ring.morita.eg-matrices` | What Morita equivalence keeps; matrix rings | |
| comb-order | `comb.order.lefschetz` | Raising operators and unimodal ranks | The second proof of Sperner's theorem is `comb.order.sperner.proof-by-raising-operators`. |
| grp-characters | `grp.chars.tannaka` | A finite group from its representations | |
| ring-hopf | `ring.hopf.eg-quantum-sl-two` | The quantum group of sl2 | |
| alg-universal | `alg.universal.variety`, `alg.universal.free` | Varieties and free algebras | |
| alg-universal | `alg.universal.birkhoff` | Birkhoff's theorem | |
| alg-universal | `alg.universal.malcev` | Mal'cev's condition | |
| ring-lie-structure | `ring.lie-structure.jordan`, `ring.lie-structure.jacobson-morozov` | Jordan parts and sl2 triples | |
| ring-lie-structure | `ring.lie-structure.roots`, `ring.lie-structure.serre` | Roots; generators and relations | |
| ring-lie-structure | `ring.lie-structure.highest-weight` | Highest weights | |
| ring-lie-structure | `ring.lie-structure.weyl-character` | Weyl's character formula | |
| cat-size | `cat.size.grothendieck-universe` | Universes | |
| cat-adjunction | `cat.adjunction.kan-adjoint`, `cat.adjunction.eg-kan-three` | Kan extensions as adjoints | |
| cat-topos | `cat.topos.topos`, `cat.topos.examples` | Elementary toposes | |
| cat-topos | `cat.topos.slice` | Slices of a topos | |
| cat-model | `cat.model.category`, `cat.model.homotopy-category` | Model categories | |
| cat-model | `cat.model.quillen-equivalence` | Spaces and simplicial sets | Quoted where the text says so. |
| cat-two | `cat.two.category`, `cat.two.interchange` | Two-categories and interchange | |
| top-singular | `top.singular.homotopy`, `top.singular.simplicial` | Homology is a homotopy invariant; simplicial and singular homology agree | For finite simplicial complexes. The definition is `top.singular.homology`. |
| top-singular | `top.singular.excision` | Pairs, excision and the long exact sequence | |
| top-cohomology | `top.cohomology.duality-all-dimensions` | Poincaré duality for closed triangulated manifolds | |
| geo-manifolds | `geo.manifolds.de-rham` | De Rham's theorem | For manifolds with a finite good cover. That compact manifolds have one is quoted. |
| top-morse | `top.morse.handle` | One cell for each critical point | |
| geo-manifolds | `geo.manifolds.tangent-bundle`, `geo.manifolds.forms` | Tangent and cotangent bundles, the exterior derivative | |
| geo-manifolds | `geo.manifolds.stokes` | Stokes's theorem | For forms with compact support, so also for compact manifolds. |
| top-bundles | `top.bundles.characteristic-classes` | Stiefel–Whitney classes and the first Chern class with their axioms | All Chern classes, over compact Hausdorff spaces, with uniqueness. It rests on `top.singular.cohomology`, `top.bundles.line-classes` and `top.bundles.projective-bundle`, which are new too. |
| top-bundles | `top.bundles.bott` | Bott periodicity (statement and spheres) | The periodicity is quoted. The ring of bundles is `top.bundles.k-ring`, from pull request 1209. |
| top-cells | `top.cells.whitehead` | Whitehead's theorem | |
| top-cells | `top.cells.complex`, `top.cells.homology` | CW complexes and cellular homology | The tools on deformations are `top.cells.extension`. |
| top-cells | `top.cells.hurewicz` | Hurewicz's theorem | |
| top-knots | `top.knots.alexander` | The Alexander polynomial | From colourings with a variable weight. For closed braids it is linked to the polynomial from the group in `grp-braids`, which also gives the symmetry in t. |
| top-knots | `top.knots.seifert`, `top.knots.genus-additive` | Seifert surfaces exist, and the genus is additive | It gives a factorisation into prime knots. The list says it gives the unique one; uniqueness is Schubert's theorem and does not follow, so it is quoted. |
