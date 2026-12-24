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
