# Group theory atoms

Author mathematical content under `atoms/<cluster>/<id>.yaml`. The ID survives a file move. Give each distinct mathematical conclusion and each argument for it its own record. A cluster describes scope and coverage. Cross-cluster links use the same IDs as local links.

Cloud writers use the [group atom skill](../.claude/skills/write-group-atoms/SKILL.md) and [technique skill](../.claude/skills/write-technique-atoms/SKILL.md). Sol/Astra reviews each mathematical slice.

## Reading a record

- `kind`, `id`, `cluster`, `body` and `source` identify the item and its origin. All records from this migration are drafts. For extracted material the inclusive line range locates the parent passage at the revision in [the source manifest](migration/revision.json). Several children can share a parent passage.
- `proves`, `solves` and `refutes` have exact target IDs. A witness can name the reusable mathematical object it uses. A comparison can name several proofs. Each local proof step can name preceding steps and a technique occurrence.
- `requires` names a capability on a particular atom and gives the reason. Missing requirements are unassessed. A learner-facing consumer needs positive evidence for the complete prerequisite set before unlocking the corresponding material. The imported parent lesson's assumptions are historical evidence only.
- `references` lists mentions. A historical document ID resolves to the archived record carrying that ID in its front matter. The report counts those documents separately. Mathematical prerequisites and proof targets must resolve to live atoms. Author notes about a solution's methods and other uses live in `annotations`. Source notes sometimes explicitly **exclude** a theorem from the argument. Treating every citation in such a note as a prerequisite would invert its meaning.
- Every proof names its exact statement in `proves`. The migration crosswalk retains the original author’s grouping. `source_proof_group` preserves candidate arguments from the same source discussion. Only `compares` asserts a curated comparison.
- An atom owns its outgoing `relations`. Each gives a relation type, target and reason. Two authors linking different source atoms can edit separate files. [Cluster records](clusters/) preserve the blueprint scope and the original coverage assignments. A blueprint ID may resolve to several atoms via the [crosswalk](migration/crosswalk.json).

The [technique families](clusters/techniques.json) index moves in the seed registry. Follow `confusable-with` to compare neighbouring moves and `catalogue-instance` to find uses nominated by the author. A nominated instance can point to an entire theorem discussion. A technique attached to a proof step identifies the specific move in that argument. Unresolved catalogue entries are in the [technique link ledger](migration/pending-technique-links.json).

The [concrete group counterexample catalogue](atoms/zoo/grp.zoo.counterexamples.yaml) indexes witnesses by failed property and exhibited group order. Follow each witness to its refuted claim and use the linked lower-bound arguments to check minimum orders.

## Worked paths through the data

1. Start at the [coset bijection](atoms/actions/grp.actions.orbit-stabiliser-bijection.yaml). Its [proof](atoms/actions/grp.actions.orbit-stabiliser.proof-coset-bijection.yaml) uses the transporter lemma and the coset equality criterion. Applying cardinality gives the [index formula](atoms/actions/grp.actions.orbit-stabiliser-index.yaml). Counting finite fibres directly yields a second proof of the [finite count](atoms/actions/grp.actions.orbit-stabiliser-finite-count.yaml).
2. The [transporter proof](atoms/actions/grp.actions.transporter-is-coset.proof-translate-back.yaml) identifies the move of undoing a known solution. Follow the same technique occurrence in the [conjugator proof](atoms/actions/grp.actions.conjugator-fibre.proof.yaml). Its residual subgroup is the centraliser of the starting element.
3. The [natural permutation action](atoms/actions/grp.actions.natural-action-s3.yaml) supports distinct assertions of transitivity and failure of freeness. Its [counterexample to equal stabilisers along an orbit](atoms/actions/grp.actions.false-same-orbit-same-stabiliser.witness.yaml) identifies the same object.
4. The [finite-domain image formula](atoms/homomorphisms/grp.homs.order-of-image-finite-domain.yaml) has a fibre-counting proof. The separate [finite-codomain assertion](atoms/homomorphisms/grp.homs.order-of-image-finite-codomain.yaml) uses Lagrange in the codomain. Changing which group is finite changes the applicable result.

The [coset-space technique](atoms/techniques/tech.identify-image-with-coset-space.yaml) records an ordered argument inside a technique atom. Its steps identify fibres, translate fibre equality into coset equality, and establish a bijection. Both the orbit proof and the [direct conjugacy-class proof](atoms/actions/grp.actions.class-size-is-centraliser-index.proof-cosets-of-the-centraliser-directly.yaml) invoke the same technique with different subgroups.

## Verification and migration

Run `python3 tools/validate_atoms.py --report` from the repository root for counts by cluster, including how many proof targets have been reconciled and how many atoms have explicit prerequisites. CI checks the schema, identities, typed targets, prerequisite cycles, step dependencies, source-marker coverage and the ledger of unresolved mentions. Run `lake build` inside `lean/` to check the imported certificate modules with the pinned Mathlib.

[Evidence](evidence/) indexes Lean declarations and source annotations, computational assertions and script executions. The [GAP replay](evidence/gap-runs.json) records 18 completed cluster scripts and two technique scripts stopped by the coset-enumeration limit. A completed GAP script produced values for comparison with the historical audit. A successful script run applies to the recorded executable revision. A printed source-unit ID locates the author's check. In particular a finite calculation may justify one numerical example inside a broader unit. A successful Lean build establishes a formal declaration. Correspondence with the prose, and with a particular taught argument, requires separate examination.

[Migration records](migration/) retain original check labels, assumptions, unmarked passages, editorial records, plans, corrections and source links. [Target status](migration/target-status.json) distinguishes planned entries, split identifiers and source-document links. Entries in the [pending citation ledger](migration/pending-references.json) have no single current mathematical target. The original source documents are recoverable from the pinned audit revision.

The full corpus has undergone structural extraction. Semantic reconciliation is partial. A statement may still bundle several conclusions, a source proof may use only part of its labelled theorem, and some dependencies remain implicit in the source prose. Scope reconciliation, authoring missing planned atoms and independent mathematical review are distinct work.
