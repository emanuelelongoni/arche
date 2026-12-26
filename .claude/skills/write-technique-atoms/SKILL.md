---
name: write-technique-atoms
description: Write or reconcile a reusable mathematical technique, in any subject, and name it in the proofs that use it.
---

Read library/techniques/README.md first: when a technique earns a page, the form of the page, and how a proof names it. For a technique that serves in several subjects it takes precedence over what follows, which was written for group theory.

Follow AGENTS.md and write-group-atoms for claiming, branching, evidence and independent review. Search the technique registry, atoms and families for the same mathematical move under another name.

Describe what the move takes as input, when it applies and what it produces. Show at least one concrete occurrence with identified input and output in the proof. For a composite move, use ordered local steps, after for actual dependencies, and technique IDs for reusable constituent moves. If two proofs share it, identify the step in each. Explain any genuine difference of scope. See tech.identify-image-with-coset-space and its orbit and conjugacy-class occurrences.

Use confusable-with for a genuine neighbouring technique and catalogue-instance for an author-nominated unit. Follow the schema and validator contract that pairs these edges with details.near and details.instances. A step-level occurrence is stronger evidence than a historical nomination. Existing registry families supply vocabulary. Explain any proposed new family or move to the reviewer in the PR. Ship the technique and worked occurrence together.

Record the technique's grain and, for a composite, its components, as library/CONTRACT.md describes. A proof that uses the technique tags it with a sentence that says what plays which part, a distance, and the span of steps it covers.
