# Measure and integration (lane c2 of issue 1645)

Branch `claude/project-thread-utro8s`, open pull request against `claude/inquiry-uniform-fibres`. Nothing of it is merged or online. No atom named here has a Lean certificate, and nobody but the writer has read any of it.

The exact claim is the text of each atom in `library/atoms/ana-length/`, `ana-integrate/`, `ana-density/`. The hints name the Mathlib results to start from. They were written from memory of the library and not compiled, so check each name.

Already certified and useful: `lean/Arche/Lessons/LebesgueMeasure`, `lean/Arche/Lessons/MeasureTheory`. Suggested place for the new files: `lean/Arche/Lessons/Gap/C2…`, with the index `Lessons/Index/Gap_c2.lean`.

## Certificates

### ana-length
- `ana.length.dust.proof`: closed set, no interval, length 1/2, and each of the 2^n pieces has the share 1/(1+2^-n). Define the sets by recursion; `measure_iInter_eq_iInf`, `tendsto_measure_iInter_atTop`. The longest item of the folder.
- `ana.length.extension.proof`: `MeasureTheory.AddContent.measure`, or `OuterMeasure.ofFunction` with `ofFunction_eq`; uniqueness `MeasureTheory.ext_of_generate_finite`, `Measure.ext_of_generateFrom_of_iUnion`.
- `ana.length.open-outside.proof`: `Set.exists_isOpen_lt_of_lt`, `MeasurableSet.exists_isOpen_diff_lt`, `MeasurableSet.exists_isClosed_diff_lt`, `NullMeasurableSet`.
- `ana.length.metric.proof`: `OuterMeasure.IsMetric.borel_le_caratheodory`.
- `ana.length.no-length-inside.proof`: cosets of the rationals; Steinhaus `MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos`.
- `ana.length.not-borel.proof`: image of a set without length under the map from the staircase; `MeasurableEmbedding`, `Homeomorph.measurableEmbedding`.
- Refuted claims, check the witness: `ana.length.false-one-extension`, `ana.length.false-agreement`, `ana.length.false-finite-covers`.
- Problems: `x.ana.length.two-dusts`, `x.ana.length.two-kinds-of-small` (`residual`, `volume`), `x.ana.length.independent-systems` (`ProbabilityTheory.IndepSets.indep`), `x.ana.length.count-by-volume`, `x.ana.length.simplex`.

### ana-integrate
- `ana.integrate.measurable.proof`: `Measurable.add`, `.mul`, `.max`, `Measurable.iSup`, `Measurable.limsup`, `measurableSet_exists_tendsto`, `SimpleFunc.monotone_eapprox`, `SimpleFunc.iSup_eapprox_apply`. The uniform part for bounded functions needs its own argument.
- `ana.integrate.linear.proof`: `lintegral_add_left`, `lintegral_const_mul`, `lintegral_tsum`, `integral_add`, `integral_smul`, `integral_mono`, `norm_integral_le_integral_norm`.
- `ana.integrate.riemann.proof`: (a) `BoxIntegral.HasIntegral` or a direct squeeze with `aemeasurable_of_tendsto_metrizable_ae`; the Riemann integral must be the one of `ana.integral.riemann`, by lower and upper sums. (c) uses the dust.
- `ana.integrate.layers.proof`: `lintegral_eq_lintegral_meas_lt` (real functions); the text allows the value ∞ and any measure, so begin from simple functions.
- `ana.integrate.parameter.proof`: `continuous_of_dominated`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
- `ana.integrate.in-measure.proof`: `tendstoInMeasure_of_tendsto_eLpNorm`, `TendstoInMeasure.exists_seq_tendsto_ae`, `tendstoInMeasure_of_tendsto_ae`.
- `ana.integrate.exactly-when.proof`: `tendstoInMeasure_iff_tendsto_Lp_finite` with `UnifIntegrable`; the condition of the text is `UniformIntegrable` in the form `uniformIntegrable_iff`.
- Refuted claims, check the witness: `ana.integrate.false-parameter` (t³e^(−t²x)), `ana.integrate.false-mean` (running block), `ana.integrate.false-any-measure` (`Measure.count` on [0,1]).
- Problems: `x.ana.integrate.quarter-of-pi`, `x.ana.integrate.arctangent`, `x.ana.integrate.few-good-fractions` (`measure_limsup_atTop_eq_zero`).

### ana-density
- `ana.density.push-forward.proof`: `Measure.map_apply`, `lintegral_map`, `integrable_map_measure`, `integral_map`.
- `ana.density.decomposition.proof`: `Measure.haveLebesgueDecomposition_of_finiteMeasure`, `eq_singularPart`, `eq_rnDeriv`.
- `ana.density.derivative.proof`: `VitaliFamily.ae_tendsto_rnDeriv`, `IsUnifLocDoublingMeasure.vitaliFamily`, `Besicovitch.ae_tendsto_rnDeriv`. The balls of the text are open; Mathlib uses closed ones.
- `ana.density.signed.proof`: `SignedMeasure.exists_compl_positive_negative`, `SignedMeasure.toJordanDecomposition`.
- `ana.density.variation.proof`: `LocallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn`, `variationOnFromTo`, `LocallyBoundedVariationOn.ae_differentiableAt`. Continuity in (b) and the bound in (c) may need an own proof.
- Refuted claim, check the witness: `ana.density.false-no-point` (digits 0 and 2 in base three).
- Problems: `x.ana.density.disc` (`integral_comp_polarCoord_symm`), `x.ana.density.many-periods`, `x.ana.density.two-coins` (`strong_law_ae_real`).

## Review

- All 72 new atoms: each proof step by step, each witness, each number.
- Two older atoms were changed in their wording only: `ana.measure.space` (Lebesgue measure is no longer used "without proof", links added) and `set.size.vitali.proof` (last sentence). Both keep their claims.
- Designs `docs/proposals/levels/designs/measure.yaml`, `limit-integral.yaml`, `averages.yaml`: every claim in an answer, an opening and a note.

## Three readings (added 25 Dec, evening)

| Reading | Lean folder for claims (`mathematics.yaml`) and drills |
|---|---|
| `dev.ana.length.dust.half-a-stick` | `lean/Arche/Developments/HalfAStick/`, `lean/Arche/Drills/Items/HalfAStick.lean` |
| `dev.ana.measure.monotone.sorted-coins` | `…/SortedCoins/`, `…/SortedCoins.lean` |
| `dev.ana.measure.dominated.moving-block` | `…/MovingBlock/`, `…/MovingBlock.lean` |

- Certificates: 22 claims (8 + 8 + 6), each written out in full in the reading's `mathematics.yaml` with `status: open`, and 18 drills (six for each reading) in `library/drills/<reading>.yaml`, also open. The declaration names are already entered there.
- Hints: Scheffé's lemma (`MovingBlock`, claim 6) follows from `lintegral_liminf_le`; the integral of x^n e^(−x) is `Real.Gamma_nat_eq_factorial` with `Real.Gamma_eq_integral`; the sum of 1/n² is `hasSum_zeta_two`.
- Review: every sentence of the prose, the answers in the pauses, captions and margin notes, each drill with its explanation and its notes on wrong options.
- The writer has read the pages on screen at 1440 px and tested the layout at 390 px. No beginner test and no sceptic has been run.

## Placement questions, to be entered once the drills are certified

`tools/placement.py` accepts certified drills only. Proposed, two for each reading:
- length: `free-sets`, `one-over-k`
- values: `without-the-factor`, `reached-by-columns`
- three theorems: `find-the-roof`, `how-much-is-lost`

## Where to look first

`dev.ana.measure.dominated.moving-block` (the paragraph on slopes under the integral), `ana.density.derivative.proof` (step 3: measurability of the upper limit, and compact sets inside), `ana.integrate.exactly-when.proof` (remark: the example without a common bound), `ana.length.not-borel.proof`, `ana.length.no-length-inside.proof`.
