import Arche.Lessons.Next.N4Most.CountableComplete
import Mathlib.Analysis.Complex.Basic

/-!
The upper half of the plane with the fractions on its edge (`top.most.false-converse.witness`).
The plane is `ℂ` with its usual distance `|z - w|`, the distance of the plane.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N4Most.FalseConverse

open Set Metric

/-- The open upper half plane. -/
def P : Set ℂ := {z | 0 < z.im}

/-- The open upper half plane with the rational points of its edge. -/
def X : Set ℂ := P ∪ range fun q : ℚ => (⟨q, 0⟩ : ℂ)

lemma isOpen_P : IsOpen P := isOpen_lt continuous_const Complex.continuous_im

lemma im_nonneg (x : X) : 0 ≤ (x : ℂ).im := by
  rcases x.2 with h | ⟨q, hq⟩
  · exact le_of_lt h
  · rw [← hq]

/-- An open set of the plane contains with `z` a point above `z`. -/
lemma exists_above {W : Set ℂ} (hW : IsOpen W) {z : ℂ} (hz : z ∈ W) : ∃ w ∈ W, z.im < w.im := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hW z hz
  refine ⟨z + (ε / 2 : ℝ) * Complex.I, h ?_, by simpa using hε⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

/-- `P` is open and dense in `X`. -/
lemma P_dense : IsOpen {x : X | (x : ℂ) ∈ P} ∧ Dense {x : X | (x : ℂ) ∈ P} := by
  refine ⟨isOpen_P.preimage continuous_subtypeVal, dense_iff_inter_open.2 ?_⟩
  rintro V hV ⟨x, hx⟩
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  obtain ⟨w, hw, h⟩ := exists_above hW hx
  have hwP : w ∈ P := (im_nonneg x).trans_lt h
  exact ⟨⟨w, Or.inl hwP⟩, hw, hwP⟩

/-- For an open set `D` of `X` the part `D ∩ P` is open in the plane. -/
lemma isOpen_part {D : Set X} (hD : IsOpen D) : IsOpen (Subtype.val '' D ∩ P) := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hD
  have : Subtype.val '' (Subtype.val ⁻¹' W : Set X) ∩ P = W ∩ P := by
    rw [Subtype.image_preimage_coe]
    ext z
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Or.inl h.2, h.1⟩, h.2⟩⟩
  rw [this]
  exact hW.inter isOpen_P

/-- The hypothesis holds: in `X` the intersection of countably many dense open sets is dense. -/
lemma hypothesis (D : ℕ → Set X) (hD : ∀ n, IsOpen (D n)) (hd : ∀ n, Dense (D n)) :
    Dense (⋂ n, D n) := by
  rw [dense_iff_inter_open]
  intro V hV hVne
  -- `V ∩ P` is a nonempty open subset of the plane
  have hVP : (Subtype.val '' V ∩ P).Nonempty := by
    obtain ⟨x, hxV, hxP⟩ := P_dense.2.inter_open_nonempty V hV hVne
    exact ⟨x, ⟨x, hxV, rfl⟩, hxP⟩
  -- the sets `G n` are open and dense in the plane
  let G : ℕ → Set ℂ := fun n => (Subtype.val '' D n ∩ P) ∪ {z | z.im < 0}
  have hG : ∀ n, IsOpen (G n) := fun n =>
    (isOpen_part (hD n)).union (isOpen_lt Complex.continuous_im continuous_const)
  have hGd : ∀ n, Dense (G n) := by
    intro n
    rw [dense_iff_inter_open]
    rintro W hW ⟨z, hz⟩
    rcases lt_or_ge z.im 0 with h | h
    · exact ⟨z, hz, Or.inr h⟩
    · -- a nonempty open subset of `P` meets `D n`
      obtain ⟨w, hw, hzw⟩ := exists_above hW hz
      have hwP : w ∈ P := h.trans_lt hzw
      obtain ⟨y, hy, hyD⟩ := (hd n).inter_open_nonempty (Subtype.val ⁻¹' (W ∩ P))
        ((hW.inter isOpen_P).preimage continuous_subtypeVal) ⟨⟨w, Or.inl hwP⟩, hw, hwP⟩
      exact ⟨y, hy.1, Or.inl ⟨⟨y, hyD, rfl⟩, hy.2⟩⟩
  obtain ⟨z, ⟨⟨x, hxV, rfl⟩, hxP⟩, hz⟩ := (Baire.baire (isOpen_part hV) hVP).1 G hG hGd
  refine ⟨x, hxV, mem_iInter.2 fun n => ?_⟩
  rcases hz n with ⟨⟨y, hy, hyx⟩, -⟩ | h
  · exact Subtype.ext hyx ▸ hy
  · exact absurd (show (x : ℂ).im < 0 from h) (not_lt.2 (im_nonneg x))

/-- The rational points of the edge, as a subset of `X`. -/
def Q : Set X := {x | (x : ℂ).im = 0}

/-- The point `(q, 0)`. -/
def pt (q : ℚ) : Q := ⟨⟨⟨q, 0⟩, Or.inr ⟨q, rfl⟩⟩, rfl⟩

lemma pt_surjective : Function.Surjective pt := by
  rintro ⟨⟨z, hz | ⟨q, rfl⟩⟩, h0⟩
  · exact absurd h0 (ne_of_gt hz)
  · exact ⟨q, rfl⟩

lemma pt_injective : Function.Injective pt := by
  intro q r h
  have : ((q : ℝ)) = r := congrArg (fun x : Q => (x : ℂ).re) h
  exact_mod_cast this

lemma continuous_pt : Continuous pt := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have : (fun q : ℚ => (⟨q, 0⟩ : ℂ)) = fun q : ℚ => ((q : ℝ) : ℂ) := rfl
  rw [this]
  exact Complex.continuous_ofReal.comp Rat.continuous_coe_real

lemma isClosed_Q : IsClosed Q :=
  isClosed_eq (Complex.continuous_im.comp continuous_subtypeVal) continuous_const

/-- The set `Q` has no isolated point. -/
lemma no_isolated (x : Q) : ¬ IsOpen ({x} : Set Q) := by
  obtain ⟨q, rfl⟩ := pt_surjective x
  intro h
  have := h.preimage continuous_pt
  rw [← image_singleton, preimage_image_eq _ pt_injective] at this
  exact not_isOpen_singleton q this

/-- What fails: no complete metric on `X` has the same open sets. -/
lemma fails : ¬ ∃ m : MetricSpace X,
    CountableComplete.IsCompleteMetricFor (inferInstance : TopologicalSpace X) m := by
  -- the countable set `Q` has no complete metric with its open sets
  have : Countable Q := pt_surjective.countable
  have : Nonempty Q := ⟨pt 0⟩
  have key := CountableComplete.countable_complete.1 Q no_isolated
  rintro ⟨m, hm, hc⟩
  -- `Q` is closed, so it is complete for the metric `m`
  have closed : @IsClosed X m.toUniformSpace.toTopologicalSpace Q := by
    rw [hm]; exact isClosed_Q
  exact key ⟨@Subtype.metricSpace X (· ∈ Q) m, congrArg (TopologicalSpace.induced Subtype.val) hm,
    @IsClosed.completeSpace_coe X m.toUniformSpace hc Q closed⟩

/-- The claim that is refuted: a metric space in which the intersection of any countably many dense
open sets is dense has a complete metric with the same open sets. -/
def Claim : Prop :=
  ∀ (Y : Type) [t : MetricSpace Y],
    (∀ D : ℕ → Set Y, (∀ n, IsOpen (D n)) → (∀ n, Dense (D n)) → Dense (⋂ n, D n)) →
      ∃ m : MetricSpace Y, CountableComplete.IsCompleteMetricFor t.toUniformSpace.toTopologicalSpace m

/-- `top.most.false-converse.witness`. For the upper half plane with the rational points of its
edge the hypothesis of the claim holds and the conclusion fails. So the claim is false. -/
theorem false_converse :
    (∀ D : ℕ → Set X, (∀ n, IsOpen (D n)) → (∀ n, Dense (D n)) → Dense (⋂ n, D n)) ∧
    (¬ ∃ m : MetricSpace X,
      CountableComplete.IsCompleteMetricFor (inferInstance : TopologicalSpace X) m) ∧
    ¬ Claim :=
  ⟨hypothesis, fails, fun claim => fails (claim X hypothesis)⟩

end Arche.Lessons.Next.N4Most.FalseConverse
