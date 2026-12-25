import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-!
# The circle, glued from an interval and from the line

Certifies `top.built.eg-circle`. The circle is the set of the pairs of real numbers `(a, b)` with
`a² + b² = 1`, with the topology of a part of the product `ℝ × ℝ`.
-/

namespace Arche.Lessons.First.W4Topology.GluedCircle

open Set Topology

/-- The circle with radius `1` around the origin of the plane. -/
def S1 : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}

/-- `e(t) = (cos 2πt, sin 2πt)`. -/
noncomputable def e (t : ℝ) : S1 :=
  ⟨(Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)), Real.cos_sq_add_sin_sq _⟩

lemma continuous_e : Continuous e := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

lemma e_eq_iff (t t' : ℝ) : e t = e t' ↔ ∃ n : ℤ, t - t' = n := by
  have hpi := Real.two_pi_pos
  constructor
  · intro h
    have hc : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * t') :=
      congrArg (fun p : S1 => p.1.1) h
    have hs : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') :=
      congrArg (fun p : S1 => p.1.2) h
    have h1 : Real.cos (2 * Real.pi * t - 2 * Real.pi * t') = 1 := by
      rw [Real.cos_sub, hc, hs]
      nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * t')]
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
    refine ⟨n, mul_left_cancel₀ hpi.ne' ?_⟩
    linarith
  · rintro ⟨n, hn⟩
    have : 2 * Real.pi * t = 2 * Real.pi * t' + n * (2 * Real.pi) := by
      rw [← hn]
      ring
    apply Subtype.ext
    simp only [e, this, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma surjective_e : Function.Surjective e := by
  rintro ⟨⟨a, b⟩, hab⟩
  have hab' : a ^ 2 + b ^ 2 = 1 := hab
  have hpi := Real.two_pi_pos.ne'
  have hc : Real.cos (Real.arccos a) = a :=
    Real.cos_arccos (by nlinarith [sq_nonneg b]) (by nlinarith [sq_nonneg b])
  have hs : Real.sin (Real.arccos a) = |b| := by
    rw [Real.sin_arccos, ← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  rcases le_total 0 b with hb | hb
  · refine ⟨Real.arccos a / (2 * Real.pi), Subtype.ext ?_⟩
    simp only [e, mul_div_cancel₀ _ hpi, hc, hs, abs_of_nonneg hb]
  · refine ⟨-Real.arccos a / (2 * Real.pi), Subtype.ext ?_⟩
    simp only [e, mul_div_cancel₀ _ hpi, Real.cos_neg, Real.sin_neg, hc, hs, abs_of_nonpos hb,
      neg_neg]

/-- What is taken from `top.built.recognise` (a): if `f` is a quotient map and the gluing is
the relation `f(x) = f(x')`, the glued space is homeomorphic to the target. -/
theorem glued {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {f : X → Z}
    (hf : IsQuotientMap f) (s : Setoid X) (hs : ∀ x x', s x x' ↔ f x = f x') :
    ∃ h : Quotient s ≃ₜ Z, ∀ x, h (Quotient.mk s x) = f x := by
  let g : Quotient s → Z := Quotient.lift f fun x x' h => (hs x x').1 h
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨x⟩ ⟨x'⟩ h
      exact Quotient.sound ((hs x x').2 h)
    · intro z
      obtain ⟨x, rfl⟩ := hf.surjective z
      exact ⟨Quotient.mk s x, rfl⟩
  have hc : Continuous g := hf.continuous.quotient_lift _
  have ho : IsOpenMap g := by
    intro V hV
    rw [← hf.isOpen_preimage]
    have : f ⁻¹' (g '' V) = Quotient.mk s ⁻¹' V := by
      ext x
      exact hg.injective.mem_set_image (a := Quotient.mk s x)
    rw [this]
    exact hV.preimage continuous_quotient_mk'
  exact ⟨(Equiv.ofBijective g hg).toHomeomorphOfContinuousOpen hc ho, fun _ => rfl⟩

/-- What is taken from `top.built.recognise` (b). -/
theorem quotient_of_compact {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Z] {f : X → Z} (hf : Continuous f) (hs : Function.Surjective f) :
    IsQuotientMap f :=
  hf.isClosedMap.isQuotientMap hf hs

/-! ### From the interval -/

/-- The interval `[0,1]`. -/
abbrev I : Type := Icc (0 : ℝ) 1

/-- The restriction of `e` to `[0,1]`. -/
noncomputable def e₀ (t : I) : S1 := e t

lemma continuous_e₀ : Continuous e₀ := continuous_e.comp continuous_subtypeVal

lemma surjective_e₀ : Function.Surjective e₀ := by
  intro p
  obtain ⟨t, rfl⟩ := surjective_e p
  refine ⟨⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  exact (e_eq_iff _ _).2 ⟨-⌊t⌋, by push_cast; linarith [Int.self_sub_floor t]⟩

/-- `e₀` identifies the two ends and no other points. -/
lemma e₀_eq_iff (t t' : I) :
    e₀ t = e₀ t' ↔ t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) := by
  rw [e₀, e₀, e_eq_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨t, h0, h1⟩ := t
    obtain ⟨t', h0', h1'⟩ := t'
    simp only at hn
    have hlo : (-1 : ℤ) ≤ n := by
      have : (-1 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hhi : n ≤ (1 : ℤ) := by
      have : (n : ℝ) ≤ 1 := by linarith
      exact_mod_cast this
    simp only [Subtype.ext_iff, Icc.coe_zero, Icc.coe_one]
    interval_cases n <;> push_cast at hn
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩

instance : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc

lemma isQuotientMap_e₀ : IsQuotientMap e₀ := quotient_of_compact continuous_e₀ surjective_e₀

/-- The smallest equivalence relation on `[0,1]` for which `0` and `1` are equivalent. -/
def ends : Setoid I := Relation.EqvGen.setoid fun t t' => t = 0 ∧ t' = 1

lemma ends_iff (t t' : I) : ends t t' ↔ e₀ t = e₀ t' := by
  constructor
  · intro h
    induction h with
    | rel t t' h => exact (e₀_eq_iff _ _).2 (Or.inr (Or.inl h))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · rw [e₀_eq_iff]
    rintro (rfl | h | h)
    · exact ends.refl _
    · exact Relation.EqvGen.rel _ _ h
    · exact ends.symm (Relation.EqvGen.rel _ _ h.symm)

/-! ### From the line -/

/-- `t ∼ t'` if `t - t'` is an integer. -/
def shifts : Setoid ℝ where
  r t t' := ∃ n : ℤ, t - t' = n
  iseqv :=
    { refl := fun _ => ⟨0, by simp⟩
      symm := fun ⟨n, hn⟩ => ⟨-n, by push_cast; linarith⟩
      trans := fun ⟨n, hn⟩ ⟨m, hm⟩ => ⟨n + m, by push_cast; linarith⟩ }

/-- `e` is a quotient map, because its restriction `e₀` is one. -/
lemma isQuotientMap_e : IsQuotientMap e := by
  refine ⟨isCoinducing_iff.2 fun V => ⟨?_, fun hV => hV.preimage continuous_e⟩, surjective_e⟩
  intro hV
  have h₀ : IsOpen (e₀ ⁻¹' V) := hV.preimage continuous_subtypeVal
  exact isQuotientMap_e₀.isOpen_preimage.1 h₀

/-! ### What lies above a point -/

/-- The points of the line above a point of the circle. -/
abbrev Above (p : S1) : Type := {t : ℝ // e t = p}

/-- The integers act on them by shifts. -/
instance (p : S1) : AddAction ℤ (Above p) where
  vadd n t := ⟨t + n, ((e_eq_iff _ _).2 ⟨n, by ring⟩).trans t.2⟩
  zero_vadd t := Subtype.ext (show (t : ℝ) + ((0 : ℤ) : ℝ) = t by simp)
  add_vadd m n t := Subtype.ext
    (show (t : ℝ) + ((m + n : ℤ) : ℝ) = t + (n : ℝ) + (m : ℝ) by push_cast; ring)

lemma coe_vadd {p : S1} (n : ℤ) (t : Above p) : ((n +ᵥ t : Above p) : ℝ) = t + n := rfl

/-- Any two points above `p` differ by exactly one shift. -/
lemma exactly_one {p : S1} (t t' : Above p) : ∃! n : ℤ, n +ᵥ t = t' := by
  obtain ⟨n, hn⟩ := (e_eq_iff t' t).1 (t'.2.trans t.2.symm)
  refine ⟨n, Subtype.ext (by rw [coe_vadd]; linarith), fun m hm => ?_⟩
  have h : (t : ℝ) + m = t' := congrArg Subtype.val hm
  have : (m : ℝ) = n := by linarith
  exact_mod_cast this

/-- Certifies `top.built.eg-circle`: the map `e`, the two gluings and the points above a point. -/
theorem circle :
    (Continuous e ∧ Function.Surjective e ∧ ∀ t t', e t = e t' ↔ ∃ n : ℤ, t - t' = n) ∧
    (IsQuotientMap e₀ ∧ (∀ t t' : I, t ≠ t' → e₀ t = e₀ t' → ({t, t'} : Set I) = {0, 1}) ∧
      ∃ h : Quotient ends ≃ₜ S1, ∀ t : I, h (Quotient.mk ends t) = e t) ∧
    (IsQuotientMap e ∧ ∃ h : Quotient shifts ≃ₜ S1, ∀ t, h (Quotient.mk shifts t) = e t) ∧
    (∀ t s : ℝ, e s = e t ↔ ∃ n : ℤ, s = t + n) ∧
    (∀ p : S1, Nonempty (Above p) ∧ (∀ (n : ℤ) (t : Above p), n +ᵥ t = t → n = 0) ∧
      (∀ t t' : Above p, ∃ n : ℤ, n +ᵥ t = t') ∧ ∀ t t' : Above p, ∃! n : ℤ, n +ᵥ t = t') := by
  refine ⟨⟨continuous_e, surjective_e, e_eq_iff⟩, ⟨isQuotientMap_e₀, fun t t' hne h => ?_,
    glued isQuotientMap_e₀ ends ends_iff⟩,
    ⟨isQuotientMap_e, glued isQuotientMap_e shifts fun t t' => (e_eq_iff t t').symm⟩,
    fun t s => ?_, fun p => ⟨?_, fun n t h => ?_, fun t t' => (exactly_one t t').exists,
      exactly_one⟩⟩
  · rcases (e₀_eq_iff t t').1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [absurd h hne, rfl, pair_comm _ _]
  · rw [e_eq_iff]
    exact exists_congr fun n => sub_eq_iff_eq_add'
  · obtain ⟨t, ht⟩ := surjective_e p
    exact ⟨⟨t, ht⟩⟩
  · exact (exactly_one t t).unique h (zero_vadd ℤ t)

end Arche.Lessons.First.W4Topology.GluedCircle
