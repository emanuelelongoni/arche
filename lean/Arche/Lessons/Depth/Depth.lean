import Arche.Lessons.Depth.Associated
import Mathlib.RingTheory.Regular.Category
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic

set_option linter.dupNamespace false

namespace Arche.Lessons.Depth.Depth

open Arche.Lessons.Depth.Shared RingTheory.Sequence IsLocalRing Submodule Pointwise
open CategoryTheory Abelian

universe u
variable (R : Type u) [CommRing R] [IsLocalRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- `Ext^i(k, M)` for the residue field `k = R/m`. -/
abbrev ExtK (i : ℕ) : Type u :=
  Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R M) i

variable {R M}

/-- Step 1. The multiplication by `x` on `Ext^i(k, M)` is induced by the multiplication by `x`
on `k`, and that map is zero. -/
lemma killsExt {x : R} (hx : x ∈ maximalIdeal R) {i : ℕ} (c : ExtK R M i) :
    c.comp (Ext.mk₀ (x • 𝟙 (ModuleCat.of R M))) (add_zero i) = 0 := by
  have zero : x • 𝟙 (ModuleCat.of R (ResidueField R)) = 0 := by
    ext v
    change x • v = 0
    obtain ⟨a, rfl⟩ := residue_surjective v
    change residue R x * residue R a = 0
    rw [(residue_eq_zero_iff x).mpr hx, zero_mul]
  have move : c.comp (Ext.mk₀ (x • 𝟙 (ModuleCat.of R M))) (add_zero i) =
      (Ext.mk₀ (x • 𝟙 (ModuleCat.of R (ResidueField R)))).comp c (zero_add i) := by
    simp [Ext.mk₀_smul]
  rw [move, zero, Ext.mk₀_zero, Ext.zero_comp]

section Shift
variable {x : R} (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular M x)

/-- The map `Ext^i(k, M) → Ext^i(k, M/xM)`. -/
noncomputable def toQuot (x : R) (i : ℕ) : ExtK R M i →+ ExtK R (QuotSMulTop x M) i :=
  (Ext.mk₀ (ModuleCat.smulShortComplex (ModuleCat.of R M) x).g).postcomp _ (add_zero i)

/-- The connecting map `Ext^i(k, M/xM) → Ext^(i+1)(k, M)`. -/
noncomputable def connect (i : ℕ) : ExtK R (QuotSMulTop x M) i →+ ExtK R M (i+1) :=
  (IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R M) reg).extClass.postcomp _ rfl

include hx reg in
/-- Step 2. The long sequence of `0 → M → M → M/xM → 0` splits into short exact sequences. -/
lemma shortSequences (i : ℕ) : Function.Injective (toQuot (M := M) x i) ∧
    Function.Exact (toQuot (M := M) x i) (connect reg i) ∧
    Function.Surjective (connect reg i) := by
  have S := IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R M) reg
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨b, rfl⟩ := Ext.covariant_sequence_exact₂ _ S c hc
    exact killsExt hx b
  · intro c
    constructor
    · exact Ext.covariant_sequence_exact₃ _ S c rfl
    · rintro ⟨b, rfl⟩
      change (b.comp (Ext.mk₀ _) (add_zero i)).comp S.extClass (rfl : i + 1 = i + 1) = 0
      rw [Ext.comp_assoc_of_second_deg_zero, S.comp_extClass, Ext.comp_zero]
  · intro c
    exact Ext.covariant_sequence_exact₁ _ S c (killsExt hx c) rfl

include hx reg in
/-- Step 2. `Ext^i(k, M/xM)` vanishes if and only if its two neighbours vanish. -/
lemma vanish_iff (i : ℕ) : Subsingleton (ExtK R (QuotSMulTop x M) i) ↔
    Subsingleton (ExtK R M i) ∧ Subsingleton (ExtK R M (i+1)) := by
  obtain ⟨inj, ex, sur⟩ := shortSequences hx reg i
  constructor
  · intro h
    exact ⟨inj.subsingleton, sur.subsingleton⟩
  · rintro ⟨h1, h2⟩
    have zero (c : ExtK R (QuotSMulTop x M) i) : c = 0 := by
      obtain ⟨b, rfl⟩ := (ex c).mp (Subsingleton.elim _ _)
      rw [Subsingleton.elim b 0, map_zero]
    exact ⟨fun a b => (zero a).trans (zero b).symm⟩

end Shift

/-- `Hom(k, M)` is not zero if and only if the maximal ideal kills a nonzero element. -/
lemma hom_iff : Nontrivial (ExtK R M 0) ↔ ∃ z : M, z ≠ 0 ∧ ∀ a ∈ maximalIdeal R, a • z = 0 := by
  have e : ExtK R M 0 ≃ (ResidueField R →ₗ[R] M) :=
    (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).toEquiv
  rw [e.nontrivial_congr]
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_ne (0 : ResidueField R →ₗ[R] M)
    refine ⟨f 1, fun h1 => hf ?_, fun a ha => ?_⟩
    · ext v
      obtain ⟨a, rfl⟩ := residue_surjective v
      have : residue R a = a • (1 : ResidueField R) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [this, map_smul, h1, smul_zero, LinearMap.zero_apply]
    · rw [← map_smul, Algebra.smul_def, mul_one]
      change f (residue R a) = 0
      rw [(residue_eq_zero_iff a).mpr ha, map_zero]
  · rintro ⟨z, hz, h⟩
    let f : (R ⧸ maximalIdeal R) →ₗ[R] M :=
      (maximalIdeal R).liftQ (LinearMap.toSpanSingleton R M z) fun a ha => by simpa using h a ha
    have f1 : f (Submodule.Quotient.mk 1) = z :=
      (liftQ_apply _ _ _).trans (one_smul R z)
    refine ⟨⟨f, 0, fun h0 => hz ?_⟩⟩
    rw [← f1]
    exact LinearMap.congr_fun h0 _

/-- Step 2, last assertion. -/
lemma zero_iff [IsNoetherianRing R] [Module.Finite R M] :
    Nontrivial (ExtK R M 0) ↔ ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular M x := by
  rw [hom_iff]
  constructor
  · rintro ⟨z, hz, h⟩ x hx
    exact not_regular_iff.mpr ⟨z, hz, h x hx⟩
  · exact Associated.kills (maximalIdeal R)

variable (R M) in
/-- `e(M) = n`: the least degree in which `Ext(k, M)` is not zero is `n`. -/
def First (n : ℕ) : Prop := (∀ i < n, Subsingleton (ExtK R M i)) ∧ Nontrivial (ExtK R M n)

lemma First.unique {m n : ℕ} (h : First R M m) (h' : First R M n) : m = n := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact not_subsingleton_iff_nontrivial.mpr h.2 (h'.1 m lt)
  · exact not_subsingleton_iff_nontrivial.mpr h'.2 (h.1 n lt)

/-- Step 2. `e(M) = e(M/xM) + 1`. -/
lemma first_iff [IsNoetherianRing R] [Module.Finite R M] {x : R} (hx : x ∈ maximalIdeal R)
    (reg : IsSMulRegular M x) (n : ℕ) :
    First R (QuotSMulTop x M) n ↔ First R M (n+1) := by
  have h0 : Subsingleton (ExtK R M 0) := by
    by_contra h
    exact zero_iff.mp (not_subsingleton_iff_nontrivial.mp h) x hx reg
  simp only [First, ← not_subsingleton_iff_nontrivial, vanish_iff hx reg]
  constructor
  · rintro ⟨low, top⟩
    have all : ∀ i < n+1, Subsingleton (ExtK R M i)
      | 0, _ => h0
      | i+1, hi => (low i (by omega)).2
    exact ⟨all, fun h => top ⟨all n n.lt_succ_self, h⟩⟩
  · rintro ⟨low, top⟩
    exact ⟨fun i hi => ⟨low i (by omega), low (i+1) (by omega)⟩, fun h => top h.2⟩

/-- Step 3, one step: a further member makes the submodule `x₁M + ⋯ + xₙM` strictly larger. -/
lemma strict [Module.Finite R M] [Nontrivial M] (rs : List R) (y : R)
    (h : RegularIn R M (rs ++ [y])) :
    (Ideal.ofList rs • ⊤ : Submodule R M) < Ideal.ofList (rs ++ [y]) • ⊤ := by
  obtain ⟨reg, mem⟩ := h
  have hy : y ∈ Ideal.ofList (rs ++ [y]) := Ideal.subset_span (by simp)
  have le : Ideal.ofList rs ≤ Ideal.ofList (rs ++ [y]) :=
    Ideal.span_mono fun r hr => List.mem_append_left _ hr
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at reg
  refine lt_of_le_of_ne (smul_mono_left le) fun e => ?_
  have : Nontrivial (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) := by
    rw [Submodule.Quotient.nontrivial_iff]
    intro h
    refine (bot_ne_top (α := Submodule R M)) (Submodule.eq_bot_of_le_smul_of_le_jacobson
      (maximalIdeal R) ⊤ Module.Finite.fg_top (h.ge.trans (smul_mono_left ?_))
      (ringJacobson_eq_maximalIdeal R).ge).symm
    exact Ideal.span_le.mpr fun r hr => mem r (List.mem_append_left _ hr)
  obtain ⟨v, hv⟩ := exists_ne (0 : M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M))
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine hv (regular_iff.mp reg.2 _ ?_)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, e]
  exact smul_mem_smul hy mem_top

/-- Step 3. Every regular sequence can be extended to a maximal one. -/
lemma extend [IsNoetherianRing R] [Module.Finite R M] [Nontrivial M] (rs : List R)
    (h : RegularIn R M rs) : ∃ ts, MaximalIn R M (rs ++ ts) := by
  generalize e : (Ideal.ofList rs • ⊤ : Submodule R M) = N
  induction N using WellFoundedGT.induction generalizing rs with
  | _ N ih =>
    by_cases max : MaximalIn R M rs
    · exact ⟨[], by simpa using max⟩
    simp only [MaximalIn, h, true_and] at max
    push Not at max
    obtain ⟨y, -, hy⟩ := max
    obtain ⟨ts, hts⟩ := ih _ (e ▸ strict rs y hy) (rs ++ [y]) hy rfl
    exact ⟨y :: ts, by simpa using hts⟩

/-- Step 4. A maximal regular sequence of length `n` gives `e(M) = n`. -/
lemma first_of_maximal [IsNoetherianRing R] (rs : List R) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      MaximalIn R M rs → First R M rs.length := by
  induction rs with
  | nil =>
    intro M _ _ _ h
    exact ⟨by simp, zero_iff.mpr (maximalIn_nil.mp h)⟩
  | cons x rs ih =>
    intro M _ _ _ h
    obtain ⟨hx, reg, h⟩ := maximalIn_cons.mp h
    exact (first_iff hx reg _).mp (ih _ h)

variable [IsNoetherianRing R] [Module.Finite R M] [Nontrivial M]

/-- The depth is attained by a maximal regular sequence. -/
lemma attained : ∃ rs, MaximalIn R M rs ∧ rs.length = depth R M := by
  obtain ⟨ts, h⟩ := extend (R := R) (M := M) [] ⟨.nil R M, by simp⟩
  exact Nat.sInf_mem (s := {n | ∃ rs, MaximalIn R M rs ∧ rs.length = n}) ⟨_, _, h, rfl⟩

lemma first_depth : First R M (depth R M) := by
  obtain ⟨rs, h, e⟩ := attained (R := R) (M := M)
  exact e ▸ first_of_maximal rs M h

/-- ring.depth.depth.proof, parts (a) to (d) and the last remark. Part (d) is stated as
`depth M/xM + 1 = depth M`. -/
theorem depthTheorem :
    (∀ rs, RegularIn R M rs → ∃ ts, MaximalIn R M (rs ++ ts)) ∧
    (∀ rs, MaximalIn R M rs → rs.length = depth R M) ∧
    ((∀ i < depth R M, Subsingleton (ExtK R M i)) ∧ Nontrivial (ExtK R M (depth R M))) ∧
    (∀ x ∈ maximalIdeal R, IsSMulRegular M x → depth R (QuotSMulTop x M) + 1 = depth R M) ∧
    (depth R M = 0 ↔ ∃ z : M, z ≠ 0 ∧ ∀ a ∈ maximalIdeal R, a • z = 0) := by
  refine ⟨extend, fun rs h => (first_of_maximal rs M h).unique first_depth, first_depth,
    fun x hx reg => ?_, ?_⟩
  · have := quotient_nontrivial (M := M) hx
    exact ((first_iff hx reg _).mp first_depth).unique first_depth
  · rw [← hom_iff]
    constructor
    · intro h
      exact h ▸ (first_depth (R := R) (M := M)).2
    · intro h
      exact first_depth.unique ⟨by simp, h⟩

/-- Part (d) for later use. -/
lemma depth_quot {x : R} (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular M x) :
    depth R (QuotSMulTop x M) + 1 = depth R M :=
  (depthTheorem (R := R) (M := M)).2.2.2.1 x hx reg

lemma depth_eq_zero_iff : depth R M = 0 ↔ ∃ z : M, z ≠ 0 ∧ ∀ a ∈ maximalIdeal R, a • z = 0 :=
  (depthTheorem (R := R) (M := M)).2.2.2.2

/-- Positive depth gives a regular element in the maximal ideal. -/
lemma exists_regular (h : depth R M ≠ 0) : ∃ x ∈ maximalIdeal R, IsSMulRegular M x := by
  by_contra! no
  exact h (depth_eq_zero_iff.mpr (Associated.kills _ no))

end Arche.Lessons.Depth.Depth
