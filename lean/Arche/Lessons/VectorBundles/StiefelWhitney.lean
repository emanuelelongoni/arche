import Arche.Lessons.VectorBundles.Projections
import Mathlib.Topology.Algebra.Projectivization
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod

/-! top.bundles.stiefel-whitney.proof. -/

noncomputable section
open Set Topology Polynomial
open scoped LinearAlgebra.Projectivization
namespace Arche.Lessons.VectorBundles.StiefelWhitney
open Shared Shared.VBundle

/-! ### The algebra -/

/-- `𝔽₂[a]/(a^(n+1))`. -/
abbrev A (n : ℕ) := AdjoinRoot (X ^ (n + 1) : (ZMod 2)[X])

/-- The class `a`. -/
def a (n : ℕ) : A n := AdjoinRoot.root _

lemma a_pow (n : ℕ) : a n ^ (n + 1) = 0 := by
  have := AdjoinRoot.eval₂_root (X ^ (n + 1) : (ZMod 2)[X])
  simpa [a] using this

lemma two (n : ℕ) (x : A n) : x + x = 0 := by
  have h : (2 : ZMod 2) = 0 := rfl
  have : (2 : A n) = 0 := by
    have := congrArg (algebraMap (ZMod 2) (A n)) h
    rwa [map_ofNat, map_zero] at this
  rw [← two_mul, this, zero_mul]

/-- `(1 + a)(1 + a + ⋯ + a^n) = 1 + 2(a + ⋯ + a^n) + a^(n+1) = 1`. -/
lemma geometric (n : ℕ) : (1 + a n) * ∑ i ∈ Finset.range (n + 1), a n ^ i = 1 := by
  have e : (1 + a n) * ∑ i ∈ Finset.range (n + 1), a n ^ i =
      1 + (∑ i ∈ Finset.range n, a n ^ (i + 1) + ∑ i ∈ Finset.range n, a n ^ (i + 1)) +
        a n ^ (n + 1) := by
    have h1 := Finset.sum_range_succ' (fun i => a n ^ i) n
    have h2 := Finset.sum_range_succ (fun i => a n ^ (i + 1)) n
    have h3 : a n * ∑ i ∈ Finset.range (n + 1), a n ^ i =
        ∑ i ∈ Finset.range (n + 1), a n ^ (i + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (pow_succ' _ _).symm
    rw [add_mul, one_mul, h3, h1, h2, pow_zero]
    ring
  rw [e, two, a_pow, add_zero, add_zero]

/-- The coefficient of `a^n`, from the basis `1, a, …, a^n` of `A`. -/
def top (n : ℕ) : A n →ₗ[ZMod 2] ZMod 2 :=
  (Polynomial.lcoeff (ZMod 2) n).comp (AdjoinRoot.modByMonicHom (monic_X_pow (n + 1)))

lemma top_pow (n i : ℕ) (hi : i ≤ n) : top n (a n ^ i) = if i = n then 1 else 0 := by
  have e : a n ^ i = AdjoinRoot.mk _ (X ^ i) := by simp [a]
  have d : (X ^ i : (ZMod 2)[X]) %ₘ (X ^ (n + 1)) = X ^ i := by
    rw [Polynomial.modByMonic_eq_self_iff (monic_X_pow _)]
    simp only [degree_X_pow]
    exact_mod_cast Nat.lt_succ_of_le hi
  rw [top, LinearMap.comp_apply, e, AdjoinRoot.modByMonicHom_mk, d, lcoeff_apply, coeff_X_pow]
  simp [eq_comm]

/-! ### The bundle of the lines of a projective space -/

/-- `ℝPⁿ`, the space of the lines through `0` in `ℝ^(n+1)`, with the quotient topology. -/
abbrev RP (n : ℕ) := ℙ ℝ (Fin (n + 1) → ℝ)

variable {n : ℕ}

/-- The fibre at a line is this line. -/
abbrev Line (L : RP n) : Type := L.submodule

/-- The space of all pairs of a line and a vector in it, as a subspace of the product. -/
instance lineTop : TopologicalSpace (Pt (Line (n := n))) :=
  .induced (fun e => (e.base, (e.vec : Fin (n + 1) → ℝ))) inferInstance

lemma line_continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → Pt (Line (n := n))} :
    Continuous f ↔ Continuous (fun z => (f z).base) ∧
      Continuous fun z => ((f z).vec : Fin (n + 1) → ℝ) := by
  rw [continuous_induced_rng]; exact continuous_prodMk

/-- The vector of the line whose coordinate with the number `i` is `1`. -/
def basis (i : Fin (n + 1)) (L : RP n) : Fin (n + 1) → ℝ := (L.rep i)⁻¹ • L.rep

lemma rep_mem (L : RP n) : L.rep ∈ L.submodule := by
  rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _

lemma basis_mk (i : Fin (n + 1)) (v : Fin (n + 1) → ℝ) (hv : v ≠ 0) :
    basis i (Projectivization.mk ℝ v hv) = (v i)⁻¹ • v := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  have c0 : (c : ℝ) ≠ 0 := c.ne_zero
  rw [basis, ← hc]
  ext j
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, mul_inv]
  field_simp

/-- The lines that are not in the hyperplane `x_i = 0`. -/
def chart (i : Fin (n + 1)) : Set (RP n) := {L | L.rep i ≠ 0}

lemma mk_chart (i : Fin (n + 1)) (v : {v : Fin (n + 1) → ℝ // v ≠ 0}) :
    Projectivization.mk' ℝ v ∈ chart i ↔ v.1 i ≠ 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v.1 v.2
  change (Projectivization.mk ℝ v.1 v.2).rep i ≠ 0 ↔ _
  rw [← hc]
  simp [Units.smul_def]

lemma chart_open (i : Fin (n + 1)) : IsOpen (chart (n := n) i) := by
  rw [← (Projectivization.isOpenQuotientMap_mk' (K := ℝ)).isQuotientMap.isOpen_preimage]
  have : Projectivization.mk' ℝ ⁻¹' chart (n := n) i = {v | v.1 i ≠ 0} := by
    ext v; exact mk_chart i v
  rw [this]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtypeVal) continuous_const

lemma basis_continuous (i : Fin (n + 1)) : Continuous fun L : chart (n := n) i => basis i L.1 := by
  suffices h : ContinuousOn (basis i) (chart (n := n) i) from
    continuousOn_iff_continuous_domRestrict.1 h
  intro L hL
  obtain ⟨v, rfl⟩ := (Projectivization.isOpenQuotientMap_mk' (K := ℝ)).surjective L
  refine ContinuousAt.continuousWithinAt ?_
  rw [← (Projectivization.isOpenQuotientMap_mk' (K := ℝ)).continuousAt_comp_iff]
  have e : basis i ∘ Projectivization.mk' ℝ = fun v : {v : Fin (n + 1) → ℝ // v ≠ 0} =>
      (v.1 i)⁻¹ • v.1 := funext fun v => basis_mk i v.1 v.2
  rw [e]
  have h : v.1 i ≠ 0 := (mk_chart i v).1 hL
  exact (((continuous_apply i).comp continuous_subtypeVal :
    Continuous fun v : {v : Fin (n + 1) → ℝ // v ≠ 0} => v.1 i).continuousAt.inv₀
    h).smul continuous_subtypeVal.continuousAt

lemma mem_eq (i : Fin (n + 1)) {L : RP n} (hL : L ∈ chart i) {v : Fin (n + 1) → ℝ}
    (hv : v ∈ L.submodule) : v i • basis i L = v := by
  rw [Projectivization.submodule_eq] at hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have : L.rep i ≠ 0 := hL
  ext j
  simp only [basis, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- A frame over the lines with `x_i ≠ 0`. -/
def lineFrame (i : Fin (n + 1)) : Frame ℝ (Line (n := n)) (chart i) 1 where
  equiv L := {
    toFun := fun c => ⟨c 0 • basis i L.1, L.1.submodule.smul_mem _
      (L.1.submodule.smul_mem _ (rep_mem L.1))⟩
    map_add' := fun c d => Subtype.ext (by simp [add_smul])
    map_smul' := fun c d => Subtype.ext (by simp [mul_smul])
    invFun := fun v _ => v.1 i
    left_inv := fun c => by
      have : L.1.rep i ≠ 0 := L.2
      ext j
      fin_cases j
      simp [basis, this]
    right_inv := fun v => Subtype.ext (mem_eq i L.2 v.2) }
  cont := line_continuous_iff.2 ⟨by fun_prop,
    ((continuous_apply 0).comp continuous_snd).smul ((basis_continuous i).comp continuous_fst)⟩
  cont_symm := continuous_pi fun _ => (continuous_apply i).comp
    ((line_continuous_iff.1 continuous_id).2.comp continuous_subtypeVal)

/-- The line bundle `γ` over `ℝPⁿ` whose fibre at a line is this line. -/
def γ (n : ℕ) : VBundle.{0, 0} ℝ (RP n) where
  Fib := Line
  top := lineTop
  cont_base := (line_continuous_iff.1 continuous_id).1
  exists_frame L := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 L.rep_ne_zero
    exact ⟨chart i, chart_open i, hi, 1, ⟨lineFrame i⟩⟩

/-! ### The theorem -/

/-- The four quoted properties of the Stiefel–Whitney class. -/
structure IsClass (w : VBundle.{0, 0} ℝ (RP n) → A n) : Prop where
  iso : ∀ E F, Isom E F → w E = w F
  rank : ∀ E k, E.HasRank k → ∃ c : ℕ → ZMod 2,
    w E = 1 + ∑ i ∈ Finset.range k, c (i + 1) • a n ^ (i + 1)
  sum : ∀ E F, w (E.sum F) = w E * w F
  line : w (γ n) = 1 + a n
  trivial : ∀ E, E.IsTrivial → w E = 1

/-- Step 1: the class of a complement of `γ` is `1 + a + ⋯ + a^n`. -/
theorem class_complement {w : VBundle.{0, 0} ℝ (RP n) → A n} (hw : IsClass w)
    (F : VBundle.{0, 0} ℝ (RP n)) (h : ((γ n).sum F).IsTrivial) :
    w F = ∑ i ∈ Finset.range (n + 1), a n ^ i := by
  have h1 : (1 + a n) * w F = 1 := by rw [← hw.line, ← hw.sum, hw.trivial _ h]
  -- the inverse of `1 + a` is unique
  calc w F = ((1 + a n) * ∑ i ∈ Finset.range (n + 1), a n ^ i) * w F := by rw [geometric, one_mul]
    _ = (∑ i ∈ Finset.range (n + 1), a n ^ i) * ((1 + a n) * w F) := by ring
    _ = _ := by rw [h1, mul_one]

/-- top.bundles.stiefel-whitney.proof. If classes with the four properties exist, a bundle `F` of
rank `k` for which `γ ⊕ F` is trivial has `k ≥ n`. -/
theorem complement_rank (_hn : 1 ≤ n) {w : VBundle.{0, 0} ℝ (RP n) → A n} (hw : IsClass w)
    (F : VBundle.{0, 0} ℝ (RP n)) (k : ℕ) (hk : F.HasRank k) (h : ((γ n).sum F).IsTrivial) :
    n ≤ k := by
  -- the coefficient of `a^n` in `w(F)` is `1`
  have h1 : top n (w F) = 1 := by
    rw [class_complement hw F h, map_sum, Finset.sum_eq_single n]
    · rw [top_pow n n le_rfl, ite_eq_left rfl]
    · intro i hi hin
      rw [top_pow n i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), ite_eq_right hin]
    · simp
  -- for `k < n` the second property gives the coefficient `0`
  by_contra hlt
  obtain ⟨c, hc⟩ := hw.rank F k hk
  have h0 : top n (w F) = 0 := by
    rw [hc, map_add, map_sum, ← pow_zero (a n), top_pow n 0 (Nat.zero_le _), ite_eq_right (by omega),
      zero_add]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [map_smul, top_pow n (i + 1) (by omega), ite_eq_right (by omega), smul_zero]
  exact one_ne_zero (h1.symm.trans h0)

/-! ### Remarks: the bound is reached -/

open Matrix Projections

/-- The orthogonal projection `v vᵀ / (v · v)` onto the line of `v`. -/
def lineProj : C(RP n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  ⟨fun L => (L.rep ⬝ᵥ L.rep)⁻¹ • vecMulVec L.rep L.rep, by
    rw [Projectivization.continuous_iff]
    have e : (fun L : RP n => (L.rep ⬝ᵥ L.rep)⁻¹ • vecMulVec L.rep L.rep) ∘ Projectivization.mk' ℝ =
        fun v => (v.1 ⬝ᵥ v.1)⁻¹ • vecMulVec v.1 v.1 := funext fun v => by
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v.1 v.2
      have c0 : (c : ℝ) ≠ 0 := c.ne_zero
      have v0 : v.1 ⬝ᵥ v.1 ≠ 0 := fun h => v.2 (dotProduct_self_eq_zero.1 h)
      simp only [Function.comp_apply, Projectivization.mk'_eq_mk]
      rw [← hc]
      ext i j
      simp only [Units.smul_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, Matrix.smul_apply,
        vecMulVec_apply, Pi.smul_apply]
      field_simp
    rw [e]
    have cv : Continuous fun v : {v : Fin (n + 1) → ℝ // v ≠ 0} => v.1 := continuous_subtypeVal
    exact ((cv.dotProduct cv).inv₀ fun v h => v.2 (dotProduct_self_eq_zero.1 h)).smul
      (cv.matrix_vecMulVec cv)⟩

lemma lineProj_mulVec (L : RP n) (v : Fin (n + 1) → ℝ) :
    lineProj L *ᵥ v = ((L.rep ⬝ᵥ L.rep)⁻¹ * (L.rep ⬝ᵥ v)) • L.rep := by
  change ((L.rep ⬝ᵥ L.rep)⁻¹ • vecMulVec L.rep L.rep) *ᵥ v = _
  rw [smul_mulVec, vecMulVec_mulVec]
  ext i; simp; ring

lemma rep_dot (L : RP n) : L.rep ⬝ᵥ L.rep ≠ 0 :=
  fun h => L.rep_ne_zero (dotProduct_self_eq_zero.1 h)

lemma lineProj_mul (L : RP n) : lineProj L * lineProj L = lineProj L := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, lineProj_mulVec, lineProj_mulVec, dotProduct_smul]
  have := rep_dot L
  congr 1
  simp only [smul_eq_mul]
  field_simp

lemma fix_lineProj (L : RP n) : L.submodule = fix (lineProj L) := by
  ext v
  rw [mem_fix, lineProj_mulVec, Projectivization.submodule_eq, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have := rep_dot L
    rw [dotProduct_smul]
    congr 1
    simp only [smul_eq_mul]
    field_simp
  · exact fun h => ⟨_, h⟩

/-- top.bundles.stiefel-whitney.proof, remarks. The vectors that are perpendicular to a line form a
bundle of rank `n` whose sum with `γ` is trivial. -/
theorem bound_reached (n : ℕ) : ∃ F : VBundle.{0, 0} ℝ (RP n), F.HasRank n ∧
    (∀ L, ∃ i : F.Fib L →ₗ[ℝ] (Fin (n + 1) → ℝ), Function.Injective i ∧
      ∀ v, v ∈ LinearMap.range i ↔ ∀ w ∈ L.submodule, w ⬝ᵥ v = 0) ∧
    Isom ((γ n).sum F) (trivial ℝ (RP n) (n + 1)) := by
  let i : Iso (γ n) (proj lineProj lineProj_mul) :=
    { lin := fun L => LinearEquiv.ofEq _ _ (fix_lineProj L)
      cont := proj_continuous_iff.2 (line_continuous_iff.1 continuous_id)
      cont_symm := line_continuous_iff.2 (proj_continuous_iff.1 continuous_id) }
  let F := proj (compl lineProj) (compl_mul (lineProj_mul (n := n)))
  have h : Isom ((γ n).sum F) (trivial ℝ (RP n) (n + 1)) :=
    (Isom.sum ⟨i⟩ (Isom.refl F)).trans (sum_compl lineProj lineProj_mul)
  refine ⟨F, fun L => ?_, fun L => ⟨(fix (compl lineProj L)).subtype, Subtype.val_injective,
    fun v => ?_⟩, h⟩
  · obtain ⟨f⟩ := h
    have hf := (f.lin L).finrank_eq
    have h1 : Module.finrank ℝ (((γ n).sum F).Fib L) =
      Module.finrank ℝ L.submodule + Module.finrank ℝ (F.Fib L) := Module.finrank_prod
    have h2 : Module.finrank ℝ ((trivial ℝ (RP n) (n + 1)).Fib L) = n + 1 :=
      Module.finrank_fin_fun ℝ
    rw [h1, h2, Projectivization.finrank_submodule] at hf
    omega
  · refine (iff_of_eq (congrArg (v ∈ ·) (Submodule.range_subtype
      (fix (compl lineProj L))))).trans ?_
    change (1 - lineProj L) *ᵥ v = v ↔ _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self, lineProj_mulVec, smul_eq_zero,
      or_iff_left L.rep_ne_zero, mul_eq_zero, or_iff_right (inv_ne_zero (rep_dot L))]
    constructor
    · intro h w hw
      rw [Projectivization.submodule_eq] at hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [smul_dotProduct, h, smul_zero]
    · exact fun h => h _ (rep_mem L)

end Arche.Lessons.VectorBundles.StiefelWhitney
