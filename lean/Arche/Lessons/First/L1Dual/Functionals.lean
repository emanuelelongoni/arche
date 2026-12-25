import Arche.Lessons.First.L1Spaces.Quotients
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Functionals on a vector space of any dimension

Functionals separate a vector from a subspace, hyperplanes are the kernels of nonzero functionals,
and a functional that is zero at the common zeros of finitely many others is a combination of them.
-/

namespace Arche.Lessons.First.L1Dual.Functionals

open Module Submodule

universe u v w

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- Step 1. A functional that is zero on `W` and has the value `1` at a vector outside `W`. -/
theorem separate_one (W : Submodule K V) (v : V) (hv : v ∉ W) :
    ∃ f : Dual K V, (∀ w ∈ W, f w = 0) ∧ f v = 1 := by
  classical
  -- A basis `B` of `W`.
  obtain ⟨B, hBW, hspan, hli⟩ := exists_linearIndependent K (W : Set V)
  rw [span_eq] at hspan
  -- With `v` it is still independent, because `v` is not in its span.
  have hins : LinearIndepOn K id (insert v B) :=
    LinearIndepOn.id_insert hli (by rw [hspan]; exact hv)
  -- So it is contained in a basis of `V`.
  let C := Basis.extend hins
  have hsub := hins.subset_extend (Set.subset_univ _)
  -- The value is `1` at `v` and `0` at the other members.
  let f : Dual K V := C.constr K fun i => if (i : V) = v then (1 : K) else 0
  have hf : ∀ x (hx : x ∈ insert v B), f x = if x = v then 1 else 0 := by
    intro x hx
    have h := C.constr_basis K (fun i => if (i : V) = v then (1 : K) else 0) ⟨x, hsub hx⟩
    rwa [Basis.extend_apply_self] at h
  refine ⟨f, ?_, by rw [hf v (Set.mem_insert v B), ite_eq_left rfl]⟩
  have hzero : B ⊆ LinearMap.ker f := by
    intro b hb
    have hne : b ≠ v := fun e => hv (e ▸ hBW hb)
    exact (hf b (Set.mem_insert_of_mem v hb)).trans (ite_eq_right hne)
  intro w hw
  rw [← hspan] at hw
  exact span_le.2 hzero hw

/-- `lin.dual.separate.proof`. (a) A vector outside `W` is separated from `W` by a functional.
(b) `W` is the set of the common zeros of the functionals that are zero on `W`. (c) Different
vectors are told apart by a functional. -/
theorem separate :
    (∀ (W : Submodule K V) (v : V), v ∉ W →
      ∃ f : Dual K V, (∀ w ∈ W, f w = 0) ∧ f v = 1) ∧
    (∀ W : Submodule K V,
      (W : Set V) = {v | ∀ f ∈ {f : Dual K V | ∀ w ∈ W, f w = 0}, f v = 0}) ∧
    (∀ v v' : V, v ≠ v' → ∃ f : Dual K V, f v ≠ f v') := by
  refine ⟨separate_one, ?_, ?_⟩
  · intro W
    ext v
    constructor
    · intro hv f hf
      exact hf v hv
    · intro h
      by_contra hv
      obtain ⟨f, hf, h1⟩ := separate_one W v hv
      exact one_ne_zero (h1.symm.trans (h f hf))
  · intro v v' hne
    have hv : v - v' ∉ (⊥ : Submodule K V) := fun h => hne (sub_eq_zero.1 ((mem_bot K).1 h))
    obtain ⟨f, -, h1⟩ := separate_one ⊥ (v - v') hv
    refine ⟨f, fun h => one_ne_zero (α := K) ?_⟩
    rw [← h1, map_sub, h, sub_self]

/-- A nonzero functional has every scalar as a value. -/
theorem range_eq_top {f : Dual K V} (hf : f ≠ 0) : LinearMap.range f = ⊤ := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  rw [eq_top_iff]
  intro s _
  exact ⟨(s * (f v)⁻¹) • v, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]⟩

/-- Step 1 for hyperplanes. -/
theorem kernel_codim {f : Dual K V} (hf : f ≠ 0) : finrank K (V ⧸ LinearMap.ker f) = 1 := by
  obtain ⟨e, -⟩ := L1Spaces.Quotients.quotient_by_kernel f
  rw [e.finrank_eq, range_eq_top hf, finrank_top, finrank_self]

/-- Step 2 for hyperplanes. -/
theorem no_room {H : Submodule K V} (h : finrank K (V ⧸ H) = 1) :
    H ≠ ⊤ ∧ ¬ ∃ U : Submodule K V, H < U ∧ U < ⊤ := by
  constructor
  · rintro rfl
    rw [finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  · rintro ⟨U, hHU, hU⟩
    obtain ⟨u, hu, huH⟩ := exists_mem_notMem_of_lt hHU
    have hne : (Submodule.Quotient.mk u : V ⧸ H) ≠ 0 :=
      fun h0 => huH ((Submodule.Quotient.mk_eq_zero H).1 h0)
    refine hU.ne (eq_top_iff.2 fun v _ => ?_)
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 h (Submodule.Quotient.mk v)
    have hmem : v - r • u ∈ H := (Submodule.Quotient.eq H).1 hr.symm
    have e : v = (v - r • u) + r • u := by abel
    rw [e]
    exact U.add_mem (hHU.le hmem) (U.smul_mem r hu)

/-- Step 3 for hyperplanes. -/
theorem kernel_of_no_room {H : Submodule K V} (hH : H ≠ ⊤)
    (h : ¬ ∃ U : Submodule K V, H < U ∧ U < ⊤) :
    ∃ f : Dual K V, f ≠ 0 ∧ H = LinearMap.ker f := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ H := by
    by_contra hall
    push Not at hall
    exact hH (eq_top_iff.2 fun v _ => hall v)
  obtain ⟨f, hf, h1⟩ := separate_one H v hv
  have hvk : v ∉ LinearMap.ker f := fun h0 =>
    one_ne_zero (h1.symm.trans (LinearMap.mem_ker.1 h0))
  have hlt : LinearMap.ker f < ⊤ := lt_top_iff_ne_top.2 fun e => hvk (e ▸ mem_top)
  refine ⟨f, ?_, ?_⟩
  · rintro rfl
    exact one_ne_zero h1.symm
  · by_contra hne
    exact h ⟨LinearMap.ker f, lt_of_le_of_ne hf hne, hlt⟩

/-- `lin.dual.hyperplane.proof`. (a) `H` is the kernel of a nonzero functional, exactly if `V / H`
has dimension `1`, exactly if `H ≠ V` and no subspace is strictly between `H` and `V`. (b) Two
nonzero functionals have the same kernel exactly if one is a nonzero multiple of the other. -/
theorem hyperplane :
    (∀ H : Submodule K V, List.TFAE [
      ∃ f : Dual K V, f ≠ 0 ∧ H = LinearMap.ker f,
      finrank K (V ⧸ H) = 1,
      H ≠ ⊤ ∧ ¬ ∃ U : Submodule K V, H < U ∧ U < ⊤]) ∧
    (∀ f g : Dual K V, f ≠ 0 → g ≠ 0 →
      (LinearMap.ker f = LinearMap.ker g ↔ ∃ c : K, c ≠ 0 ∧ g = c • f)) := by
  constructor
  · intro H
    tfae_have 1 → 2 := by
      rintro ⟨f, hf, rfl⟩
      exact kernel_codim hf
    tfae_have 2 → 3 := no_room
    tfae_have 3 → 1 := fun h => kernel_of_no_room h.1 h.2
    tfae_finish
  · intro f g hf _
    constructor
    · intro hker
      obtain ⟨v₀, h₀⟩ : (1 : K) ∈ LinearMap.range f := by rw [range_eq_top hf]; exact mem_top
      refine ⟨g v₀, ?_, ?_⟩
      · intro h
        have : v₀ ∈ LinearMap.ker f := by rw [hker]; exact h
        exact one_ne_zero (h₀.symm.trans (LinearMap.mem_ker.1 this))
      · ext v
        have hv : v - f v • v₀ ∈ LinearMap.ker f := by
          rw [LinearMap.mem_ker, map_sub, map_smul, h₀, smul_eq_mul, mul_one, sub_self]
        rw [hker, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at hv
        rw [hv, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    · rintro ⟨c, hc, rfl⟩
      ext v
      rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_mul,
        mul_eq_zero, or_iff_right hc]

/-- The cited fact `lin.factor.same-loss`, in the direction that is used: a map that is zero on
the kernel of `T` can be computed from `T`. -/
theorem factor {Y : Type w} [AddCommGroup Y] [Module K Y] {Z : Type*} [AddCommGroup Z] [Module K Z]
    (T : V →ₗ[K] Y) (S : V →ₗ[K] Z) (h : LinearMap.ker T ≤ LinearMap.ker S) :
    ∃ R : Y →ₗ[K] Z, S = R ∘ₗ T := by
  obtain ⟨R, hR⟩ := LinearMap.exists_extend
    ((LinearMap.ker T).liftQ S h ∘ₗ T.quotKerEquivRange.symm.toLinearMap)
  refine ⟨R, LinearMap.ext fun v => ?_⟩
  have h1 := LinearMap.congr_fun hR (T.quotKerEquivRange (Submodule.Quotient.mk v))
  simpa using h1.symm

/-- `lin.dual.combination.proof`. A functional is zero at all common zeros of `f₁, …, f_k` exactly
if it is a combination of them. The case `k = 0` is included. -/
theorem combination {k : ℕ} (φ : Fin k → Dual K V) (f : Dual K V) :
    (∀ v : V, (∀ i, φ i v = 0) → f v = 0) ↔ ∃ c : Fin k → K, f = ∑ i, c i • φ i := by
  constructor
  · intro ha
    -- Step 1. All readings together, and a functional on the readings.
    let F : V →ₗ[K] (Fin k → K) := LinearMap.pi φ
    have hker : LinearMap.ker F ≤ LinearMap.ker f := fun v hv =>
      ha v fun i => congrFun (LinearMap.mem_ker.1 hv) i
    obtain ⟨g, hg⟩ := factor F f hker
    -- Step 2. Its values on the standard basis are the coefficients.
    refine ⟨fun i => g (Pi.single i 1), LinearMap.ext fun v => ?_⟩
    have hF : F v = ∑ i, φ i v • (Pi.single i (1 : K) : Fin k → K) :=
      pi_eq_sum_univ' (F v)
    calc f v = g (F v) := LinearMap.congr_fun hg v
      _ = g (∑ i, φ i v • (Pi.single i (1 : K) : Fin k → K)) := by rw [hF]
      _ = ∑ i, φ i v * g (Pi.single i 1) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = (∑ i, g (Pi.single i 1) • φ i) v := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  · -- Step 3. Insert `v`.
    rintro ⟨c, rfl⟩ v hv
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hv, smul_zero, Finset.sum_const_zero]

end Arche.Lessons.First.L1Dual.Functionals
