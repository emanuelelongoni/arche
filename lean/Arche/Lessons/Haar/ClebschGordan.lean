import Mathlib
import Arche.Lessons.Haar.SuTwoForms

noncomputable section
namespace Arche.Lessons.Haar.ClebschGordan
open Orthogonality SuTwoModel SuTwoForms Finset Complex
open scoped TensorProduct Real

/-! ### The two representations -/

variable (m n : ℕ)

/-- `SU(2)` on the tensor product. -/
def tensor : G →* Module.End ℂ (V m ⊗[ℂ] V n) where
  toFun g := TensorProduct.map (rho m g) (rho n g)
  map_one' := by rw [map_one, map_one]; exact TensorProduct.map_id
  map_mul' g h := by rw [map_mul, map_mul]; exact TensorProduct.map_mul _ _ _ _

instance : Nontrivial (V m ⊗[ℂ] V n) := Module.nontrivial_of_finrank_pos (R := ℂ) (by
  rw [Module.finrank_tensorProduct, dimension, dimension]; positivity)

lemma tensor_cont (l : V m ⊗[ℂ] V n →ₗ[ℂ] ℂ) (v : V m ⊗[ℂ] V n) :
    Continuous fun g => l (tensor m n g v) := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simpa [Pi.add_def] using hv.add hw
  | tmul p q =>
    have e (g : G) : l (tensor m n g (p ⊗ₜ q)) = ∑ k, (basis m).coord k (rho m g p) *
        (l ∘ₗ TensorProduct.mk ℂ (V m) (V n) (basis m k)) (rho n g q) := by
      change l (rho m g p ⊗ₜ rho n g q) = _
      conv_lhs => rw [← (basis m).sum_repr (rho m g p), TensorProduct.sum_tmul, map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← TensorProduct.smul_tmul', map_smul]; rfl
    simp_rw [e]
    exact continuous_finsetSum _ fun k _ => (rho_cont m _ p).mul (rho_cont n _ q)

/-- `SU(2)` on the direct sum of the spaces `V (m+n-2k)` for `0 ≤ k ≤ n`. -/
def sum : G →* Module.End ℂ (∀ k : Fin (n+1), V (m+n-2*k)) where
  toFun g := LinearMap.piMap fun k => rho (m+n-2*k) g
  map_one' := by
    refine LinearMap.ext fun v => funext fun k => ?_
    change rho _ 1 (v k) = v k
    rw [map_one]; rfl
  map_mul' g h := by
    refine LinearMap.ext fun v => funext fun k => ?_
    change rho _ (g*h) (v k) = _
    rw [map_mul]; rfl

lemma sum_cont (l : (∀ k : Fin (n+1), V (m+n-2*k)) →ₗ[ℂ] ℂ) (v : ∀ k : Fin (n+1), V (m+n-2*k)) :
    Continuous fun g => l (sum m n g v) := by
  have e (g : G) : l (sum m n g v) =
      ∑ k, (l ∘ₗ LinearMap.single ℂ _ k) (rho (m+n-2*k) g (v k)) := by
    conv_lhs => rw [← univ_sum_single (sum m n g v), map_sum]
    rfl
  simp_rw [e]
  exact continuous_finsetSum _ fun k _ => rho_cont _ _ _

/-- The trace of a direct sum of maps. -/
lemma trace_pi {ι : Type} [Fintype ι] [DecidableEq ι] {κ W : ι → Type} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (b : ∀ i, Module.Basis (κ i) ℂ (W i)) (f : ∀ i, Module.End ℂ (W i)) :
    LinearMap.trace ℂ (∀ i, W i) (LinearMap.piMap f) = ∑ i, LinearMap.trace ℂ (W i) (f i) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basis b), Matrix.trace, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_eq_matrix_trace ℂ (b i), Matrix.trace]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Pi.basis_repr, Pi.basis_apply]
  change (b i).repr (f i (Pi.single i (b i j) i)) j = _
  rw [Pi.single_eq_same]

/-! ### Step 1: multiply the characters -/

variable {m n}

/-- For `sin θ ≠ 0` multiply the sum with the quotient; in the part with `e^{-i(m+1)θ}` the
index `k` is replaced by `n-k`. -/
private lemma interior (h : n ≤ m) (t : ℝ) (ht : Real.sin t ≠ 0) :
    χ m t * χ n t = ∑ k ∈ range (n+1), χ (m+n-2*k) t := by
  let a := (m+1 : ℝ)
  let b := fun k : ℕ => (n : ℝ)-2*k
  have reflect : (∑ k ∈ range (n+1), wave t (-a) * wave t (b k)) =
      ∑ k ∈ range (n+1), wave t (-(a+b k)) := by
    rw [← sum_range_reflect (fun k => wave t (-a) * wave t (b k))]
    apply sum_congr rfl
    intro k hk
    have l := mem_range.mp hk
    rw [wave_mul]
    congr 1
    dsimp [b]
    rw [Nat.cast_sub (by omega)]
    ring
  have e : (wave t a - wave t (-a)) * χ n t =
      ∑ k ∈ range (n+1), (wave t (a+b k) - wave t (-(a+b k))) := by
    change _ * (∑ k ∈ range (n+1), wave t (b k)) = _
    rw [sub_mul, mul_sum, mul_sum, reflect, sum_sub_distrib]
    simp_rw [wave_mul]
  have term (j : ℕ) : wave t (j+1) - wave t (-(j+1 : ℝ)) =
      χ j t * (2*I*(Real.sin t : ℂ)) := by
    rw [wave_sub, ← sine]; ring
  apply mul_right_cancel₀ (show 2*I*(Real.sin t : ℂ) ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (ofReal_ne_zero.mpr ht))
  rw [sum_mul, mul_right_comm, ← term, e]
  apply sum_congr rfl
  intro k hk
  have l := mem_range.mp hk
  rw [← term]
  have ix : a+b k = ↑(m+n-2*k : ℕ) + (1 : ℝ) := by
    dsimp [a,b]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [ix]

/-- x.top.haar.clebsch-gordan.solution, step 1, the characters. -/
theorem characters (h : n ≤ m) :
    Set.EqOn (fun t => χ m t * χ n t)
      (fun t => ∑ k ∈ range (n+1), χ (m+n-2*k) t) (Set.Icc 0 π) := by
  rw [← closure_Ioo Real.pi_pos.ne]
  apply Set.EqOn.closure
  · intro t ht
    exact interior h t (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  · exact (χ_cont m).mul (χ_cont n)
  · exact continuous_finsetSum _ fun k _ => χ_cont _

/-- x.top.haar.clebsch-gordan.solution, step 1. Equal characters give an isomorphism. -/
theorem decompose (h : n ≤ m) :
    ∃ e : (V m ⊗[ℂ] V n) ≃ₗ[ℂ] (∀ k : Fin (n+1), V (m+n-2*k)),
      ∀ (g : G) (v : V m ⊗[ℂ] V n) (k : Fin (n+1)),
        e (TensorProduct.map (rho m g) (rho n g) v) k = rho (m+n-2*k) g (e v k) := by
  let A : Obj G := Shared.ofRep (V m ⊗[ℂ] V n) (tensor m n) (tensor_cont m n)
  let B : Obj G := Shared.ofRep (∀ k : Fin (n+1), V (m+n-2*k)) (sum m n) (sum_cont m n)
  have eq : A.char = B.char := by
    apply classes (char_class A) (char_class B)
    intro t ht
    have hA : A.char (diag t) = (form m).char (diag t) * (form n).char (diag t) :=
      (Shared.ofRep_char (cont := tensor_cont m n) (diag t)).trans
        (LinearMap.trace_tensorProduct' _ _)
    have hB : B.char (diag t) = ∑ k : Fin (n+1), (form (m+n-2*k)).char (diag t) :=
      (Shared.ofRep_char (cont := sum_cont m n) (diag t)).trans (trace_pi (fun k : Fin (n+1) => basis (m+n-2*k)) _)
    rw [hA, hB, character, character]
    simp_rw [character]
    have c := characters h ht
    beta_reduce at c
    rw [c]
    exact Finset.sum_range (n := n+1) (fun k : ℕ => χ (m+n-2*k) t)
  let μ : MeasureTheory.Measure G := MeasureTheory.Measure.haarMeasure ⊤
  have : MeasureTheory.IsProbabilityMeasure μ := ⟨MeasureTheory.Measure.haarMeasure_self⟩
  obtain ⟨e, he⟩ := (orthogonality μ).2.2.2.2 A B eq
  exact ⟨e, fun g v k => congrFun (he g v) k⟩

/-! ### Step 2: the quotient group -/

/-- The matrix `-1`. -/
def minus : G := ⟨-1, by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  simp [Matrix.det_neg]⟩

/-- x.top.haar.clebsch-gordan.solution, step 2. The matrix `-1` acts by `(-1)^n`. -/
theorem central (n : ℕ) (p : V n) : rho n minus p = (-1 : ℂ)^n • p := by
  have hd : minus = diag π := by
    apply Subtype.ext
    rw [diag_val, exp_pi_mul_I, neg_mul, exp_neg, exp_pi_mul_I]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [minus]
  have e : rho n minus = (-1 : ℂ)^n • LinearMap.id := by
    apply (basis n).ext
    intro k
    rw [hd, weight, LinearMap.smul_apply, LinearMap.id_apply]
    congr 1
    rw [wave, show ((((n:ℝ)-2*((k:ℕ):ℝ))*π : ℝ) : ℂ)*I = n*(π*I) - (k:ℕ)*(2*π*I) by push_cast; ring,
      exp_sub, exp_natCast_mul, exp_pi_mul_I, exp_natCast_mul, exp_two_pi_mul_I, one_pow, div_one]
  rw [e]; rfl

/-- The subgroup `{±1}`. -/
def N : Subgroup G where
  carrier := {g | g = 1 ∨ g = minus}
  one_mem' := .inl rfl
  mul_mem' := by
    have h : minus * minus = 1 := Subtype.ext (by simp [minus])
    rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp [h]
  inv_mem' := by
    have h : minus⁻¹ = minus := inv_eq_of_mul_eq_one_left (Subtype.ext (by simp [minus]))
    rintro _ (rfl|rfl) <;> simp [h]

instance : N.Normal where
  conj_mem := by
    rintro _ (rfl|rfl) g
    · exact .inl (by simp)
    · refine .inr ?_
      have : g * minus = minus * g := Subtype.ext (by simp [minus])
      rw [this, mul_inv_cancel_right]

/-- x.top.haar.clebsch-gordan.solution, step 2. `V n` is a representation of the quotient by
`{±1}` exactly for even `n`. -/
theorem quotient (n : ℕ) :
    (∃ σ : G ⧸ N →* Module.End ℂ (V n), (∀ (l : V n →ₗ[ℂ] ℂ) (p : V n), Continuous fun x => l (σ x p)) ∧
      ∀ g : G, σ g = rho n g) ↔ Even n := by
  constructor
  · rintro ⟨σ, -, h⟩
    have one : rho n minus = 1 := by
      rw [← h, (QuotientGroup.eq_one_iff minus).mpr (show minus ∈ N from Or.inr rfl), map_one]
    obtain ⟨p, hp⟩ := exists_ne (0 : V n)
    have e := central n p
    rw [one] at e
    have : (-1 : ℂ)^n = 1 := by
      apply smul_left_injective ℂ hp
      change (-1 : ℂ)^n • p = (1:ℂ) • p
      rw [← e, one_smul]; rfl
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp this
  · intro h
    have ker : ∀ g ∈ N, rho n g = 1 := by
      rintro _ (rfl|rfl)
      · exact map_one _
      · ext1 p
        rw [central, h.neg_one_pow, one_smul]; rfl
    refine ⟨QuotientGroup.lift N (rho n) ker, fun l p => ?_, fun g => rfl⟩
    exact QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr (rho_cont n l p)

/-- x.top.haar.clebsch-gordan.solution. The decomposition for `m ≥ n`, and the representations
that come from the quotient group. -/
theorem clebschGordan :
    (∀ m n : ℕ, n ≤ m → ∃ e : (V m ⊗[ℂ] V n) ≃ₗ[ℂ] (∀ k : Fin (n+1), V (m+n-2*k)),
      ∀ (g : G) (v : V m ⊗[ℂ] V n) (k : Fin (n+1)),
        e (TensorProduct.map (rho m g) (rho n g) v) k = rho (m+n-2*k) g (e v k)) ∧
    ∀ n : ℕ, (∃ σ : G ⧸ N →* Module.End ℂ (V n), (∀ (l : V n →ₗ[ℂ] ℂ) (p : V n), Continuous fun x => l (σ x p)) ∧
      ∀ g : G, σ g = rho n g) ↔ Even n :=
  ⟨fun _ _ => decompose, quotient⟩

end Arche.Lessons.Haar.ClebschGordan
