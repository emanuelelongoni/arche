import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

namespace Arche.Lessons.MissingAlgebra.Forms.ThreeFactors
open Module Equiv TensorProduct

noncomputable section

/-! ### Tableaux -/

/-- The boxes of a shape: row `i` has `l i` boxes. Rows and columns are counted from `0`. -/
def boxes (l : List ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range l.length).biUnion fun i => (Finset.range (l.getD i 0)).image fun j => (i, j)

/-- Semistandard tableaux with entries in a set of `m` numbers: weakly increasing rows, strictly
increasing columns. -/
abbrev Semistandard (l : List ℕ) (m : ℕ) := {T : boxes l → Fin m //
  (∀ p q : boxes l, p.1.1 = q.1.1 → p.1.2 < q.1.2 → T p ≤ T q) ∧
  ∀ p q : boxes l, p.1.2 = q.1.2 → p.1.1 < q.1.1 → T p < T q}

/-- Standard tableaux with `n` boxes: each number occurs once, rows and columns increase. -/
abbrev Standard (l : List ℕ) (n : ℕ) := {T : boxes l → Fin n // Function.Bijective T ∧
  (∀ p q : boxes l, p.1.1 = q.1.1 → p.1.2 < q.1.2 → T p < T q) ∧
  ∀ p q : boxes l, p.1.2 = q.1.2 → p.1.1 < q.1.1 → T p < T q}

set_option maxRecDepth 100000 in
/-- `f^λ = 1, 2, 1`. -/
theorem standard_counts : Fintype.card (Standard [3] 3) = 1 ∧ Fintype.card (Standard [2, 1] 3) = 2 ∧
    Fintype.card (Standard [1, 1, 1] 3) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The numbers of tableaux with three entries. -/
theorem three_entries : Fintype.card (Semistandard [3] 3) = 10 ∧
    Fintype.card (Semistandard [2, 1] 3) = 8 ∧ Fintype.card (Semistandard [1, 1, 1] 3) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The numbers of tableaux with two entries. -/
theorem two_entries : Fintype.card (Semistandard [3] 2) = 4 ∧
    Fintype.card (Semistandard [2, 1] 2) = 2 ∧ Fintype.card (Semistandard [1, 1, 1] 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The count of the prose for the shape `(2,1)`, with `a ≤ b` and `a < c`: six for the least `a`,
two for the next one and none for the last. For one row it is a choice with repetitions. -/
theorem by_corner : (∀ a : Fin 3, (Finset.univ.filter fun x : Fin 3 × Fin 3 => a ≤ x.1 ∧ a < x.2).card =
    (Finset.univ.filter fun b => a ≤ b).card * (Finset.univ.filter fun c => a < c).card) ∧
    (∑ a : Fin 3, (Finset.univ.filter fun x : Fin 3 × Fin 3 => a ≤ x.1 ∧ a < x.2).card) =
      3 * 2 + 2 * 1 ∧ Nat.multichoose 3 3 = 10 ∧ Nat.choose 5 3 = 10 :=
  ⟨by decide +kernel, by decide +kernel, by norm_num [Nat.multichoose_eq, Nat.choose], rfl⟩

/-! ### The three parts of the third tensor power -/
section Parts
variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

/-- The third tensor power. -/
abbrev T := ⨂[K] _ : Fin 3, V

/-- `π` moves the factor at the place `i` to the place `π i`. -/
def act : Perm (Fin 3) →* End K (T K V) where
  toFun π := (PiTensorProduct.reindex K (fun _ => V) π).toLinearMap
  map_one' := by
    apply PiTensorProduct.ext
    ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap,
      PiTensorProduct.reindex_tprod]
    rfl
  map_mul' π ρ := by
    apply PiTensorProduct.ext
    ext f
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap, mul_apply_eq_comp,
      PiTensorProduct.reindex_tprod]
    rfl

lemma act_tprod (π : Perm (Fin 3)) (f : Fin 3 → V) :
    act K V π (PiTensorProduct.tprod K f) = PiTensorProduct.tprod K fun i => f (π.symm i) :=
  PiTensorProduct.reindex_tprod _ _

/-- The symmetric tensors, the part of `(3)`. -/
def Sym : Submodule K (T K V) where
  carrier := {t | ∀ π, act K V π t = t}
  zero_mem' := by simp
  add_mem' hx hy π := by rw [map_add, hx, hy]
  smul_mem' c x hx π := by rw [map_smul, hx]

/-- The sign as an element of the field. -/
def sg (π : Perm (Fin 3)) : K := ((Perm.sign π : ℤ) : K)

/-- The alternating tensors, the part of `(1,1,1)`. -/
def Alt : Submodule K (T K V) where
  carrier := {t | ∀ π, act K V π t = sg K π • t}
  zero_mem' := by simp
  add_mem' hx hy π := by rw [map_add, hx, hy, smul_add]
  smul_mem' c x hx π := by rw [map_smul, hx, smul_comm]

/-- The Specht module of `(2,1)`: the vectors of `K³` with the sum `0`, with permuted places. -/
def Std : Submodule K (Fin 3 → K) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ i, (x i + y i) = 0
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  smul_mem' c x hx := by
    change ∑ i, c * x i = 0
    rw [← Finset.mul_sum, hx, mul_zero]

variable {K} in
/-- The action on the Specht module. -/
def move (π : Perm (Fin 3)) (x : Std K) : Std K :=
  ⟨fun i => x.1 (π.symm i), (Equiv.sum_comp π.symm x.1).trans x.2⟩

/-- The part that belongs to `(2,1)`: the span of the images of all homomorphisms from the Specht
module. -/
def Mixed : Submodule K (T K V) :=
  Submodule.span K {t | ∃ α : Std K →ₗ[K] T K V, (∀ π x, α (move π x) = act K V π (α x)) ∧
    ∃ x, α x = t}

variable [CharZero K]

/-- The two mean values. -/
def s : End K (T K V) := (6 : K)⁻¹ • ∑ π, act K V π
def a : End K (T K V) := (6 : K)⁻¹ • ∑ π, sg K π • act K V π

variable {K} in
omit [CharZero K] in
lemma sg_mul (π ρ : Perm (Fin 3)) : sg K (π * ρ) = sg K π * sg K ρ := by simp [sg]

variable {K} in
omit [CharZero K] in
lemma sg_sq (π : Perm (Fin 3)) : sg K π * sg K π = 1 := by
  rw [← sg_mul]
  have : ∀ π : Perm (Fin 3), Perm.sign (π * π) = 1 := by decide
  simp [sg, this π]

omit [CharZero K] in
lemma sg_sum : ∑ π, sg K π = 0 := by
  have : ∑ π : Perm (Fin 3), (Perm.sign π : ℤ) = 0 := by decide
  simp only [sg]
  exact_mod_cast congrArg (Int.cast : ℤ → K) this

omit [CharZero K] in
lemma act_s (π : Perm (Fin 3)) : act K V π * s K V = s K V := by
  rw [s, mul_smul_comm, Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun ρ => (map_mul _ _ _).symm

omit [CharZero K] in
lemma act_a (π : Perm (Fin 3)) : act K V π * a K V = sg K π • a K V := by
  have e : act K V π * ∑ ρ, sg K ρ • act K V ρ = sg K π • ∑ ρ, sg K ρ • act K V ρ := by
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun ρ => ?_
    change act K V π * (sg K ρ • act K V ρ) = sg K π • (sg K (π * ρ) • act K V (π * ρ))
    rw [mul_smul_comm, map_mul, sg_mul, smul_smul, ← mul_assoc, sg_sq, one_mul]
  rw [a, mul_smul_comm, e, smul_comm]

lemma ss : s K V * s K V = s K V := by
  nth_rw 1 [s]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp only [act_s, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul]
  norm_num [Nat.factorial]

lemma aa : a K V * a K V = a K V := by
  nth_rw 1 [a]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp only [smul_mul_assoc, act_a, smul_smul, sg_sq, one_smul, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul]
  norm_num [Nat.factorial]

omit [CharZero K] in
lemma sa : s K V * a K V = 0 := by
  nth_rw 1 [s]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp only [act_a, ← Finset.sum_smul, sg_sum, zero_smul, smul_zero]

omit [CharZero K] in
lemma as : a K V * s K V = 0 := by
  nth_rw 1 [a]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp only [smul_mul_assoc, act_s, ← Finset.sum_smul, sg_sum, zero_smul, smul_zero]

/-- What is left. -/
def p : End K (T K V) := 1 - s K V - a K V

lemma pp : p K V * p K V = p K V := by
  have e : p K V * p K V = 1 - s K V - s K V - a K V - a K V + s K V * s K V + a K V * a K V +
      s K V * a K V + a K V * s K V := by 
    simp only [p, sub_mul, mul_sub, one_mul, mul_one]; abel
  rw [e, ss, aa, sa, as, p]
  abel

lemma sym_eq : Sym K V = LinearMap.range (s K V) := by
  apply le_antisymm
  · intro t ht
    refine ⟨t, ?_⟩
    rw [s, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun π _ => ht π]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul]
    norm_num [Nat.factorial]
  · rintro _ ⟨t, rfl⟩ π
    exact LinearMap.congr_fun (act_s K V π) t

lemma alt_eq : Alt K V = LinearMap.range (a K V) := by
  apply le_antisymm
  · intro t ht
    refine ⟨t, ?_⟩
    rw [a, LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.sum_congr rfl fun π _ => show (sg K π • act K V π) t = t by
        rw [LinearMap.smul_apply, ht π, smul_smul, sg_sq, one_smul]]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul]
    norm_num [Nat.factorial]
  · rintro _ ⟨t, rfl⟩ π
    exact LinearMap.congr_fun (act_a K V π) t

omit [CharZero K] in
/-- On the Specht module of `(2,1)` both sums over all exchanges are `0`. -/
lemma std_sums (x : Std K) : ∑ π, move π x = 0 ∧ ∑ π, sg K π • move π x = 0 := by
  have h := x.2
  change ∑ i, x.1 i = 0 at h
  have count (f : Perm (Fin 3) → K) (i : Fin 3) : ∑ π, f π * x.1 (π.symm i) =
      ∑ j, (∑ π : Perm (Fin 3), if π.symm i = j then f π else 0) * x.1 j := by
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun π _ => by simp
  constructor
  · ext i
    have c : ∀ i j : Fin 3, (∑ π : Perm (Fin 3), if π.symm i = j then (1 : ℕ) else 0) = 2 := by decide
    have := count (fun _ => 1) i
    simp only [one_mul] at this
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine this.trans ?_
    have c' (j) : (∑ π : Perm (Fin 3), if π.symm i = j then (1 : K) else 0) = 2 := by
      exact_mod_cast congrArg (Nat.cast : ℕ → K) (c i j)
    simp only [c', ← Finset.mul_sum, h, mul_zero]
    rfl
  · ext i
    have c : ∀ i j : Fin 3, (∑ π : Perm (Fin 3), if π.symm i = j then (Perm.sign π : ℤ) else 0) = 0 := by
      decide
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine (count (sg K) i).trans ?_
    have c' (j) : (∑ π : Perm (Fin 3), if π.symm i = j then sg K π else 0) = 0 := by
      have := congrArg (Int.cast : ℤ → K) (c i j)
      simp only [sg]
      push_cast at this ⊢
      exact this
    simp only [c', zero_mul, Finset.sum_const_zero]
    rfl

/-- The part of `(2,1)` is the image of `p`. -/
lemma mixed_eq : Mixed K V = LinearMap.range (p K V) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, x, rfl⟩
    refine ⟨α x, ?_⟩
    have hs : s K V (α x) = 0 := by
      rw [s, LinearMap.smul_apply, LinearMap.sum_apply]
      simp only [← hα, ← map_sum, (std_sums K x).1, map_zero, smul_zero]
    have ha : a K V (α x) = 0 := by
      rw [a, LinearMap.smul_apply, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, ← hα, ← map_smul, ← map_sum, (std_sums K x).2, map_zero,
        smul_zero]
    simp [p, hs, ha]
  · rintro _ ⟨w, rfl⟩
    -- For each place `i` the map `x ↦ ∑ (π⁻¹ x)_i π w` is a homomorphism.
    let α (i : Fin 3) : Std K →ₗ[K] T K V :=
      { toFun := fun x => ∑ π, x.1 (π i) • act K V π w
        map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [mul_smul, Finset.smul_sum] }
    have equi (i π x) : α i (move π x) = act K V π (α i x) := by
      change ∑ ρ, x.1 (π.symm (ρ i)) • act K V ρ w = act K V π (∑ ρ, x.1 (ρ i) • act K V ρ w)
      rw [map_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun ρ => ?_).symm
      rw [map_smul, Equiv.coe_mulLeft, map_mul]
      simp
    -- The vector `e_i - (1/3)(1,1,1)`.
    let x (i : Fin 3) : Std K := ⟨fun j => (if j = i then 1 else 0) - 3⁻¹, by
      change ∑ j, _ = _
      simp [Finset.sum_sub_distrib]⟩
    have key : p K V w = (3 : K)⁻¹ • ∑ i, α i (x i) := by
      have c : ∀ π : Perm (Fin 3), (if π = 1 then (6 : ℤ) else 0) - 1 - Perm.sign π =
          2 * ((∑ i, if π i = i then (1 : ℤ) else 0) - 1) := by decide
      have one : w = ∑ π, (if π = 1 then (1 : K) else 0) • act K V π w := by simp
      have r : ∑ i, α i (x i) = ∑ π, ((∑ i, if π i = i then (1 : K) else 0) - 1) • act K V π w := by
        change ∑ i, ∑ π : Perm (Fin 3), ((if π i = i then (1 : K) else 0) - 3⁻¹) • act K V π w = _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [← Finset.sum_smul, Finset.sum_sub_distrib]
        simp
      rw [r, p, LinearMap.sub_apply, LinearMap.sub_apply, s, a]
      conv_lhs => rw [one_apply_eq_self]; enter [1, 1]; rw [one]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum, smul_smul,
        ← Finset.sum_sub_distrib, ← sub_smul]
      refine Finset.sum_congr rfl fun π _ => ?_
      congr 1
      have := congrArg (Int.cast : ℤ → K) (c π)
      push_cast at this
      simp only [sg]
      split_ifs at this ⊢ with h
      · linear_combination (6 : K)⁻¹ * this
      · linear_combination (6 : K)⁻¹ * this
    rw [key]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.subset_span ⟨α i, equi i, x i, rfl⟩)

/-- Every tensor is the sum of its three parts. -/
lemma all_parts : Sym K V ⊔ Alt K V ⊔ Mixed K V = ⊤ := by
  refine eq_top_iff.mpr fun t _ => ?_
  have e : t = s K V t + a K V t + p K V t := by simp [p]
  rw [e, sym_eq, alt_eq, mixed_eq]
  exact add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨t, rfl⟩))
    (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨t, rfl⟩))) (Submodule.mem_sup_right ⟨t, rfl⟩)

/-! ### Dimensions -/
variable [FiniteDimensional K V]

omit [CharZero K] in
lemma finiteT : FiniteDimensional K (T K V) :=
  Module.Finite.of_basis (Basis.piTensorProduct fun _ : Fin 3 => Module.finBasis K V)

omit [CharZero K] in
/-- The trace of an exchange: the number of the words that it does not change. -/
lemma trace_act (π : Perm (Fin 3)) : LinearMap.trace K _ (act K V π) =
    ((Finset.univ.filter fun f : Fin 3 → Fin (finrank K V) => (fun i => f (π.symm i)) = f).card : K) := by
  classical
  let e := Module.finBasis K V
  let B := Basis.piTensorProduct fun _ : Fin 3 => e
  have hB (f : Fin 3 → Fin (finrank K V)) : act K V π (B f) = B fun i => f (π.symm i) := by
    simp only [B, Basis.piTensorProduct_apply, act_tprod]
  rw [LinearMap.trace_eq_matrix_trace K B, Matrix.trace, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hB, Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

omit [CharZero K] in
/-- The dimension of the image of an idempotent is its trace. -/
lemma idem_trace {e : End K (T K V)} (h : e * e = e) :
    LinearMap.trace K _ e = (finrank K (LinearMap.range e) : K) := by
  have := finiteT K V
  refine LinearMap.IsProj.trace ⟨fun x => ⟨x, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact LinearMap.congr_fun h x

/-- The dimensions of the three parts, from the numbers of unchanged words. -/
lemma dims {m x y : ℕ} {z : ℤ} (hm : finrank K V = m)
    (h1 : ∑ π : Perm (Fin 3), (Finset.univ.filter fun f : Fin 3 → Fin m =>
      (fun i => f (π.symm i)) = f).card = 6 * x)
    (h2 : ∑ π : Perm (Fin 3), (Perm.sign π : ℤ) * (Finset.univ.filter fun f : Fin 3 → Fin m =>
      (fun i => f (π.symm i)) = f).card = 6 * y) (h3 : (m : ℤ) ^ 3 - x - y = z) :
    finrank K (Sym K V) = x ∧ finrank K (Alt K V) = y ∧ (finrank K (Mixed K V) : ℤ) = z := by
  subst hm
  have := finiteT K V
  have ts : LinearMap.trace K _ (s K V) = x := by
    rw [s, map_smul, map_sum]
    simp only [trace_act]
    rw [← Nat.cast_sum, h1]
    push_cast
    rw [smul_eq_mul]
    field_simp
  have ta : LinearMap.trace K _ (a K V) = y := by
    rw [a, map_smul, map_sum]
    simp only [map_smul, trace_act, smul_eq_mul, sg]
    have := congrArg (Int.cast : ℤ → K) h2
    push_cast at this
    rw [this]
    field_simp
  have tp : LinearMap.trace K _ (p K V) = (z : K) := by
    rw [p, map_sub, map_sub, ts, ta, LinearMap.trace_one, ← h3]
    have : finrank K (T K V) = finrank K V ^ 3 := by
      rw [finrank_eq_card_basis (Basis.piTensorProduct fun _ : Fin 3 => Module.finBasis K V)]
      simp
    rw [this]
    push_cast
    ring
  rw [idem_trace K V (ss K V), ← sym_eq] at ts
  rw [idem_trace K V (aa K V), ← alt_eq] at ta
  rw [idem_trace K V (pp K V), ← mixed_eq] at tp
  exact ⟨by exact_mod_cast ts, by exact_mod_cast ta, by exact_mod_cast tp⟩

/-- A space of dimension 3: the parts have the dimensions `1·10`, `2·8` and `1·1`. -/
theorem space (h : finrank K V = 3) : finrank K (Sym K V) = 10 ∧ finrank K (Mixed K V) = 2 * 8 ∧
    finrank K (Alt K V) = 1 := by
  obtain ⟨x, y, z⟩ := dims K V (x := 10) (y := 1) (z := 16) h (by decide +kernel) (by decide +kernel)
    (by norm_num)
  exact ⟨x, by omega, y⟩

/-- A space of dimension 2: the parts have the dimensions `1·4`, `2·2` and `0`. -/
theorem plane (h : finrank K V = 2) : finrank K (Sym K V) = 4 ∧ finrank K (Mixed K V) = 2 * 2 ∧
    finrank K (Alt K V) = 0 := by
  obtain ⟨x, y, z⟩ := dims K V (x := 4) (y := 0) (z := 4) h (by decide +kernel) (by decide +kernel)
    (by norm_num)
  exact ⟨x, by omega, y⟩

omit [CharZero K] in
/-- The exterior power `Λ³V` of a space of dimension 2 is `0`. -/
theorem exterior (h : finrank K V = 2) : finrank K (⋀[K]^3 V) = 0 := by
  rw [exteriorPower.finrank_eq, h]
  rfl

/-- For three factors not every tensor is a sum of a symmetric and an alternating one. -/
theorem not_all (h : finrank K V = 3) : Sym K V ⊔ Alt K V ≠ ⊤ := by
  intro top
  have := finiteT K V
  obtain ⟨x, _, y⟩ := space K V h
  have le := Submodule.finrank_add_le_finrank_add_finrank (Sym K V) (Alt K V)
  rw [top, finrank_top, x, y,
    finrank_eq_card_basis (Basis.piTensorProduct fun _ : Fin 3 => Module.finBasis K V)] at le
  simp [h] at le

omit [FiniteDimensional K V] in
/-- For two factors every tensor is a sum of a symmetric and an alternating one. -/
theorem two_factors (t : V ⊗[K] V) : ∃ x y : V ⊗[K] V, t = x + y ∧
    TensorProduct.comm K V V x = x ∧ TensorProduct.comm K V V y = -y := by
  let c := TensorProduct.comm K V V
  have cc : c (c t) = t := by
    induction t with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul v w => rfl
  refine ⟨(2 : K)⁻¹ • (t + c t), (2 : K)⁻¹ • (t - c t), ?_, ?_, ?_⟩
  · module
  · change c _ = _
    rw [map_smul, map_add, cc, add_comm]
  · change c _ = _
    rw [map_smul, map_sub, cc, ← smul_neg, neg_sub]

end Parts

/-- lin.multilinear.eg-three-factors. The numbers of tableaux, and for every field of characteristic
`0` the dimensions `f^λ · #tableaux` of the three parts of the third tensor power. -/
theorem egThreeFactors (K : Type*) [Field K] [CharZero K] :
    (Fintype.card (Standard [3] 3) = 1 ∧ Fintype.card (Standard [2, 1] 3) = 2 ∧
      Fintype.card (Standard [1, 1, 1] 3) = 1) ∧
    (Fintype.card (Semistandard [3] 3) = 10 ∧ Fintype.card (Semistandard [2, 1] 3) = 8 ∧
      Fintype.card (Semistandard [1, 1, 1] 3) = 1) ∧
    (Fintype.card (Semistandard [3] 2) = 4 ∧ Fintype.card (Semistandard [2, 1] 2) = 2 ∧
      Fintype.card (Semistandard [1, 1, 1] 2) = 0) ∧
    (3 ^ 3 = 1 * 10 + 2 * 8 + 1 * 1 ∧ 3 ^ 3 = 27 ∧ 2 ^ 3 = 1 * 4 + 2 * 2 + 1 * 0 ∧ 2 ^ 3 = 8) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Sym K V ⊔ Alt K V ⊔ Mixed K V = ⊤ ∧
      (finrank K V = 3 → finrank K (Sym K V) = 10 ∧ finrank K (Mixed K V) = 2 * 8 ∧
        finrank K (Alt K V) = 1 ∧ Sym K V ⊔ Alt K V ≠ ⊤) ∧
      (finrank K V = 2 → finrank K (Sym K V) = 4 ∧ finrank K (Mixed K V) = 2 * 2 ∧
        finrank K (Alt K V) = 0 ∧ finrank K (⋀[K]^3 V) = 0) ∧
      ∀ t : V ⊗[K] V, ∃ x y : V ⊗[K] V, t = x + y ∧
        TensorProduct.comm K V V x = x ∧ TensorProduct.comm K V V y = -y) := by
  refine ⟨standard_counts, three_entries, two_entries, by norm_num, fun V _ _ _ =>
    ⟨all_parts K V, fun h => ?_, fun h => ?_, two_factors K V⟩⟩
  · obtain ⟨x, y, z⟩ := space K V h
    exact ⟨x, y, z, not_all K V h⟩
  · obtain ⟨x, y, z⟩ := plane K V h
    exact ⟨x, y, z, exterior K V h⟩

end
end Arche.Lessons.MissingAlgebra.Forms.ThreeFactors
