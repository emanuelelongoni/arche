import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterValues
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared

/-!
The smallest dimension of a representation of `SL₂(𝔽_p)` that is not trivial: one eigenvalue `ζ ≠ 1` of
the matrix `u` brings all the eigenvalues `ζ^(a²)`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.SmallestDegree
open Module Representation Finset
open Arche.Lessons.GroupProofs

/-- The representation is (isomorphic to) the trivial representation on `ℂ`. -/
def IsTrivialRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  Nonempty (ρ.Equiv (Representation.trivial ℂ G ℂ))

/-- An irreducible representation in which every group element acts as the identity is the trivial
representation: every vector spans an invariant line. -/
lemma trivial_of_all_one {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (h : IsIrreducible ρ) (one : ∀ g, ρ g = 1) : IsTrivialRep ρ := by
  have := ExtensionsCharacters2.Shared.nontrivial h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have dim : finrank ℂ V = 1 :=
    (ExtensionsCharacters2.Shared.line h v hv fun g => ⟨1, by rw [one]; simp⟩).2
  have : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (by omega)
  let e : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [dim, finrank_self])
  exact ⟨Representation.Equiv.mk e fun g => by ext v; rw [one]; rfl⟩

section
variable {p : ℕ} [Fact p.Prime]

/-- The group `SL₂(𝔽_p)`. -/
abbrev SL (p : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)

/-- The matrix with the rows `(1, x)` and `(0, 1)`. The matrix `u` of the prose is `up 1`. -/
def up (x : ZMod p) : SL p := ⟨!![1, x; 0, 1], by simp⟩

/-- The matrix with the rows `(1, 0)` and `(x, 1)`. -/
def low (x : ZMod p) : SL p := ⟨!![1, 0; x, 1], by simp⟩

/-- The matrix `w` with the rows `(0, 1)` and `(-1, 0)`. -/
def w : SL p := ⟨!![0, 1; -1, 0], by simp⟩

/-- The diagonal matrix `t` with the entries `a` and `a⁻¹`. -/
def t (a : ZMod p) (ha : a ≠ 0) : SL p := ⟨!![a, 0; 0, a⁻¹], by simp [ha]⟩

lemma up_val (x : ZMod p) : (up x : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, x; 0, 1] := rfl

lemma low_val (x : ZMod p) : (low x : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, 0; x, 1] := rfl

lemma w_val : ((w : SL p) : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![0, 1; -1, 0] := rfl

lemma t_val (a : ZMod p) (ha : a ≠ 0) :
    (t a ha : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![a, 0; 0, a⁻¹] := rfl

/-- `u^n` has the upper right entry `n`. -/
lemma up_pow (n : ℕ) : (up 1 : SL p) ^ n = up (n : ZMod p) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up_val]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up_val, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma up_eq_pow (x : ZMod p) : up x = (up 1 : SL p) ^ x.val := by
  rw [up_pow, ZMod.natCast_zmod_val]

/-- `w u^(-x) w⁻¹`, written without the inverse. -/
lemma low_mul_w (x : ZMod p) : low x * w = w * up (-x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up_val, low_val, w_val, Matrix.mul_apply, Fin.sum_univ_two]

/-- Step 1: the product of three matrices, for a lower left entry `c ≠ 0`. -/
lemma factor (g : SL p) (hc : g 1 0 ≠ 0) :
    g = up ((g 0 0 - 1) / g 1 0) * low (g 1 0) * up ((g 1 1 - 1) / g 1 0) := by
  have det : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [up_val, low_val, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  · ring
  · linear_combination -det
  · ring

/-- Step 1: the matrices `up x` and `low x` generate `SL₂(𝔽_p)`. -/
lemma generate (K : Subgroup (SL p)) (hu : ∀ x, up x ∈ K) (hl : ∀ x, low x ∈ K) (g : SL p) : g ∈ K := by
  have ne (g : SL p) (hc : g 1 0 ≠ 0) : g ∈ K := by
    rw [factor g hc]
    exact K.mul_mem (K.mul_mem (hu _) (hl _)) (hu _)
  by_cases hc : g 1 0 = 0
  · have entry : (low 1 * g : SL p) 1 0 = g 0 0 := by
      simp [low_val, Matrix.mul_apply, Fin.sum_univ_two, hc]
    have ha : g 0 0 ≠ 0 := by
      intro h
      have := g.det_coe
      rw [Matrix.det_fin_two, h, hc] at this
      simp at this
    exact (K.mul_mem_cancel_left (hl 1)).mp (ne (low 1 * g) (by rwa [entry]))
  · exact ne g hc

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (SL p) V)

/-- Step 1: if `ρ(u) = 1`, then `ρ` is trivial on the generators and hence everywhere. -/
lemma all_one (h : ρ (up 1) = 1) (g : SL p) : ρ g = 1 := by
  let K : Subgroup (SL p) := MonoidHom.ker ρ
  have hu (x : ZMod p) : up x ∈ K := by
    rw [up_eq_pow]
    exact K.pow_mem h _
  refine generate K hu (fun x => ?_) g
  have e : low x = w * up (-x) * w⁻¹ := by rw [← low_mul_w]; group
  rw [e]
  exact (MonoidHom.normal_ker ρ).conj_mem _ (hu _) w

/-- Step 1: if `ρ(u) ≠ 1`, then `ρ(u)` has an eigenvalue `ζ ≠ 1`, and `ζ^p = 1`. -/
lemma eigenvalue [FiniteDimensional ℂ V] (h : ρ (up 1) ≠ 1) :
    ∃ (z : ℂ) (v : V), z ≠ 1 ∧ z ^ p = 1 ∧ v ≠ 0 ∧ ρ (up 1) v = z • v := by
  obtain ⟨b, c, hc, root⟩ := ExtensionsCharacters1.CharacterValues.eigenbasis ρ (up 1)
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 1 := by
    by_contra! all
    exact h (b.ext fun i => by rw [hc, all, one_smul]; rfl)
  have order : (up 1 : SL p) ^ p = 1 := by
    rw [up_pow, CharP.cast_eq_zero, ← Nat.cast_zero, ← up_pow, pow_zero]
  refine ⟨c i, b i, hi, ?_, b.ne_zero i, hc i⟩
  obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one order
  rw [hk, pow_mul, root, one_pow]

/-- Step 2: `t u t⁻¹ = u^(a²)`, written without the inverse. -/
lemma t_mul_up (a : ZMod p) (ha : a ≠ 0) : t a ha * up 1 = up 1 ^ (a ^ 2).val * t a ha := by
  rw [← up_eq_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up_val, t_val, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

/-- Step 2: `ζ^(a²)` is an eigenvalue of `ρ(u)`. -/
lemma square_eigenvalue {z : ℂ} {v : V} (hv0 : v ≠ 0) (hv : ρ (up 1) v = z • v) (a : ZMod p)
    (ha : a ≠ 0) : ∃ x : V, End.HasEigenvector (ρ (up 1)) (z ^ (a ^ 2).val) x := by
  have pow (n : ℕ) : ρ (up 1 ^ n) v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ]
  -- `v` is an eigenvector of `ρ(t)ρ(u)ρ(t)⁻¹ = ρ(u)^(a²)`, so `ρ(t)⁻¹v` is one of `ρ(u)`
  refine ⟨ρ (t a ha)⁻¹ v, End.mem_eigenspace_iff.mpr ?_, fun e => hv0 ?_⟩
  · have g : up 1 * (t a ha)⁻¹ = (t a ha)⁻¹ * up 1 ^ (a ^ 2).val := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, t_mul_up, mul_inv_cancel_right]
    rw [← mul_apply_eq_comp, ← map_mul, g, map_mul, mul_apply_eq_comp, pow, map_smul]
  · have := congrArg (ρ (t a ha)) e
    rwa [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, map_zero] at this

/-- The squares in `𝔽_p^×`. -/
def squares (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := by
  classical exact (univ.filter fun a : ZMod p => a ≠ 0).image fun a => a ^ 2

/-- There are `(p-1)/2` squares in `𝔽_p^×`, because `a² = b²` exactly for `b = a` and `b = -a`. -/
lemma card_squares (odd : p ≠ 2) : 2 * (squares p).card = p - 1 := by
  classical
  have two : (2 : ZMod p) ≠ 0 := by
    have : Fact (2 < p) := ⟨lt_of_le_of_ne (Fact.out : p.Prime).two_le odd.symm⟩
    exact Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have total : (univ.filter fun a : ZMod p => a ≠ 0).card = p - 1 := by
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  rw [← total, card_eq_sum_card_image (fun a : ZMod p => a ^ 2) (univ.filter fun a : ZMod p => a ≠ 0),
    mul_comm, ← smul_eq_mul, ← sum_const, squares]
  refine sum_congr (by congr!) fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  have ha := (mem_filter.mp ha).2
  have : ((univ.filter fun a : ZMod p => a ≠ 0).filter fun b => b ^ 2 = a ^ 2) = {a, -a} := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with rfl | rfl
    · exact ha
    · exact neg_ne_zero.mpr ha
  rw [this, card_pair]
  intro e
  have : 2 * a = 0 := by linear_combination e
  exact (mul_ne_zero two ha) this

end

/-- Certifies `grp.rows.smallest-degree.proof`. For an odd prime `p`, every irreducible complex
representation of `SL₂(𝔽_p)` that is not trivial has finite dimension at least `(p-1)/2`. -/
theorem smallest_degree (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) V) (irr : IsIrreducible ρ)
    (nontriv : ¬ IsTrivialRep ρ) :
    FiniteDimensional ℂ V ∧ ((p : ℝ) - 1) / 2 ≤ finrank ℂ V := by
  have fin := (ExtensionsCharacters2.Shared.finite_dimensional irr).1
  refine ⟨fin, ?_⟩
  obtain ⟨z, v, z1, zp, hv0, hv⟩ := eigenvalue ρ fun h => nontriv (trivial_of_all_one irr (all_one ρ h))
  have order : orderOf z = p := orderOf_eq_prime zp z1
  have ex (y : squares p) : ∃ x : V, End.HasEigenvector (ρ (up 1)) (z ^ (y : ZMod p).val) x := by
    classical
    obtain ⟨a, ha, e⟩ := mem_image.mp y.2
    rw [← e]
    exact square_eigenvalue ρ hv0 hv a (mem_filter.mp ha).2
  choose x hx using ex
  -- `ζ` has the order `p`, so different squares give different eigenvalues
  have inj : Function.Injective fun y : squares p => z ^ (y : ZMod p).val := by
    intro y y' e
    apply Subtype.ext
    apply ZMod.val_injective p
    exact pow_injOn_Iio_orderOf (by rw [order]; exact ZMod.val_lt _)
      (by rw [order]; exact ZMod.val_lt _) e
  have ind := End.eigenvectors_linearIndependent' (ρ (up 1)) _ inj x hx
  have le := ind.fintype_card_le_finrank
  rw [Fintype.card_coe] at le
  have c := card_squares odd
  have pos := (Fact.out : p.Prime).one_le
  have : (2 * (squares p).card : ℝ) = p - 1 := by
    have := congrArg (Nat.cast (R := ℝ)) c
    rwa [Nat.cast_sub pos, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at this
  have le' : ((squares p).card : ℝ) ≤ finrank ℂ V := by exact_mod_cast le
  linarith

end Arche.Lessons.Next.N11Rows.SmallestDegree
