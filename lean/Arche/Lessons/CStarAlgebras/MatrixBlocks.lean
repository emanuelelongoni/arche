import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Tactic

/-!
The sizes of the blocks of a finite product of matrix algebras are determined by the algebra. This
is step 5 of the proof of ana.cstar.finite.
-/

namespace Arche.Lessons.CStarAlgebras.MatrixBlocks

/-- An element that commutes with all others and is equal to its square. -/
def Central {R : Type*} [Ring R] (p : R) : Prop := (∀ x, p * x = x * p) ∧ p * p = p

/-- A nonzero such element that is not a sum of two others, different from zero. -/
def Primitive {R : Type*} [Ring R] (p : R) : Prop :=
  Central p ∧ p ≠ 0 ∧ ¬ ∃ q r, Central q ∧ Central r ∧ q ≠ 0 ∧ r ≠ 0 ∧ p = q + r

theorem Central.map {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) {p : R} (h : Central p) :
    Central (e p) := by
  refine ⟨fun x => ?_, by rw [← map_mul, h.2]⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [← map_mul, h.1, map_mul]

/-- An isomorphism respects this. -/
theorem Primitive.map {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) {p : R} (h : Primitive p) :
    Primitive (e p) := by
  refine ⟨h.1.map e, fun h0 => h.2.1 (e.injective (h0.trans (map_zero e).symm)), ?_⟩
  rintro ⟨q, r, hq, hr, q0, r0, s⟩
  refine h.2.2 ⟨e.symm q, e.symm r, hq.map e.symm, hr.map e.symm, ?_, ?_, ?_⟩
  · exact fun h => q0 (e.symm.injective (h.trans (map_zero _).symm))
  · exact fun h => r0 (e.symm.injective (h.trans (map_zero _).symm))
  · rw [← map_add, ← s, e.symm_apply_apply]

variable {k : ℕ} {n : Fin k → ℕ}

/-- `M_{n₁} × ⋯ × M_{n_k}`. -/
abbrev Blocks (n : Fin k → ℕ) := ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ

/-- The family with the identity matrix at the place `i` and `0` at all other places. -/
def block (n : Fin k → ℕ) (i : Fin k) : Blocks n := Pi.single i 1

/-- The elements that commute with all others are the families of scalar matrices; for those with
`p² = p` the scalars are `0` or `1`. -/
theorem central_scalar (hn : ∀ i, 1 ≤ n i) {p : Blocks n} (h : Central p) (i : Fin k) :
    p i = 0 ∨ p i = 1 := by
  have c : ∀ x, p i * x = x * p i := fun x => by
    have := congrFun (h.1 (Pi.single i x)) i
    simpa using this
  obtain ⟨a, ha⟩ : p i ∈ Set.range (Matrix.scalar (Fin (n i))) :=
    Matrix.mem_range_scalar_of_commute_single fun u v _ => (c _).symm
  have sq := congrFun h.2 i
  let z : Fin (n i) := ⟨0, hn i⟩
  have e : a * a = a := by
    have h2 : p i * p i = p i := sq
    rw [← ha, ← map_mul] at h2
    simpa using congrFun (congrFun h2 z) z
  have e' : a = 0 ∨ a = 1 := by
    rcases eq_or_ne a 0 with h0 | h0
    · exact .inl h0
    · exact .inr (mul_left_cancel₀ h0 (e.trans (mul_one a).symm))
  rcases e' with rfl | rfl
  · left; rw [← ha, map_zero]
  · right; rw [← ha, map_one]

theorem one_ne (hn : ∀ i, 1 ≤ n i) (i : Fin k) : (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ) ≠ 0 := by
  have : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
  exact one_ne_zero

theorem block_central (i : Fin k) : Central (block n i) := by
  constructor
  · intro x; funext j
    by_cases h : j = i
    · subst h; simp [block]
    · simp [block, h]
  · rw [block, ← Pi.single_mul, mul_one]

theorem block_ne (hn : ∀ i, 1 ≤ n i) (i : Fin k) : block n i ≠ 0 := fun h =>
  one_ne hn i (by simpa [block] using congrFun h i)

/-- The minimal elements of this kind are the families `p_i`. -/
theorem primitive_iff (hn : ∀ i, 1 ≤ n i) (p : Blocks n) :
    Primitive p ↔ ∃ i, block n i = p := by
  constructor
  · rintro ⟨c, p0, hp⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp p0
    have h1 : p i = 1 := (central_scalar hn c i).resolve_left hi
    refine ⟨i, ?_⟩
    by_contra hne
    have mul : p * block n i = block n i := by
      funext j
      by_cases e : j = i
      · subst e; simp [block, h1]
      · simp [block, e]
    refine hp ⟨block n i, p - block n i, block_central i, ⟨fun x => ?_, ?_⟩, block_ne hn i,
      fun h => hne (sub_eq_zero.mp h).symm, by abel⟩
    · rw [sub_mul, mul_sub, c.1, (block_central i).1]
    · rw [sub_mul, mul_sub, mul_sub, c.2, mul, ← c.1, mul, (block_central i).2]; abel
  · rintro ⟨i, rfl⟩
    refine ⟨block_central i, block_ne hn i, ?_⟩
    rintro ⟨q, r, hq, hr, q0, r0, s⟩
    have s' (j) : block n i j = q j + r j := congrFun s j
    -- away from `i` both are zero
    have away (j) (h : j ≠ i) : q j = 0 ∧ r j = 0 := by
      have := s' j
      rw [block, Pi.single_eq_of_ne h] at this
      rcases central_scalar hn hq j with a | a <;> rcases central_scalar hn hr j with b | b <;>
        rw [a, b] at this
      · exact ⟨a, b⟩
      · exact absurd (by simpa using this.symm) (one_ne hn j)
      · exact absurd (by simpa using this.symm) (one_ne hn j)
      · have two : (2 : ℂ) • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) = 0 := by
          rw [two_smul]; exact this.symm
        exact absurd ((smul_eq_zero.mp two).resolve_left two_ne_zero) (one_ne hn j)
    have at_i := s' i
    rw [block, Pi.single_eq_same] at at_i
    rcases central_scalar hn hq i with a | a
    · refine q0 (funext fun j => ?_)
      by_cases e : j = i
      · subst e; exact a
      · exact (away j e).1
    · refine r0 (funext fun j => ?_)
      by_cases e : j = i
      · subst e
        rw [a] at at_i
        exact (add_eq_left.mp at_i.symm)
      · exact (away j e).2

/-- The space `p_i B` has the dimension `n_i²`. -/
theorem block_finrank (i : Fin k) :
    Module.finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ (block n i))) = n i ^ 2 := by
  have : LinearMap.range (LinearMap.mulLeft ℂ (block n i)) =
      LinearMap.range (LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) := by
    have e (x : Blocks n) : block n i * x = Pi.single i (x i) := by
      funext j
      by_cases h : j = i
      · subst h; simp [block]
      · simp [block, h]
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x i, (e x).symm⟩
    · rintro ⟨x, rfl⟩; exact ⟨Pi.single i x, (e _).trans (by simp)⟩
  have inj : Function.Injective
      (LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) := fun x y h => by
    simpa using congrFun h i
  rw [this, LinearMap.finrank_range_of_inj inj, Module.finrank_matrix]
  simp [sq]

/-- Step 5. The numbers are determined up to order. -/
theorem sizes {k l : ℕ} {n : Fin k → ℕ} {m : Fin l → ℕ} (hn : ∀ i, 1 ≤ n i) (hm : ∀ i, 1 ≤ m i)
    (e : Blocks n ≃ₐ[ℂ] Blocks m) : ∃ σ : Fin k ≃ Fin l, ∀ i, m (σ i) = n i := by
  have list {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 1 ≤ n i) :
      Function.Bijective fun i => (⟨block n i, (primitive_iff hn _).mpr ⟨i, rfl⟩⟩ :
        {p : Blocks n // Primitive p}) := by
    constructor
    · intro i j h
      by_contra hij
      have := congrFun (congrArg Subtype.val h) i
      simp only [block, Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
      exact one_ne hn i this
    · rintro ⟨p, hp⟩
      obtain ⟨i, hi⟩ := (primitive_iff hn p).mp hp
      exact ⟨i, Subtype.ext hi⟩
  let E : {p : Blocks n // Primitive p} ≃ {p : Blocks m // Primitive p} :=
    e.toEquiv.subtypeEquiv fun p => ⟨fun h => h.map e.toRingEquiv, fun h => by
      have := h.map e.symm.toRingEquiv
      have s : e.symm.toRingEquiv (e.toEquiv p) = p := e.symm_apply_apply p
      rwa [s] at this⟩
  let σ := (Equiv.ofBijective _ (list hn)).trans (E.trans (Equiv.ofBijective _ (list hm)).symm)
  refine ⟨σ, fun i => ?_⟩
  have h : block m (σ i) = e (block n i) := congrArg Subtype.val
    ((Equiv.ofBijective _ (list hm)).apply_symm_apply (E ⟨block n i, _⟩))
  have r : (LinearMap.range (LinearMap.mulLeft ℂ (block n i))).map e.toLinearEquiv.toLinearMap =
      LinearMap.range (LinearMap.mulLeft ℂ (block m (σ i))) := by
    rw [h]
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e x, (map_mul e _ _).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨_, ⟨e.symm x, rfl⟩, ?_⟩
      exact (map_mul e _ _).trans (by rw [e.apply_symm_apply]; rfl)
  have d := LinearEquiv.finrank_map_eq e.toLinearEquiv
    (LinearMap.range (LinearMap.mulLeft ℂ (block n i)))
  have d' := (congrArg (fun S : Submodule ℂ (Blocks m) => Module.finrank ℂ S) r).symm.trans d
  rw [block_finrank, block_finrank] at d'
  exact Nat.pow_left_injective (n := 2) (by norm_num) d'

end Arche.Lessons.CStarAlgebras.MatrixBlocks
