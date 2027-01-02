import Arche.Lessons.ModulesPid.Smith
import Arche.Lessons.ModulesPid.SmithUnique

/-! Two matrices over a principal ideal domain are equivalent if and only if their minors of each
size generate the same ideal. Smith's form and the formula for its minors are cited. -/

open Matrix
open Arche.Lessons.ModulesPid.SmithUnique (delta Form)
namespace Arche.Lessons.Next.N9Grid.Equivalent
variable {R : Type*} [CommRing R] {m n : ℕ}

/-- `PAQ = B` for some invertible `P` and `Q`. -/
def MatEquiv (A B : Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ (P : (Matrix (Fin m) (Fin m) R)ˣ) (Q : (Matrix (Fin n) (Fin n) R)ˣ),
    P.val * A * Q.val = B

/-- mod.pid.smith, part (a), with the diagonal entries numbered `a 0, a 1, …`. -/
theorem exists_form [IsDomain R] [IsPrincipalIdealRing R] (A : Matrix (Fin m) (Fin n) R) :
    ∃ (P : (Matrix (Fin m) (Fin m) R)ˣ) (Q : (Matrix (Fin n) (Fin n) R)ˣ) (a : ℕ → R),
      Form (P.val * A * Q.val) a := by
  obtain ⟨P, Q, d, ⟨P, rfl⟩, ⟨Q, rfl⟩, chain, diag⟩ :=
    Arche.Lessons.ModulesPid.Smith.byFunctionals A
  refine ⟨P, Q, fun l => if h : l < n then d ⟨l, h⟩ else 0, fun i j => ?_, fun i j ij hj => ?_⟩
  · rw [diag]; simp
  · have hn : j < n := lt_of_lt_of_le hj (min_le_right _ _)
    simp only [hn, lt_of_le_of_lt ij hn, dite_true]
    exact chain _ _ ij

/-- Step 1. Both matrices have one diagonal form in common. -/
theorem step1 [IsDomain R] [IsPrincipalIdealRing R] {A B : Matrix (Fin m) (Fin n) R}
    (h : MatEquiv A B) (k : ℕ) (hk : k ≤ min m n) : delta A k = delta B k := by
  obtain ⟨P, Q, rfl⟩ := h
  obtain ⟨P', Q', a, ha⟩ := exists_form (P.val * A * Q.val)
  have ha' : Form ((P' * P).val * A * (Q * Q').val) a := by
    simpa only [Units.val_mul, Matrix.mul_assoc] using ha
  rw [(Arche.Lessons.ModulesPid.SmithUnique.uniqueness A _ _ a ha').1 k hk,
    (Arche.Lessons.ModulesPid.SmithUnique.uniqueness _ P' Q' a ha).1 k hk]

/-- Step 2, the entries. Equal products of the first entries give equal entries up to units. -/
theorem entries [IsDomain R] {t : ℕ} {a b : ℕ → R}
    (ha : ∀ i j, i ≤ j → j < t → a i ∣ a j) (hb : ∀ i j, i ≤ j → j < t → b i ∣ b j)
    (h : ∀ k, 1 ≤ k → k ≤ t → Ideal.span {∏ i ∈ Finset.range k, a i} =
      Ideal.span {∏ i ∈ Finset.range k, b i}) (i : ℕ) (hi : i < t) : Associated (a i) (b i) := by
  have next := Ideal.span_singleton_eq_span_singleton.mp (h (i + 1) (by omega) hi)
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · simpa using next
  have prev := Ideal.span_singleton_eq_span_singleton.mp (h i pos hi.le)
  rw [Finset.prod_range_succ, Finset.prod_range_succ] at next
  by_cases z : ∏ j ∈ Finset.range i, a j = 0
  · have vanish (v : ℕ → R) (hv : ∀ i j, i ≤ j → j < t → v i ∣ v j)
        (hz : ∏ j ∈ Finset.range i, v j = 0) : v i = 0 := by
      obtain ⟨l, hl, zero⟩ := Finset.prod_eq_zero_iff.mp hz
      exact zero_dvd_iff.mp (zero ▸ hv l i (Finset.mem_range.mp hl).le hi)
    rw [vanish a ha z, vanish b hb (prev.eq_zero_iff.mp z)]
  · exact Associated.of_mul_left next prev z

/-- Step 2, the last sentence. A diagonal matrix of units carries one form to the other. -/
theorem scale {D E : Matrix (Fin m) (Fin n) R} {a b : ℕ → R} (hD : Form D a) (hE : Form E b)
    (h : ∀ i < min m n, Associated (a i) (b i)) : MatEquiv D E := by
  classical
  choose! e he using h
  let ε : Fin m → Rˣ := fun i => if i.val < min m n then e i else 1
  let U : (Matrix (Fin m) (Fin m) R)ˣ :=
    ⟨diagonal fun i => (ε i).val, diagonal fun i => (ε i)⁻¹.val,
      by simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal]⟩
  refine ⟨U, 1, ?_⟩
  ext i j
  simp only [U, Units.val_one, Matrix.mul_one, diagonal_mul, hD.1, hE.1]
  split_ifs with ij
  · have hi : i.val < min m n := lt_min i.isLt (ij ▸ j.isLt)
    rw [← ij, ← he i hi, mul_comm]
    simp [ε, lt_min_iff.mp hi]
  · simp

theorem MatEquiv.symm {A B : Matrix (Fin m) (Fin n) R} (h : MatEquiv A B) :
    MatEquiv B A := by
  obtain ⟨P, Q, rfl⟩ := h
  exact ⟨P⁻¹, Q⁻¹, by simp [← Matrix.mul_assoc, Matrix.mul_assoc _ Q.val]⟩

theorem MatEquiv.trans {A B C : Matrix (Fin m) (Fin n) R} (h : MatEquiv A B)
    (h' : MatEquiv B C) : MatEquiv A C := by
  obtain ⟨P, Q, rfl⟩ := h
  obtain ⟨P', Q', rfl⟩ := h'
  exact ⟨P' * P, Q * Q', by simp only [Units.val_mul, Matrix.mul_assoc]⟩

/-- Step 2. Compare the two diagonal forms. -/
theorem step2 [IsDomain R] [IsPrincipalIdealRing R] {A B : Matrix (Fin m) (Fin n) R}
    (h : ∀ k, 1 ≤ k → k ≤ min m n → delta A k = delta B k) : MatEquiv A B := by
  obtain ⟨P, Q, a, ha⟩ := exists_form A
  obtain ⟨P', Q', b, hb⟩ := exists_form B
  have key := entries ha.2 hb.2 fun k one hk => by
    rw [← (Arche.Lessons.ModulesPid.SmithUnique.uniqueness A P Q a ha).1 k hk,
      ← (Arche.Lessons.ModulesPid.SmithUnique.uniqueness B P' Q' b hb).1 k hk, h k one hk]
  exact MatEquiv.trans ⟨P, Q, rfl⟩
    ((scale ha hb key).trans (MatEquiv.symm ⟨P', Q', rfl⟩))

/-- mod.grid.equivalent.proof. Equivalence is decided by the ideals of the minors. -/
theorem equivalent_iff [IsDomain R] [IsPrincipalIdealRing R] (A B : Matrix (Fin m) (Fin n) R) :
    MatEquiv A B ↔ ∀ k, 1 ≤ k → k ≤ min m n → delta A k = delta B k :=
  ⟨fun h k _ hk => step1 h k hk, step2⟩

end Arche.Lessons.Next.N9Grid.Equivalent
