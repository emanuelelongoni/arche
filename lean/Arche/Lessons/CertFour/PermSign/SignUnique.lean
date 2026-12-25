import Arche.Lessons.CertFour.PermSign.ParityReduces

set_option autoImplicit false

/-! `grp.permutations.sign-is-unique`: the homomorphisms from the symmetric group to an abelian
group. -/

namespace Arche.Lessons.CertFour.PermSign.SignUnique

open Equiv Equiv.Perm Shared ParityReduces

variable {n : ℕ} {A : Type*} [CommGroup A]

/-- The transposition `(1 2)`. -/
def first (hn : 2 ≤ n) : Perm (Fin n) := swap ⟨0, by omega⟩ ⟨1, by omega⟩

lemma first_isSwap (hn : 2 ≤ n) : (first hn).IsSwap :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, rfl⟩

/-- All transpositions are conjugate, so `φ` takes one value on them. -/
lemma one_value (hn : 2 ≤ n) (φ : Perm (Fin n) →* A) {t : Perm (Fin n)} (h : t.IsSwap) :
    φ t = φ (first hn) := by
  obtain ⟨a, b, ne, rfl⟩ := h
  obtain ⟨π, e⟩ := isConj_iff.mp (isConj_swap
    (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp) ne)
  rw [← e, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  rfl

lemma square (hn : 2 ≤ n) (φ : Perm (Fin n) →* A) : φ (first hn) ^ 2 = 1 := by
  rw [pow_two, ← map_mul, first, swap_mul_self, map_one]

lemma value_prod (hn : 2 ≤ n) (φ : Perm (Fin n) →* A) {l : List (Perm (Fin n))}
    (h : Transpositions l) : φ l.prod = φ (first hn) ^ l.length := by
  rw [map_list_prod, List.eq_replicate_of_mem (a := φ (first hn)) (l := l.map φ),
    List.prod_replicate, List.length_map]
  intro u hu
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
  exact one_value hn φ (h t ht)

/-- The formula: `1` on even and `a` on odd permutations. -/
lemma formula (hn : 2 ≤ n) (φ : Perm (Fin n) →* A) (σ : Perm (Fin n)) :
    (EvenPerm σ → φ σ = 1) ∧ (OddPerm σ → φ σ = φ (first hn)) := by
  constructor
  · rintro ⟨l, h, rfl, k, e⟩
    rw [value_prod hn φ h, e, ← two_mul, pow_mul, square, one_pow]
  · rintro ⟨l, h, rfl, k, e⟩
    rw [value_prod hn φ h, e, pow_succ, pow_mul, square, one_pow, one_mul]

/-- For `a² = 1`, the homomorphism `ψ : {1, -1} → A` with `ψ(-1) = a`. -/
def ψ (a : A) (h : a ^ 2 = 1) : ℤˣ →* A where
  toFun u := if u = 1 then 1 else a
  map_one' := ite_eq_left rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [← pow_two, h]

/-- `ψ ∘ sgn`. -/
noncomputable def fromSquareRoot (a : A) (h : a ^ 2 = 1) : Perm (Fin n) →* A :=
  (ψ a h).comp (sgnHom part_two_known)

lemma sgn_first (hn : 2 ≤ n) : sgn (first hn) = -1 := sgn_swap part_two_known (first_isSwap hn)

lemma even_or_odd (σ : Perm (Fin n)) : EvenPerm σ ∨ OddPerm σ := by
  obtain ⟨l, h, e⟩ := exists_factorisation σ
  exact (Nat.even_or_odd l.length).imp (fun k => ⟨l, h, e, k⟩) fun k => ⟨l, h, e, k⟩

lemma sgn_even {σ : Perm (Fin n)} (h : EvenPerm σ) : sgn σ = 1 := ite_eq_left h

lemma sgn_odd {σ : Perm (Fin n)} (h : OddPerm σ) : sgn σ = -1 := by
  rw [sgn_eq_sign]; exact (oddPerm_iff σ).mp h

lemma fromSquareRoot_first (hn : 2 ≤ n) (a : A) (h : a ^ 2 = 1) :
    fromSquareRoot a h (first hn) = a := by
  change (if sgn (first hn) = 1 then 1 else a) = a
  rw [sgn_first]
  exact ite_eq_right (by decide)

lemma eq_fromSquareRoot (hn : 2 ≤ n) (φ : Perm (Fin n) →* A) :
    φ = fromSquareRoot (φ (first hn)) (square hn φ) := by
  ext σ
  change φ σ = if sgn σ = 1 then 1 else φ (first hn)
  rcases even_or_odd σ with h | h
  · rw [(formula hn φ σ).1 h, sgn_even h, ite_eq_left rfl]
  · rw [(formula hn φ σ).2 h, sgn_odd h, ite_eq_right (by decide)]

/-- The homomorphisms `S_n → A` correspond to the solutions of `a² = 1`. -/
noncomputable def correspondence (hn : 2 ≤ n) :
    (Perm (Fin n) →* A) ≃ {a : A // a ^ 2 = 1} where
  toFun φ := ⟨φ (first hn), square hn φ⟩
  invFun a := fromSquareRoot a.val a.property
  left_inv φ := (eq_fromSquareRoot hn φ).symm
  right_inv a := Subtype.ext (fromSquareRoot_first hn a.val a.property)

/-- Source: grp.permutations.sign-is-unique.proof-transpositions-are-conjugate-and-generate. -/
theorem homomorphismsToAbelianGroups {n : ℕ} (hn : 2 ≤ n) (A : Type*) [CommGroup A] :
    (∀ φ : Perm (Fin n) →* A, φ (first hn) ^ 2 = 1 ∧ (∀ t, t.IsSwap → φ t = φ (first hn)) ∧
      ∀ σ, (EvenPerm σ → φ σ = 1) ∧ (OddPerm σ → φ σ = φ (first hn))) ∧
    (∀ a : A, a ^ 2 = 1 → ∃ φ : Perm (Fin n) →* A,
      ∀ σ, (EvenPerm σ → φ σ = 1) ∧ (OddPerm σ → φ σ = a)) ∧
    (∃ e : (Perm (Fin n) →* A) ≃ {a : A // a ^ 2 = 1}, ∀ φ, (e φ : A) = φ (first hn)) ∧
    (∀ φ : Perm (Fin n) →* A, ∃ ψ : ℤˣ →* A, ∀ σ, φ σ = ψ (sgn σ)) ∧
    (∀ φ : Perm (Fin n) →* ℤˣ, Function.Surjective φ ↔ ∀ σ, φ σ = sgn σ) ∧
    (∀ φ : Perm (Fin n) →* ℤˣ, φ = 1 ∨ ∀ σ, φ σ = sgn σ) := by
  have dichotomy : ∀ φ : Perm (Fin n) →* ℤˣ, φ = 1 ∨ ∀ σ, φ σ = sgn σ := by
    intro φ
    rcases Int.units_eq_one_or (φ (first hn)) with h | h
    · left
      ext1 σ
      rcases even_or_odd σ with k | k
      · exact (formula hn φ σ).1 k
      · exact ((formula hn φ σ).2 k).trans h
    · right
      intro σ
      rcases even_or_odd σ with k | k
      · rw [(formula hn φ σ).1 k, sgn_even k]
      · rw [(formula hn φ σ).2 k, h, sgn_odd k]
  refine ⟨fun φ => ⟨square hn φ, fun t h => one_value hn φ h, formula hn φ⟩, fun a h => ?_,
    ⟨correspondence hn, fun φ => rfl⟩,
    fun φ => ⟨ψ _ (square hn φ), fun σ => DFunLike.congr_fun (eq_fromSquareRoot hn φ) σ⟩,
    fun φ => ⟨fun s => ?_, fun h => ?_⟩, dichotomy⟩
  · refine ⟨fromSquareRoot a h, fun σ => ?_⟩
    have := formula hn (fromSquareRoot a h) σ
    rwa [fromSquareRoot_first] at this
  · rcases dichotomy φ with rfl | k
    · obtain ⟨σ, hσ⟩ := s (-1)
      rw [MonoidHom.one_apply] at hσ
      exact absurd hσ (by decide)
    · exact k
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    intro u
    obtain ⟨σ, hσ⟩ := sgn_surjective (part_two_known (X := Fin n)) u
    exact ⟨σ, (h σ).trans hσ⟩

end Arche.Lessons.CertFour.PermSign.SignUnique
