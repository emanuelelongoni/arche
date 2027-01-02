import Arche.Lessons.CertFour.PermSign.Shared

set_option autoImplicit false

/-! `grp.permutations.parity-reduces-to-the-identity`: the three forms of the parity theorem are
equivalent, and each gives the sign homomorphism. -/

namespace Arche.Lessons.CertFour.PermSign.ParityReduces

open Equiv Equiv.Perm Shared

variable {X : Type*} [DecidableEq X]

/-- A transposition is its own inverse, so the inverse of a product of transpositions is the same
list read backwards. -/
lemma prod_reverse {l : List (Perm X)} (h : Transpositions l) : l.reverse.prod = l.prod⁻¹ := by
  rw [List.prod_inv_reverse, List.map_congr_left (g := id), List.map_id]
  intro t ht
  obtain ⟨x, y, -, rfl⟩ := h t ht
  exact swap_inv x y

/-- Part 1 implies part 2: one factorisation read backwards, followed by the other. -/
lemma two_of_one (one : PartOne X) : PartTwo X := by
  intro l l' h h' e
  have back : Transpositions (l'.reverse ++ l) :=
    Transpositions.append (fun t ht => h' t (List.mem_reverse.mp ht)) h
  have id : (l'.reverse ++ l).prod = 1 := by
    rw [List.prod_append, prod_reverse h', e, inv_mul_cancel]
  have := one _ back id
  rw [List.length_append, List.length_reverse, Nat.not_odd_iff_even, Nat.even_iff] at this
  rw [Nat.ModEq]
  omega

/-- Part 2 implies part 1: compare with the empty product. -/
lemma one_of_two (two : PartTwo X) : PartOne X := by
  intro l h e odd
  have := two l [] h (by simp [Transpositions]) (by simpa using e)
  rw [Nat.odd_iff] at odd
  rw [Nat.ModEq, List.length_nil] at this
  omega

/-- By part 2 the sign is `(-1)^m` for any factorisation of length `m`. -/
lemma sgn_prod (two : PartTwo X) {l : List (Perm X)} (h : Transpositions l) :
    sgn l.prod = (-1) ^ l.length := by
  rcases Nat.even_or_odd l.length with e | o
  · rw [e.neg_one_pow, sgn, ite_eq_left ⟨l, h, rfl, e⟩]
  · rw [o.neg_one_pow, sgn, ite_eq_right]
    rintro ⟨m, hm, p, e⟩
    have := two l m h hm p.symm
    rw [Nat.odd_iff] at o
    rw [Nat.even_iff] at e
    rw [Nat.ModEq] at this
    omega

lemma sgn_one : sgn (1 : Perm X) = 1 :=
  ite_eq_left ⟨[], by simp [Transpositions], by simp, by simp⟩

/-- By part 2 the sign is a homomorphism: write the two factorisations one after the other. -/
lemma sgn_mul [Finite X] (two : PartTwo X) (σ π : Perm X) : sgn (σ * π) = sgn σ * sgn π := by
  obtain ⟨l, h, rfl⟩ := exists_factorisation σ
  obtain ⟨m, k, rfl⟩ := exists_factorisation π
  rw [← List.prod_append, sgn_prod two (h.append k), sgn_prod two h, sgn_prod two k,
    List.length_append, pow_add]

lemma sgn_swap (two : PartTwo X) {t : Perm X} (h : t.IsSwap) : sgn t = -1 := by
  have := sgn_prod two (l := [t]) (by simpa [Transpositions] using h)
  simpa using this

/-- The sign as a homomorphism, once part 2 is known. -/
noncomputable def sgnHom [Finite X] (two : PartTwo X) : Perm X →* ℤˣ where
  toFun := sgn
  map_one' := sgn_one
  map_mul' := sgn_mul two

lemma sgn_surjective [Nontrivial X] (two : PartTwo X) :
    Function.Surjective (sgn : Perm X → ℤˣ) := by
  obtain ⟨x, y, ne⟩ := exists_pair_ne X
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, sgn_one⟩
  · exact ⟨swap x y, sgn_swap two ⟨x, y, ne, rfl⟩⟩

lemma hom_prod {ε : Perm X →* ℤˣ} (three : IsSignHom ε) {l : List (Perm X)}
    (h : Transpositions l) : ε l.prod = (-1) ^ l.length := by
  rw [map_list_prod, List.eq_replicate_of_mem (a := -1) (l := l.map ε), List.prod_replicate,
    List.length_map]
  intro u hu
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
  exact three t (h t ht)

/-- Part 3 implies part 2: evaluate the homomorphism on both factorisations. -/
lemma two_of_three {ε : Perm X →* ℤˣ} (three : IsSignHom ε) : PartTwo X := by
  intro l l' h h' e
  have : (-1 : ℤˣ) ^ l.length = (-1) ^ l'.length := by
    rw [← hom_prod three h, ← hom_prod three h', e]
  rw [Nat.ModEq]
  rcases Nat.even_or_odd l.length with a | a <;> rcases Nat.even_or_odd l'.length with b | b <;>
    rw [a.neg_one_pow, b.neg_one_pow] at this <;>
    simp only [Nat.even_iff, Nat.odd_iff] at a b
  · omega
  · exact absurd this (by decide)
  · exact absurd this (by decide)
  · omega

lemma hom_eq_sgn [Finite X] {ε : Perm X →* ℤˣ} (three : IsSignHom ε) (σ : Perm X) :
    ε σ = sgn σ := by
  obtain ⟨l, h, rfl⟩ := exists_factorisation σ
  rw [hom_prod three h, sgn_prod (two_of_three three) h]

/-- Part 2 gives the whole parity theorem. -/
theorem parity_of_two [Finite X] (two : PartTwo X) : Parity X := by
  refine ⟨one_of_two two, two, ?_, ⟨sgnHom two, fun t h => sgn_swap two h, ?_⟩, ?_, ?_⟩
  · rintro σ ⟨⟨l, h, e, a⟩, m, k, f, b⟩
    have := two l m h k (e.trans f.symm)
    rw [Nat.even_iff] at a
    rw [Nat.odd_iff] at b
    rw [Nat.ModEq] at this
    omega
  · exact fun ε three => MonoidHom.ext fun σ => hom_eq_sgn three σ
  · exact fun ε three σ => hom_eq_sgn three σ
  · exact fun _ => sgn_surjective two

/-- Source: grp.permutations.parity-reduces-to-the-identity.proof-reverse-one-factorisation. -/
theorem reverseOneFactorisation (n : ℕ) :
    (PartOne (Fin n) → PartTwo (Fin n)) ∧ (PartTwo (Fin n) → PartOne (Fin n)) ∧
    (PartTwo (Fin n) →
      (∃! f : Perm (Fin n) → ℤˣ, ∀ l, Transpositions l → f l.prod = (-1) ^ l.length) ∧
      (∀ l : List (Perm (Fin n)), Transpositions l → sgn l.prod = (-1) ^ l.length) ∧
      (∃ ε : Perm (Fin n) →* ℤˣ, (∀ σ, ε σ = sgn σ) ∧ IsSignHom ε) ∧
      (2 ≤ n → Function.Surjective (sgn : Perm (Fin n) → ℤˣ))) ∧
    (∀ ε : Perm (Fin n) →* ℤˣ, IsSignHom ε → PartTwo (Fin n) ∧ ∀ σ, ε σ = sgn σ) := by
  refine ⟨two_of_one, one_of_two, fun two => ⟨⟨sgn, fun l h => sgn_prod two h, ?_⟩,
    fun l h => sgn_prod two h, ⟨sgnHom two, fun _ => rfl, fun t h => sgn_swap two h⟩, ?_⟩,
    fun ε three => ⟨two_of_three three, hom_eq_sgn three⟩⟩
  · intro f hf
    funext σ
    obtain ⟨l, h, rfl⟩ := exists_factorisation σ
    exact (hf l h).trans (sgn_prod two h).symm
  · intro hn
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    exact sgn_surjective two

/-! For the certificates that take the parity theorem as known: the sign of this folder is
Mathlib's. The proofs of the parity theorem itself do not use this. -/

lemma sgn_eq_sign [Fintype X] (σ : Perm X) : sgn σ = sign σ :=
  (hom_eq_sgn (ε := sign) (fun _ h => h.sign_eq) σ).symm

/-- Part 2 of the parity theorem, for the certificates that take the theorem as known. -/
lemma part_two_known [Fintype X] : PartTwo X :=
  two_of_three (ε := sign) fun _ h => h.sign_eq

lemma evenPerm_iff [Fintype X] (σ : Perm X) : EvenPerm σ ↔ sign σ = 1 := by
  rw [← sgn_eq_sign, sgn]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma oddPerm_iff [Fintype X] (σ : Perm X) : OddPerm σ ↔ sign σ = -1 := by
  have three : IsSignHom (sign : Perm X →* ℤˣ) := fun _ h => h.sign_eq
  constructor
  · rintro ⟨l, h, rfl, o⟩
    rw [hom_prod three h, o.neg_one_pow]
  · intro h
    obtain ⟨l, k, rfl⟩ := exists_factorisation σ
    refine ⟨l, k, rfl, ?_⟩
    rw [hom_prod three k] at h
    by_contra o
    rw [(Nat.not_odd_iff_even.mp o).neg_one_pow] at h
    exact absurd h (by decide)

end Arche.Lessons.CertFour.PermSign.ParityReduces
