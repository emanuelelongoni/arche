import Mathlib
import Arche.Lessons.Graphs.Genus

set_option autoImplicit false

/-! Definitions and auxiliary lemmas for the certificates on the sign of a permutation: factorisations
into transpositions, the sign defined by them, cycles counted as classes, inversions. -/

namespace Arche.Lessons.CertFour.PermSign.Shared

open Equiv Equiv.Perm Finset

/-! ### Factorisations and the sign (`grp.permutations.even-and-odd`, `grp.permutations.sign`) -/

section Factorisations
variable {X : Type*} [DecidableEq X]

/-- Every entry of the list is a transposition. -/
def Transpositions (l : List (Perm X)) : Prop := ∀ t ∈ l, t.IsSwap

/-- A product of an even number of transpositions. -/
def EvenPerm (σ : Perm X) : Prop := ∃ l, Transpositions l ∧ l.prod = σ ∧ Even l.length

/-- A product of an odd number of transpositions. -/
def OddPerm (σ : Perm X) : Prop := ∃ l, Transpositions l ∧ l.prod = σ ∧ Odd l.length

open Classical in
/-- The sign, defined by factorisations: `1` on the even permutations and `-1` on the others. -/
noncomputable def sgn (σ : Perm X) : ℤˣ := if EvenPerm σ then 1 else -1

variable (X) in
/-- Part 1 of the parity theorem. -/
def PartOne : Prop := ∀ l : List (Perm X), Transpositions l → l.prod = 1 → ¬ Odd l.length

variable (X) in
/-- Part 2 of the parity theorem. -/
def PartTwo : Prop := ∀ l l' : List (Perm X), Transpositions l → Transpositions l' →
  l.prod = l'.prod → l.length ≡ l'.length [MOD 2]

/-- The property of the homomorphism in part 3 of the parity theorem. -/
def IsSignHom (ε : Perm X →* ℤˣ) : Prop := ∀ t : Perm X, t.IsSwap → ε t = -1

variable (X) in
/-- The parity theorem `grp.permutations.sign` on the points `X`: parts 1, 2 and 3, that no
permutation is even and odd, that the homomorphism of part 3 is unique and is the sign, and that
the sign is onto if there are two points. -/
def Parity : Prop :=
  PartOne X ∧ PartTwo X ∧ (∀ σ : Perm X, ¬ (EvenPerm σ ∧ OddPerm σ)) ∧
  (∃! ε : Perm X →* ℤˣ, IsSignHom ε) ∧ (∀ ε : Perm X →* ℤˣ, IsSignHom ε → ∀ σ, ε σ = sgn σ) ∧
  (Nontrivial X → Function.Surjective (sgn : Perm X → ℤˣ))

lemma Transpositions.append {l m : List (Perm X)} (h : Transpositions l) (k : Transpositions m) :
    Transpositions (l ++ m) := fun t ht => (List.mem_append.mp ht).elim (h t) (k t)

lemma exists_factorisation [Finite X] (σ : Perm X) : ∃ l, Transpositions l ∧ l.prod = σ := by
  have := Fintype.ofFinite X
  obtain ⟨l, h, k⟩ := (truncSwapFactors σ).out
  exact ⟨l, k, h⟩

end Factorisations

/-! ### Cycles, fixed points included -/

section Cycles
variable {X : Type*}

/-- The cycles of `σ`, fixed points included: the classes of "lie on one cycle". -/
abbrev Cyc (σ : Perm X) : Type _ := Quotient (SameCycle.setoid σ)

/-- The number of cycles of `σ`, fixed points included. -/
noncomputable def cycles (σ : Perm X) : ℕ := Nat.card (Cyc σ)

/-- The length of a cycle: its number of points. -/
noncomputable def len {σ : Perm X} (o : Cyc σ) : ℕ :=
  Nat.card {x : X // Quotient.mk (SameCycle.setoid σ) x = o}

lemma mk_eq {σ : Perm X} {x y : X} :
    Quotient.mk (SameCycle.setoid σ) x = Quotient.mk _ y ↔ σ.SameCycle x y :=
  Quotient.eq (r := SameCycle.setoid σ)

lemma cycles_eq_z [Fintype X] [DecidableEq X] (σ : Perm X) : cycles σ = Graphs.Genus.z σ := by
  classical
  let f : Cyc σ → univ.image (Graphs.Genus.rep σ) := fun o =>
    ⟨o.out, mem_image.mpr ⟨o.out, mem_univ _, congrArg Quotient.out (Quotient.out_eq o)⟩⟩
  have bij : Function.Bijective f := by
    refine ⟨fun o p h => Quotient.out_injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨x, -, rfl⟩ := mem_image.mp hy
    exact ⟨Quotient.mk _ x, rfl⟩
  rw [cycles, Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

/-- A transposition on the right changes the number of cycles by exactly one: one cycle less if its
points lie in different cycles, one more if they lie in the same cycle. -/
lemma cycles_mul_swap [Fintype X] [DecidableEq X] (σ : Perm X) {a b : X} (ne : a ≠ b) :
    cycles (σ * swap a b) = cycles σ + 1 ∨ cycles (σ * swap a b) + 1 = cycles σ := by
  simp only [cycles_eq_z]
  by_cases h : σ.SameCycle a b
  · exact Or.inl (Graphs.Genus.splitCount σ ne h)
  · exact Or.inr (Graphs.Genus.merge σ h)

lemma cycles_one [Fintype X] [DecidableEq X] : cycles (1 : Perm X) = Fintype.card X := by
  rw [cycles_eq_z, Graphs.Genus.oneCount]

lemma sum_len [Fintype X] (σ : Perm X) [Fintype (Cyc σ)] : ∑ o : Cyc σ, len o = Fintype.card X := by
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (SameCycle.setoid σ))).symm, Nat.card_sigma]
  rfl

lemma len_pos [Finite X] {σ : Perm X} (o : Cyc σ) : 0 < len o := by
  have : Nonempty {x : X // Quotient.mk (SameCycle.setoid σ) x = o} :=
    o.inductionOn fun x => ⟨⟨x, rfl⟩⟩
  exact Nat.card_pos

end Cycles

/-! ### Inversions (`grp.permutations.inversions`) -/

section Inversions
variable {n : ℕ}

/-- The inversions of `σ`: the pairs of positions `i < j` with `σ i > σ j`. -/
def inversions (σ : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1

/-- The number of inversions. -/
def inv (σ : Perm (Fin n)) : ℕ := (inversions σ).card

lemma mem_inversions {σ : Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ inversions σ ↔ p.1 < p.2 ∧ σ p.2 < σ p.1 := by simp [inversions]

/-- An adjacent transposition `s_i = (i i+1)`. -/
def Adjacent (t : Perm (Fin n)) : Prop := ∃ i j : Fin n, j.val = i.val + 1 ∧ t = swap i j

lemma Adjacent.isSwap {t : Perm (Fin n)} (h : Adjacent t) : t.IsSwap := by
  obtain ⟨i, j, e, rfl⟩ := h
  exact ⟨i, j, fun k => by rw [k] at e; omega, rfl⟩

lemma inv_one : inv (1 : Perm (Fin n)) = 0 := by
  rw [inv, card_eq_zero, inversions, filter_eq_empty_iff]
  exact fun p _ h => lt_asymm h.1 h.2

/-- `s_i` keeps the order of every pair of positions other than `i, i+1`. -/
lemma keeps_order {i j p q : Fin n} (e : j.val = i.val + 1) (h : p < q) (ne : ¬ (p = i ∧ q = j)) :
    swap i j p < swap i j q := by
  simp only [swap_apply_def, Fin.ext_iff, Fin.lt_def] at *
  split_ifs <;> omega

/-- The pairs other than `(i, i+1)` that are inversions of `σ s_i` correspond to those of `σ`. -/
lemma other_pairs (σ : Perm (Fin n)) {i j : Fin n} (e : j.val = i.val + 1) :
    ((inversions (σ * swap i j)).erase (i, j)).card = ((inversions σ).erase (i, j)).card := by
  have key : ∀ τ : Perm (Fin n), ∀ p ∈ (inversions (τ * swap i j)).erase (i, j),
      (swap i j p.1, swap i j p.2) ∈ (inversions τ).erase (i, j) := by
    rintro τ ⟨p, q⟩ h
    simp only [mem_erase, mem_inversions, ne_eq, Prod.mk.injEq, Perm.mul_apply] at h ⊢
    refine ⟨?_, keeps_order e h.2.1 h.1, h.2.2⟩
    rintro ⟨a, b⟩
    have a' : p = j := by rw [← swap_apply_self i j p, a, swap_apply_left]
    have b' : q = i := by rw [← swap_apply_self i j q, b, swap_apply_right]
    have := h.2.1
    rw [a', b', Fin.lt_def] at this
    omega
  refine card_nbij' (fun p => (swap i j p.1, swap i j p.2)) (fun p => (swap i j p.1, swap i j p.2))
    (key σ) (fun p hp => key (σ * swap i j) p ?_) ?_ ?_
  · rwa [mul_assoc, swap_mul_self, mul_one]
  · intro p _; simp
  · intro p _; simp

/-- Multiplying by `s_i` adds an inversion if `σ i < σ (i+1)` and removes one otherwise. -/
lemma inv_mul_adjacent (σ : Perm (Fin n)) {i j : Fin n} (e : j.val = i.val + 1) :
    (σ i < σ j → inv (σ * swap i j) = inv σ + 1) ∧
    (σ j < σ i → inv (σ * swap i j) + 1 = inv σ) := by
  have lt : i < j := by rw [Fin.lt_def]; omega
  have old : (i, j) ∈ inversions σ ↔ σ j < σ i := by simp [mem_inversions, lt]
  have new : (i, j) ∈ inversions (σ * swap i j) ↔ σ i < σ j := by
    simp [mem_inversions, lt]
  have same := other_pairs σ e
  constructor
  · intro h
    rw [erase_eq_of_notMem (fun k => lt_asymm h (old.mp k))] at same
    rw [inv, inv, ← same, card_erase_add_one (new.mpr h)]
  · intro h
    rw [erase_eq_of_notMem (fun k => lt_asymm h (new.mp k))] at same
    rw [inv, inv, same, card_erase_add_one (old.mpr h)]

lemma inv_step (σ : Perm (Fin n)) {t : Perm (Fin n)} (h : Adjacent t) :
    inv (σ * t) = inv σ + 1 ∨ inv (σ * t) + 1 = inv σ := by
  obtain ⟨i, j, e, rfl⟩ := h
  have ne : i ≠ j := fun k => by rw [k] at e; omega
  rcases lt_or_gt_of_ne (σ.injective.ne ne) with h | h
  · exact Or.inl ((inv_mul_adjacent σ e).1 h)
  · exact Or.inr ((inv_mul_adjacent σ e).2 h)

end Inversions

end Arche.Lessons.CertFour.PermSign.Shared
