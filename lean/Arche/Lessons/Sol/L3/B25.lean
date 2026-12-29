import Mathlib
import Arche.Lessons.Permutations.SymmetricNormal
import Arche.Lessons.Astra.PermutationsClassSplitting1.Inverse

/-! Witnesses against false claims about permutation groups. Points `1, …, n` are `Fin n`. -/

namespace Arche.Lessons.Sol.L3.B25

open Equiv Equiv.Perm

section SameType

def c3 : Perm (Fin 3) := swap 0 1 * swap 1 2
def c4 : Perm (Fin 4) := swap 0 1 * swap 1 2
def x3 : alternatingGroup (Fin 3) := ⟨c3, by rw [mem_alternatingGroup]; decide⟩
def x4 : alternatingGroup (Fin 4) := ⟨c4, by rw [mem_alternatingGroup]; decide⟩

lemma nc3 : ¬ IsConj x3 (x3 ^ 2) := by rw [isConj_iff]; decide
lemma nc4 : ¬ IsConj x4 (x4 ^ 2) := by rw [isConj_iff]; decide

/-- grp.permutations.false-same-type-conjugate-in-an.witness -/
theorem sameType :
    (c3 = c[0, 1, 2] ∧ c3 ^ 2 = c[0, 2, 1] ∧ (∀ a b : alternatingGroup (Fin 3), a * b = b * a) ∧
      x3.1.cycleType = (x3 ^ 2).1.cycleType ∧ ¬ IsConj x3 (x3 ^ 2)) ∧
    (¬ (∀ a b : alternatingGroup (Fin 4), a * b = b * a) ∧
      x4.1.cycleType = (x4 ^ 2).1.cycleType ∧ ¬ IsConj x4 (x4 ^ 2) ∧
      (∀ g : Perm (Fin 4), g * c4 * g⁻¹ = c4 ^ 2 ↔ g = swap 0 1 ∨ g = swap 0 2 ∨ g = swap 1 2) ∧
      sign (swap (0 : Fin 4) 1) = -1 ∧ sign (swap (0 : Fin 4) 2) = -1 ∧
      sign (swap (1 : Fin 4) 2) = -1) ∧
    (∀ (n : ℕ) (x y g h : Perm (Fin n)), g * x * g⁻¹ = y → h * x * h⁻¹ = y →
      Commute (g⁻¹ * h) x) ∧
    ¬ (∀ (n : ℕ) (a b : alternatingGroup (Fin n)), a.1.cycleType = b.1.cycleType → IsConj a b) := by
  have t3 : x3.1.cycleType = (x3 ^ 2).1.cycleType := by decide
  have t4 : x4.1.cycleType = (x4 ^ 2).1.cycleType := by decide
  refine ⟨⟨by decide, by decide, by decide, t3, nc3⟩,
    ⟨by decide, t4, nc4, by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro n x y g h e1 e2
    have e : g * x * g⁻¹ = h * x * h⁻¹ := e1.trans e2.symm
    change g⁻¹ * h * x = x * (g⁻¹ * h)
    calc g⁻¹ * h * x = g⁻¹ * (h * x * h⁻¹) * h := by group
      _ = g⁻¹ * (g * x * g⁻¹) * h := by rw [e]
      _ = x * (g⁻¹ * h) := by group
  · intro H
    exact nc3 (H 3 _ _ t3)

end SameType

section Sign

/-- grp.permutations.false-sign-is-parity-of-cycle-count.witness -/
theorem signCycles :
    ((1 : Perm (Fin 3)).partition.parts.card = 3 ∧ (-1 : ℤˣ) ^ 3 = -1 ∧
      sign (1 : Perm (Fin 3)) = 1) ∧
    ((1 : Perm (Fin 1)).partition.parts.card = 1 ∧ (-1 : ℤˣ) ^ 1 = -1 ∧
      sign (1 : Perm (Fin 1)) = 1) ∧
    (∀ n : ℕ, (1 : Perm (Fin n)).partition.parts.card = n) ∧
    (∀ (n : ℕ) (σ : Perm (Fin n)),
      sign σ = (-1) ^ (n - σ.partition.parts.card) ∧
      (-1 : ℤˣ) ^ (n - σ.partition.parts.card) = (-1) ^ n * (-1) ^ σ.partition.parts.card ∧
      (Even n → sign σ = (-1) ^ σ.partition.parts.card) ∧
      (Odd n → sign σ ≠ (-1) ^ σ.partition.parts.card)) ∧
    ¬ (∀ (n : ℕ) (σ : Perm (Fin n)), sign σ = (-1) ^ σ.partition.parts.card) := by
  have one : ∀ n : ℕ, (1 : Perm (Fin n)).partition.parts.card = n := by
    intro n
    simp [parts_partition]
  have main : ∀ (n : ℕ) (σ : Perm (Fin n)),
      sign σ = (-1) ^ (n - σ.partition.parts.card) ∧
      (-1 : ℤˣ) ^ (n - σ.partition.parts.card) = (-1) ^ n * (-1) ^ σ.partition.parts.card := by
    intro n σ
    have h1 : σ.partition.parts.card = σ.cycleType.card + (n - σ.cycleType.sum) := by
      rw [parts_partition, Multiset.card_add, Multiset.card_replicate, sum_cycleType,
        Fintype.card_fin]
    have h2 : σ.cycleType.sum ≤ n := by
      rw [sum_cycleType]; simpa using σ.supportFinset.card_le_univ
    have h3 : σ.cycleType.card * 2 ≤ σ.cycleType.sum := by
      simpa using Multiset.card_nsmul_le_sum (s := σ.cycleType) (a := 2)
        (fun x hx => two_le_of_mem_cycleType hx)
    have pm : ∀ a b : ℕ, Even (a + b) → (-1 : ℤˣ) ^ a = (-1) ^ b := by
      intro a b h
      rw [Nat.even_add] at h
      rcases Nat.even_or_odd a with ha | ha
      · rw [ha.neg_one_pow, (h.mp ha).neg_one_pow]
      · have hb : Odd b := by
          rw [← Nat.not_even_iff_odd]; exact fun e => Nat.not_even_iff_odd.mpr ha (h.mpr e)
        rw [ha.neg_one_pow, hb.neg_one_pow]
    constructor
    · rw [sign_of_cycleType]
      apply pm
      rw [Nat.even_iff]; omega
    · rw [← pow_add]
      apply pm
      rw [Nat.even_iff]; omega
  refine ⟨⟨one 3, by decide, map_one _⟩, ⟨one 1, by decide, map_one _⟩, one, ?_, ?_⟩
  · intro n σ
    obtain ⟨a, b⟩ := main n σ
    refine ⟨a, b, ?_, ?_⟩
    · intro h
      rw [a, b, h.neg_one_pow, one_mul]
    · intro h e
      rw [a, b, h.neg_one_pow, neg_one_mul] at e
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ σ.partition.parts.card) with h' | h' <;>
        rw [h'] at e <;> exact absurd e (by decide)
  · intro H
    have h := H 1 1
    rw [one 1, map_one] at h
    exact absurd h (by decide)

end Sign

section Simple

set_option maxRecDepth 20000

abbrev A5 := alternatingGroup (Fin 5)

def mk5 (p : Perm (Fin 5)) (h : sign p = 1 := by decide) : A5 := ⟨p, mem_alternatingGroup.mpr h⟩

def d : A5 := mk5 (swap 0 1 * swap 2 3)
def d' : A5 := mk5 (swap 0 2 * swap 1 3)
def t : A5 := mk5 (swap 0 1 * swap 1 2)
def u : A5 := mk5 (swap 0 1 * swap 3 4)
def f : A5 := mk5 (swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4)
def w : A5 := mk5 (swap 1 4 * swap 2 3)

lemma card_closure_eq (S : Set A5) (F : Finset A5) (one : (1 : A5) ∈ F)
    (mul : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F) (sub : S ⊆ F)
    (gen : ∀ a ∈ F, a ∈ Subgroup.closure S) :
    Nat.card (Subgroup.closure S) = F.card := by
  let M : Submonoid A5 := { carrier := F, one_mem' := one, mul_mem' := fun ha hb => mul _ ha _ hb }
  let K : Subgroup A5 :=
    { M with
      inv_mem' := by
        intro a ha
        have h : a⁻¹ = a ^ (orderOf a - 1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
        rw [h]
        exact pow_mem (show a ∈ M from ha) _ }
  have e : (Subgroup.closure S : Set A5) = F :=
    Set.Subset.antisymm ((Subgroup.closure_le K).mpr sub) gen
  change Nat.card (Subgroup.closure S : Set A5) = F.card
  rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset]

lemma gens_mem {S : Set A5} {a : A5} (h : a ∈ S) : a ∈ Subgroup.closure S :=
  Subgroup.subset_closure h

lemma card2 : Nat.card (Subgroup.closure {d}) = 2 := by
  rw [card_closure_eq {d} {1, d} (by decide) (by decide) (by simp)]
  · decide
  · have hd : d ∈ Subgroup.closure ({d} : Set A5) := gens_mem (by simp)
    simp [hd]

lemma card3 : Nat.card (Subgroup.closure {t}) = 3 := by
  rw [card_closure_eq {t} {1, t, t * t} (by decide) (by decide) (by simp)]
  · decide
  · have h : t ∈ Subgroup.closure ({t} : Set A5) := gens_mem (by simp)
    simp [h, mul_mem h h]

lemma card4 : Nat.card (Subgroup.closure {d, d'}) = 4 := by
  rw [card_closure_eq {d, d'} {1, d, d', d * d'} (by decide) (by decide)
    (by intro a ha; rcases ha with rfl | rfl <;> simp)]
  · decide
  · have h : d ∈ Subgroup.closure ({d, d'} : Set A5) := gens_mem (by simp)
    have k : d' ∈ Subgroup.closure ({d, d'} : Set A5) := gens_mem (by simp)
    simp [h, k, mul_mem h k]

lemma card5 : Nat.card (Subgroup.closure {f}) = 5 := by
  rw [card_closure_eq {f} {1, f, f * f, f * f * f, f * f * f * f} (by decide) (by decide) (by simp)]
  · decide
  · have h : f ∈ Subgroup.closure ({f} : Set A5) := gens_mem (by simp)
    have h2 := mul_mem h h
    have h3 := mul_mem h2 h
    have h4 := mul_mem h3 h
    simp [h, h2, h3, h4]

lemma card6 : Nat.card (Subgroup.closure {t, u}) = 6 := by
  rw [card_closure_eq {t, u} {1, t, t * t, u, t * u, t * t * u} (by decide) (by decide)
    (by intro a ha; rcases ha with rfl | rfl <;> simp)]
  · decide
  · have h : t ∈ Subgroup.closure ({t, u} : Set A5) := gens_mem (by simp)
    have k : u ∈ Subgroup.closure ({t, u} : Set A5) := gens_mem (by simp)
    have h2 := mul_mem h h
    simp [h, k, h2, mul_mem h k, mul_mem h2 k]

lemma card10 : Nat.card (Subgroup.closure {f, w}) = 10 := by
  rw [card_closure_eq {f, w}
    {1, f, f * f, f * f * f, f * f * f * f, w, f * w, f * f * w, f * f * f * w, f * f * f * f * w}
    (by decide) (by decide) (by intro a ha; rcases ha with rfl | rfl <;> simp)]
  · decide
  · have h : f ∈ Subgroup.closure ({f, w} : Set A5) := gens_mem (by simp)
    have k : w ∈ Subgroup.closure ({f, w} : Set A5) := gens_mem (by simp)
    have h2 := mul_mem h h
    have h3 := mul_mem h2 h
    have h4 := mul_mem h3 h
    simp [h, k, h2, h3, h4, mul_mem h k, mul_mem h2 k, mul_mem h3 k, mul_mem h4 k]

/-- the even permutations fixing the last point -/
def stab : Subgroup A5 where
  carrier := {a | a.1 4 = 4}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change a.1 (b.1 4) = 4
    rw [show b.1 4 = 4 from hb]; exact ha
  inv_mem' := by
    intro a ha
    change a.1⁻¹ 4 = 4
    exact Perm.inv_eq_iff_eq.mpr (Eq.symm ha)

lemma card12 : Nat.card stab = 12 := by
  have : Nat.card stab = Fintype.card {a : A5 // a.1 4 = 4} := by
    rw [← Nat.card_eq_fintype_card]; rfl
  rw [this]; decide

/-- grp.permutations.false-simple-means-no-proper-subgroups.witness -/
theorem simpleA5 :
    IsSimpleGroup A5 ∧ Nat.card A5 = 60 ∧
    Nat.card (Subgroup.closure {d}) = 2 ∧ Nat.card (Subgroup.closure {t}) = 3 ∧
    Nat.card (Subgroup.closure {d, d'}) = 4 ∧ Nat.card (Subgroup.closure {f}) = 5 ∧
    Nat.card (Subgroup.closure {t, u}) = 6 ∧ Nat.card (Subgroup.closure {f, w}) = 10 ∧
    Nat.card stab = 12 ∧
    (∀ H ∈ [Subgroup.closure {d}, Subgroup.closure {t}, Subgroup.closure {d, d'},
        Subgroup.closure {f}, Subgroup.closure {t, u}, Subgroup.closure {f, w}, stab], ¬ H.Normal) ∧
    (d * t * d⁻¹).1 = c[0, 3, 1] ∧ d * t * d⁻¹ ∉ Subgroup.closure {t} ∧
    ¬ (∀ (G : Type) [Group G] [IsSimpleGroup G], ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) := by
  have simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have c60 : Nat.card A5 = 60 := by rw [Nat.card_eq_fintype_card]; decide
  have proper : ∀ H : Subgroup A5, 1 < Nat.card H → Nat.card H < 60 → H ≠ ⊥ ∧ H ≠ ⊤ := by
    intro H h1 h2
    constructor
    · rintro rfl; rw [Subgroup.card_bot] at h1; omega
    · rintro rfl; rw [Subgroup.card_top, c60] at h2; omega
  have nn : ∀ H : Subgroup A5, 1 < Nat.card H → Nat.card H < 60 → ¬ H.Normal := by
    intro H h1 h2 hn
    obtain ⟨a, b⟩ := proper H h1 h2
    exact (hn.eq_bot_or_eq_top).elim a b
  have conj : d * t * d⁻¹ ∉ Subgroup.closure {t} := by
    intro h
    have hsub : Subgroup.closure ({t} : Set A5) ≤ Subgroup.closure {t} := le_rfl
    rw [← Subgroup.zpowers_eq_closure, mem_zpowers_iff_mem_range_orderOf] at h
    have o : orderOf t = 3 := orderOf_eq_prime (by decide) (by decide)
    rw [o] at h
    exact absurd h (by decide)
  refine ⟨simple, c60, card2, card3, card4, card5, card6, card10, card12, ?_, by decide, conj, ?_⟩
  · intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals apply nn
    all_goals simp only [card2, card3, card4, card5, card6, card10, card12]
    all_goals omega
  · intro h
    have := h A5 (Subgroup.closure {d})
    obtain ⟨a, b⟩ := proper _ (by rw [card2]; omega) (by rw [card2]; omega)
    exact this.elim a b

end Simple

section Onto

def V : Subgroup (Perm (Fin 4)) where
  carrier := {g | g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨
    g = swap 0 3 * swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> decide

lemma ontoThree : ∃ ψ : Perm (Fin 4) →* Perm (Fin 3), Function.Surjective ψ ∧ ψ.ker = V := by
  let T := {x : Perm (Fin 4) // x.cycleType = {2, 2}}
  let ρ : Perm (Fin 4) →* Perm T :=
    { toFun := fun g => (MulAut.conj g).toEquiv.subtypeEquiv (fun x => by
        change x.cycleType = {2, 2} ↔ (g * x * g⁻¹).cycleType = {2, 2}
        rw [cycleType_conj])
      map_one' := by
        apply Equiv.ext; intro x; apply Subtype.ext
        change 1 * x.1 * 1⁻¹ = x.1
        group
      map_mul' := by
        intro g h
        apply Equiv.ext; intro x; apply Subtype.ext
        change g * h * x.1 * (g * h)⁻¹ = g * (h * x.1 * h⁻¹) * g⁻¹
        group }
  have cT : Fintype.card T = 3 := by decide +kernel
  have key : ∀ g : Perm (Fin 4), (∀ x : T, g * x.1 * g⁻¹ = x.1) ↔
      (g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨ g = swap 0 3 * swap 1 2) := by
    decide +kernel
  have hker : ρ.ker = V := by
    ext g
    change ρ g = 1 ↔
      (g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨ g = swap 0 3 * swap 1 2)
    rw [← key]
    constructor
    · intro h x
      exact congrArg Subtype.val (Equiv.congr_fun h x)
    · intro h
      apply Equiv.ext; intro x; exact Subtype.ext (h x)
  have cV : Nat.card V = 4 := by
    have : Nat.card V = Fintype.card {g : Perm (Fin 4) // g = 1 ∨ g = swap 0 1 * swap 2 3 ∨
        g = swap 0 2 * swap 1 3 ∨ g = swap 0 3 * swap 1 2} := by
      rw [← Nat.card_eq_fintype_card]; rfl
    rw [this]; decide +kernel
  have surj : Function.Surjective ρ := by
    have h := Subgroup.card_mul_index ρ.ker
    rw [Subgroup.index_ker, hker, cV, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin 4),
      Fintype.card_fin, show Nat.factorial 4 = 24 from rfl] at h
    have c6 : Nat.card (Perm T) = 6 := by
      rw [Nat.card_perm, Nat.card_eq_fintype_card, cT]; rfl
    rw [← MonoidHom.range_eq_top]
    apply Subgroup.eq_top_of_card_eq
    omega
  let e : T ≃ Fin 3 := Fintype.equivFinOfCardEq cT
  refine ⟨e.permCongrHom.toMonoidHom.comp ρ, e.permCongrHom.surjective.comp surj, ?_⟩
  rw [← hker]
  exact MonoidHom.ker_mulEquiv_comp ρ e.permCongrHom

/-- grp.permutations.false-sn-maps-onto-s-n-minus-1.witness -/
theorem noOnto :
    (¬ ∃ φ : Perm (Fin 5) →* Perm (Fin 4), Function.Surjective φ) ∧
    (∀ φ : Perm (Fin 5) →* Perm (Fin 4), Function.Surjective φ → Nat.card φ.ker = 5) ∧
    (∀ σ : Perm (Fin 5), orderOf σ = 5 ↔ σ.cycleType = {5}) ∧
    Nat.card {σ : Perm (Fin 5) // σ.cycleType = {5}} = 24 ∧
    V.Normal ∧ Nat.card V = 4 ∧
    (∃ ψ : Perm (Fin 4) →* Perm (Fin 3), Function.Surjective ψ ∧ ψ.ker = V) ∧
    (∀ n : ℕ, 5 ≤ n → ∀ N : Subgroup (Perm (Fin n)),
      N.Normal ↔ N = ⊥ ∨ N = alternatingGroup (Fin n) ∨ N = ⊤) ∧
    (∀ n : ℕ, 5 ≤ n → ∀ (H : Type) [Group H] (φ : Perm (Fin n) →* H),
      Nat.card φ.range = n.factorial ∨ Nat.card φ.range = 2 ∨ Nat.card φ.range = 1) := by
  have images : ∀ n : ℕ, 5 ≤ n → ∀ (H : Type) [Group H] (φ : Perm (Fin n) →* H),
      Nat.card φ.range = n.factorial ∨ Nat.card φ.range = 2 ∨ Nat.card φ.range = 1 := by
    intro n hn H _ φ
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have card : Nat.card φ.range = φ.ker.index := (Subgroup.index_ker φ).symm
    rcases (Arche.Lessons.Permutations.SymmetricNormal.normalSubgroupsFromFive hn φ.ker).mp
      inferInstance with h | h | h
    · left
      rw [card, h, Subgroup.index_bot, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    · right; left
      rw [card, h, alternatingGroup.index_eq_two]
    · right; right
      rw [card, h, Subgroup.index_top]
  have ker5 : ∀ φ : Perm (Fin 5) →* Perm (Fin 4), Function.Surjective φ → Nat.card φ.ker = 5 := by
    intro φ hφ
    have h := Subgroup.card_mul_index φ.ker
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ, Subgroup.card_top] at h
    have a : Nat.card (Perm (Fin 4)) = 24 := by
      rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
    have b : Nat.card (Perm (Fin 5)) = 120 := by
      rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
    rw [a, b] at h
    omega
  refine ⟨?_, ker5, ?_, ?_, ?_, ?_, ontoThree, ?_, images⟩
  · rintro ⟨φ, hφ⟩
    have h := images 5 le_rfl _ φ
    rw [MonoidHom.range_eq_top.mpr hφ, Subgroup.card_top, Nat.card_perm,
      Nat.card_eq_fintype_card, Fintype.card_fin] at h
    revert h; decide
  · intro σ
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [orderOf_eq_prime_iff]
    revert σ; decide +kernel
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · constructor
    intro a ha g
    change a = 1 ∨ a = swap 0 1 * swap 2 3 ∨ a = swap 0 2 * swap 1 3 ∨ a = swap 0 3 * swap 1 2 at ha
    change g * a * g⁻¹ = 1 ∨ g * a * g⁻¹ = swap 0 1 * swap 2 3 ∨
      g * a * g⁻¹ = swap 0 2 * swap 1 3 ∨ g * a * g⁻¹ = swap 0 3 * swap 1 2
    rcases ha with rfl | rfl | rfl | rfl <;> revert g <;> decide +kernel
  · have : Nat.card V = Fintype.card {g : Perm (Fin 4) // g = 1 ∨ g = swap 0 1 * swap 2 3 ∨
        g = swap 0 2 * swap 1 3 ∨ g = swap 0 3 * swap 1 2} := by
      rw [← Nat.card_eq_fintype_card]; rfl
    rw [this]; decide +kernel
  · exact fun n hn N => Arche.Lessons.Permutations.SymmetricNormal.normalSubgroupsFromFive hn N

end Onto

section Inverse

open Arche.Lessons.Astra.PermutationsClassSplitting1.Inverse
open Arche.Lessons.CertFour.PermSmall.Shared (DistinctOdd)

def x5 : A5 := f

/-- grp.permutations.false-split-means-not-conjugate-to-inverse.witness -/
theorem splitInverse :
    x5.1 = c[0, 1, 2, 3, 4] ∧
    (IsConj x5.1 (x5 ^ 2).1 ∧ ¬ IsConj x5 (x5 ^ 2)) ∧
    (w.1 = swap 1 4 * swap 2 3 ∧ sign w.1 = 1 ∧ w * x5 * w⁻¹ = x5⁻¹ ∧ IsConj x5 x5⁻¹) ∧
    (∀ (n : ℕ) (σ : Perm (Fin n)), σ.IsCycle → Odd σ.supportFinset.card →
      ∃ r : Perm (Fin n), r.supportFinset ⊆ σ.supportFinset ∧ σ⁻¹ = r * σ * r⁻¹ ∧
        sign r = (-1) ^ ((σ.supportFinset.card - 1) / 2)) ∧
    ((-1 : ℤˣ) ^ ((3 - 1) / 2) = -1 ∧ (-1 : ℤˣ) ^ ((5 - 1) / 2) = 1) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ x : alternatingGroup (Fin n), DistinctOdd n x.1.cycleType →
      (IsConj x x⁻¹ ↔ Even (x.1.cycleType.countP (fun k => k % 4 = 3)))) ∧
    ¬ (∀ (n : ℕ) (x : alternatingGroup (Fin n)),
      (∃ y : alternatingGroup (Fin n), IsConj x.1 y.1 ∧ ¬ IsConj x y) → ¬ IsConj x x⁻¹) := by
  have a : IsConj x5.1 (x5 ^ 2).1 := by rw [isConj_iff]; decide +kernel
  have b : ¬ IsConj x5 (x5 ^ 2) := by rw [isConj_iff]; decide +kernel
  have e : w * x5 * w⁻¹ = x5⁻¹ := by decide
  have c : IsConj x5 x5⁻¹ := isConj_iff.mpr ⟨w, e⟩
  refine ⟨by decide, ⟨a, b⟩, ⟨by decide, by decide, e, c⟩, ?_, ⟨by decide, by decide⟩, ?_, ?_⟩
  · intro n σ hc ho
    obtain ⟨r, h1, h2, h3⟩ := one_cycle σ hc ho
    refine ⟨r, h1, h2, h3.trans ?_⟩
    rw [hc.cycleType]
    unfold threes
    rw [show ({σ.supportFinset.card} : Multiset ℕ) = σ.supportFinset.card ::ₘ 0 from rfl,
      Multiset.countP_cons, Multiset.countP_zero, zero_add]
    obtain ⟨k, hk⟩ := ho
    split
    · rw [pow_one]
      exact ((show Odd ((σ.supportFinset.card - 1) / 2) from
        ⟨σ.supportFinset.card / 4, by omega⟩).neg_one_pow).symm
    · rw [pow_zero]
      exact ((show Even ((σ.supportFinset.card - 1) / 2) from
        ⟨σ.supportFinset.card / 4, by omega⟩).neg_one_pow).symm
  · intro n _ x h
    exact (criterion x).2 h
  · intro H
    exact H 5 x5 ⟨x5 ^ 2, a, b⟩ c

end Inverse

section Splits

def Splits {n : ℕ} (x : alternatingGroup (Fin n)) : Prop :=
  ∃ y : alternatingGroup (Fin n), IsConj x.1 y.1 ∧ ¬ IsConj x y

lemma not_splits {n : ℕ} (x : alternatingGroup (Fin n)) (o : Perm (Fin n)) (ho : sign o = -1)
    (hc : Commute o x.1) : ¬ Splits x := by
  rintro ⟨y, h, ny⟩
  apply ny
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  rw [isConj_iff]
  rcases Int.units_eq_one_or (sign g) with s | s
  · exact ⟨⟨g, mem_alternatingGroup.mpr s⟩, Subtype.ext hg⟩
  · refine ⟨⟨g * o, mem_alternatingGroup.mpr (by rw [map_mul, s, ho]; rfl)⟩, Subtype.ext ?_⟩
    change g * o * x.1 * (g * o)⁻¹ = y.1
    rw [← hg, mul_inv_rev, mul_assoc g o, hc.eq]
    group

variable {α : Type*} [DecidableEq α] [Fintype α]

def pairs (a b : ℕ → α) : ℕ → Perm α
  | 0 => 1
  | n + 1 => pairs a b n * swap (a n) (b n)

lemma pairs_spec (a b : ℕ → α) (k : ℕ) (ha : ∀ i < k, ∀ j < k, a i = a j → i = j)
    (hb : ∀ i < k, ∀ j < k, b i = b j → i = j) (hab : ∀ i < k, ∀ j < k, a i ≠ b j) :
    ∀ n ≤ k, (∀ i < k, pairs a b n (a i) = if i < n then b i else a i) ∧
      (∀ i < k, pairs a b n (b i) = if i < n then a i else b i) ∧
      (∀ z, (∀ i < k, z ≠ a i) → (∀ i < k, z ≠ b i) → pairs a b n z = z) ∧
      sign (pairs a b n) = (-1) ^ n := by
  intro n
  induction n with
  | zero => intro _; simp [pairs]
  | succ n ih =>
    intro hn
    have nk : n < k := by omega
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      change pairs a b n (swap (a n) (b n) (a i)) = _
      by_cases e : i = n
      · subst e
        rw [swap_apply_left, h2 i hi]; simp
      · rw [swap_apply_of_ne_of_ne (fun h => e (ha i hi n nk h)) (hab i hi n nk), h1 i hi]
        by_cases l : i < n
        · rw [ite_eq_left l, ite_eq_left (by omega)]
        · rw [ite_eq_right l, ite_eq_right (by omega)]
    · intro i hi
      change pairs a b n (swap (a n) (b n) (b i)) = _
      by_cases e : i = n
      · subst e
        rw [swap_apply_right, h1 i hi]; simp
      · rw [swap_apply_of_ne_of_ne (fun h => hab n nk i hi h.symm) (fun h => e (hb i hi n nk h)),
          h2 i hi]
        by_cases l : i < n
        · rw [ite_eq_left l, ite_eq_left (by omega)]
        · rw [ite_eq_right l, ite_eq_right (by omega)]
    · intro z za zb
      change pairs a b n (swap (a n) (b n) z) = _
      rw [swap_apply_of_ne_of_ne (za n nk) (zb n nk), h3 z za zb]
    · rw [pairs, map_mul, h4, sign_swap (hab n nk n nk), pow_succ]

/-- Two cycles (fixed points included) of one odd length are exchanged by an odd permutation that
commutes with `x`. -/
lemma swap_cycles (x : Perm α) (p q : α) (k : ℕ) (hp : Function.minimalPeriod x p = k)
    (hq : Function.minimalPeriod x q = k) (hk : Odd k) (hpq : ¬ x.SameCycle p q) :
    ∃ o : Perm α, sign o = -1 ∧ Commute o x ∧
      ∀ i < k, o ((x ^ i) p) = (x ^ i) q ∧ o ((x ^ i) q) = (x ^ i) p := by
  set a : ℕ → α := fun i => (x ^ i) p with adef
  set b : ℕ → α := fun i => (x ^ i) q with bdef
  have kpos : 0 < k := hk.pos
  have inj : ∀ r : α, Function.minimalPeriod x r = k →
      ∀ i < k, ∀ j < k, (x ^ i) r = (x ^ j) r → i = j := by
    intro r hr i hi j hj h
    rw [coe_pow, coe_pow] at h
    exact Function.iterate_injOn_Iio_minimalPeriod (f := x) (x := r)
      (by simpa [hr] using hi) (by simpa [hr] using hj) h
  have per : ∀ r : α, Function.minimalPeriod x r = k → (x ^ k) r = r := by
    intro r hr
    rw [coe_pow, ← hr]
    exact Function.iterate_minimalPeriod
  have ha : ∀ i < k, ∀ j < k, a i = a j → i = j := inj p hp
  have hb : ∀ i < k, ∀ j < k, b i = b j → i = j := inj q hq
  have hab : ∀ i < k, ∀ j < k, a i ≠ b j := by
    intro i _ j _ h
    apply hpq
    have h1 : x.SameCycle p (a i) := sameCycle_pow_right.mpr (SameCycle.refl x p)
    have h2 : x.SameCycle q (b j) := sameCycle_pow_right.mpr (SameCycle.refl x q)
    rw [h] at h1
    exact h1.trans h2.symm
  obtain ⟨s1, s2, s3, s4⟩ := pairs_spec a b k ha hb hab k le_rfl
  have next : ∀ r : α, (x ^ k) r = r → ∀ i < k, ∃ j < k,
      x ((x ^ i) r) = (x ^ j) r ∧ j = if i + 1 < k then i + 1 else 0 := by
    intro r hr i hi
    have e : x ((x ^ i) r) = (x ^ (i + 1)) r := by rw [pow_succ']; rfl
    by_cases h : i + 1 < k
    · exact ⟨i + 1, h, e, (ite_eq_left h).symm⟩
    · refine ⟨0, kpos, ?_, (ite_eq_right h).symm⟩
      rw [e, show i + 1 = k by omega, hr]
      rfl
  refine ⟨pairs a b k, ?_, ?_, ?_⟩
  · rw [s4, hk.neg_one_pow]
  · change pairs a b k * x = x * pairs a b k
    apply Perm.ext
    intro z
    simp only [Perm.mul_apply]
    by_cases za : ∃ i < k, z = a i
    · obtain ⟨i, hi, rfl⟩ := za
      obtain ⟨j, hj, e, ej⟩ := next p (per p hp) i hi
      obtain ⟨j', _, e', ej'⟩ := next q (per q hq) i hi
      have : j = j' := ej.trans ej'.symm
      subst this
      rw [show x (a i) = a j from e, s1 j hj, s1 i hi, ite_eq_left hj, ite_eq_left hi]
      exact e'.symm
    by_cases zb : ∃ i < k, z = b i
    · obtain ⟨i, hi, rfl⟩ := zb
      obtain ⟨j, hj, e, ej⟩ := next q (per q hq) i hi
      obtain ⟨j', _, e', ej'⟩ := next p (per p hp) i hi
      have : j = j' := ej.trans ej'.symm
      subst this
      rw [show x (b i) = b j from e, s2 j hj, s2 i hi, ite_eq_left hj, ite_eq_left hi]
      exact e'.symm
    push Not at za zb
    have back : ∀ r : α, (x ^ k) r = r → (∀ i < k, z ≠ (x ^ i) r) → ∀ i < k, x z ≠ (x ^ i) r := by
      intro r hr h i hi e
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        apply h (k - 1) (by omega)
        apply x.injective
        have : x ((x ^ (k - 1)) r) = (x ^ k) r := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          rfl
        rw [e, this, hr]
        rfl
      · apply h (i - 1) (by omega)
        apply x.injective
        rw [e]
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
        rfl
    rw [s3 z za zb, s3 (x z) (back p (per p hp) za) (back q (per q hq) zb)]
  · intro i hi
    exact ⟨(s1 i hi).trans (ite_eq_left hi), (s2 i hi).trans (ite_eq_left hi)⟩

def y5 : A5 := t
def y6 : alternatingGroup (Fin 6) :=
  ⟨swap 0 1 * swap 1 2 * (swap 3 4 * swap 4 5), mem_alternatingGroup.mpr (by decide)⟩

/-- grp.permutations.false-splits-iff-all-cycles-odd.witness -/
theorem splitsOdd :
    (∀ n : ℕ, 2 ≤ n → (∀ m ∈ (1 : Perm (Fin n)).partition.parts, m = 1) ∧
      {z : alternatingGroup (Fin n) | IsConj 1 z} = {1} ∧
      ¬ Splits (1 : alternatingGroup (Fin n))) ∧
    (y5.1 = c[0, 1, 2] ∧ y5.1.partition.parts = {3, 1, 1} ∧
      {z : A5 | IsConj y5 z} = {z : A5 | z.1.cycleType = {3}} ∧
      {z : A5 | z.1.cycleType = {3}}.ncard = 20 ∧
      sign (swap (3 : Fin 5) 4) = -1 ∧ Commute (swap 3 4) y5.1 ∧ ¬ Splits y5) ∧
    (y6.1.partition.parts = {3, 3} ∧
      sign (swap (0 : Fin 6) 3 * swap 1 4 * swap 2 5) = -1 ∧
      Commute (swap 0 3 * swap 1 4 * swap 2 5) y6.1 ∧ ¬ Splits y6) ∧
    (∀ (n : ℕ) (x : Perm (Fin n)) (p q : Fin n) (k : ℕ), Function.minimalPeriod x p = k →
      Function.minimalPeriod x q = k → Odd k → ¬ x.SameCycle p q →
      ∃ o : Perm (Fin n), sign o = -1 ∧ Commute o x ∧
        ∀ i < k, o ((x ^ i) p) = (x ^ i) q ∧ o ((x ^ i) q) = (x ^ i) p) ∧
    ¬ (∀ (n : ℕ) (x : alternatingGroup (Fin n)),
      Splits x ↔ ∀ m ∈ x.1.partition.parts, Odd m) := by
  have one : ∀ n : ℕ, ∀ m ∈ (1 : Perm (Fin n)).partition.parts, m = 1 := by
    intro n m hm
    rw [parts_partition, cycleType_one, zero_add] at hm
    exact Multiset.eq_of_mem_replicate hm
  have ns1 : ∀ n : ℕ, 2 ≤ n → ¬ Splits (1 : alternatingGroup (Fin n)) := by
    intro n _
    rintro ⟨y, h, ny⟩
    apply ny
    have : y = 1 := Subtype.ext (isConj_one_right.mp h)
    rw [this]
  have o5 : sign (swap (3 : Fin 5) 4) = -1 := by decide
  have c5 : Commute (swap 3 4) y5.1 := by unfold Commute SemiconjBy; decide
  have o6 : sign (swap (0 : Fin 6) 3 * swap 1 4 * swap 2 5) = -1 := by decide
  have c6 : Commute (swap 0 3 * swap 1 4 * swap 2 5) y6.1 := by
    unfold Commute SemiconjBy; decide +kernel
  have cl : {z : A5 | IsConj y5 z} = {z : A5 | z.1.cycleType = {3}} := by
    ext z
    change IsConj y5 z ↔ z.1.cycleType = {3}
    rw [isConj_iff]
    revert z; decide +kernel
  have n20 : {z : A5 | z.1.cycleType = {3}}.ncard = 20 := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card {z : A5 // z.1.cycleType = {3}} = 20
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have p5 : y5.1.partition.parts = {3, 1, 1} := by
    have a : y5.1.cycleType = {3} := by decide +kernel
    have b : y5.1.supportFinset.card = 3 := by decide +kernel
    rw [parts_partition, a, b]; rfl
  have p6 : y6.1.partition.parts = {3, 3} := by
    have a : y6.1.cycleType = {3, 3} := by decide +kernel
    have b : y6.1.supportFinset.card = 6 := by decide +kernel
    rw [parts_partition, a, b]; rfl
  refine ⟨?_, ⟨by decide, p5, cl, n20, o5, c5, not_splits y5 _ o5 c5⟩,
    ⟨p6, o6, c6, not_splits y6 _ o6 c6⟩,
    fun n x p q k h1 h2 h3 h4 => swap_cycles x p q k h1 h2 h3 h4, ?_⟩
  · intro n hn
    refine ⟨one n, ?_, ns1 n hn⟩
    ext z
    change IsConj 1 z ↔ z = 1
    exact isConj_one_right
  · intro H
    exact ns1 2 le_rfl ((H 2 1).mpr (fun m hm => by
      rw [one 2 m hm]; exact odd_one))

end Splits

section Transitive

open MulAction Pointwise

def r : Perm (Fin 4) := swap 0 1 * swap 1 2 * swap 2 3
def s : Perm (Fin 4) := swap 1 3

lemma trans_of_mem (G : Subgroup (Perm (Fin 4))) (h : r ∈ G) : IsPretransitive G (Fin 4) := by
  have key : ∀ a b : Fin 4, ∃ i : Fin 4, (r ^ (i : ℕ)) a = b := by decide
  constructor
  intro a b
  obtain ⟨i, hi⟩ := key a b
  exact ⟨⟨r ^ (i : ℕ), pow_mem h _⟩, hi⟩

/-- grp.permutations.false-transitive-is-primitive.witness -/
theorem transPrim :
    r = c[0, 1, 2, 3] ∧
    IsPretransitive (Subgroup.zpowers r) (Fin 4) ∧
    {B : Set (Fin 4) | ∃ g : Subgroup.zpowers r, B = g • ({0, 2} : Set (Fin 4))} =
      {{0, 2}, {1, 3}} ∧
    IsBlock (Subgroup.zpowers r) ({0, 2} : Set (Fin 4)) ∧
    ({0, 2} : Set (Fin 4)).ncard = 2 ∧
    ¬ IsPreprimitive (Subgroup.zpowers r) (Fin 4) ∧
    ¬ (∀ (n : ℕ) (G : Subgroup (Perm (Fin n))), IsPretransitive G (Fin n) →
      IsPreprimitive G (Fin n)) := by
  have tr := trans_of_mem _ (Subgroup.mem_zpowers r)
  have o : orderOf r = 4 := by
    have h : orderOf r = 2 ^ (1 + 1) := orderOf_eq_prime_pow (by decide) (by decide)
    simpa using h
  have img : ∀ g : Subgroup.zpowers r, g • ({0, 2} : Set (Fin 4)) = {0, 2} ∨
      g • ({0, 2} : Set (Fin 4)) = {1, 3} := by
    rintro ⟨g, hg⟩
    rw [mem_zpowers_iff_mem_range_orderOf, o] at hg
    have e : (⟨g, ‹g ∈ Finset.image (r ^ ·) (Finset.range 4)› |> fun h => by
        rw [mem_zpowers_iff_mem_range_orderOf, o]; exact h⟩ : Subgroup.zpowers r) •
        ({0, 2} : Set (Fin 4)) = {g 0, g 2} := by
      rw [Set.smul_set_insert, Set.smul_set_singleton]; rfl
    rw [e]
    have key : ∀ g ∈ Finset.image (r ^ ·) (Finset.range 4),
        (g 0 = 0 ∧ g 2 = 2) ∨ (g 0 = 2 ∧ g 2 = 0) ∨ (g 0 = 1 ∧ g 2 = 3) ∨
          (g 0 = 3 ∧ g 2 = 1) := by decide
    rcases key g hg with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    · exact Or.inl rfl
    · exact Or.inl (Set.pair_comm _ _)
    · exact Or.inr rfl
    · exact Or.inr (Set.pair_comm _ _)
  have blk : IsBlock (Subgroup.zpowers r) ({0, 2} : Set (Fin 4)) := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro g
    rcases img g with h | h
    · exact Or.inl h
    · right
      rw [h, Set.disjoint_left]
      intro z hz hz'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz'
      revert hz hz'; revert z; decide
  have two : ({0, 2} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide)
  have np : ¬ IsPreprimitive (Subgroup.zpowers r) (Fin 4) := by
    intro h
    rcases h.isTrivialBlock_of_isBlock blk with h1 | h1
    · exact absurd (h1 (Set.mem_insert 0 {2}) (Set.mem_insert_of_mem 0 rfl)) (by decide)
    · have : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := h1 ▸ Set.mem_univ _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      revert this; decide
  refine ⟨by decide, tr, ?_, blk, two, np, fun H => np (H 4 _ tr)⟩
  ext B
  constructor
  · rintro ⟨g, rfl⟩
    exact img g
  · rintro (rfl | rfl)
    · exact ⟨1, (one_smul _ _).symm⟩
    · refine ⟨⟨r, Subgroup.mem_zpowers r⟩, ?_⟩
      rw [Set.smul_set_insert, Set.smul_set_singleton]
      change ({1, 3} : Set (Fin 4)) = {r 0, r 2}
      rw [show r 0 = 1 by decide, show r 2 = 3 by decide]

def words : Finset (Perm (Fin 4)) :=
  (Finset.range 4).image (r ^ ·) ∪ (Finset.range 4).image (r ^ · * s)

/-- grp.permutations.false-transitive-with-a-transposition-is-sn.witness -/
theorem transTransposition :
    r = c[0, 1, 2, 3] ∧ s = swap 1 3 ∧ s.IsSwap ∧ s ∈ Subgroup.closure {r, s} ∧
    IsPretransitive (Subgroup.closure {r, s}) (Fin 4) ∧
    s * r * s = r⁻¹ ∧ s ^ 2 = 1 ∧
    (∀ g ∈ Subgroup.closure {r, s}, ∃ i < 4, g = r ^ i ∨ g = r ^ i * s) ∧
    Nat.card (Subgroup.closure {r, s}) ≤ 8 ∧ Nat.card (Perm (Fin 4)) = 24 ∧
    Subgroup.closure {r, s} ≠ ⊤ ∧
    ¬ (∀ (n : ℕ) (G : Subgroup (Perm (Fin n))), IsPretransitive G (Fin n) →
      (∃ τ ∈ G, τ.IsSwap) → G = ⊤) := by
  have hr : r ∈ Subgroup.closure ({r, s} : Set (Perm (Fin 4))) :=
    Subgroup.subset_closure (by simp)
  have hs : s ∈ Subgroup.closure ({r, s} : Set (Perm (Fin 4))) :=
    Subgroup.subset_closure (by simp)
  have sw : s.IsSwap := ⟨1, 3, by decide, rfl⟩
  have tr := trans_of_mem _ hr
  have mul : ∀ a ∈ words, ∀ b ∈ words, a * b ∈ words := by decide +kernel
  have mem : ∀ g ∈ Subgroup.closure ({r, s} : Set (Perm (Fin 4))), g ∈ words := by
    intro g hg
    induction hg using Subgroup.closure_induction_right with
    | one => decide
    | mul_right a _ b hb ih =>
      refine mul a ih b ?_
      rcases hb with rfl | rfl <;> decide
    | mul_inv_cancel a _ b hb ih =>
      refine mul a ih _ ?_
      rcases hb with rfl | rfl <;> decide
  have le8 : Nat.card (Subgroup.closure ({r, s} : Set (Perm (Fin 4)))) ≤ 8 := by
    have h : (Subgroup.closure ({r, s} : Set (Perm (Fin 4))) : Set (Perm (Fin 4))) ⊆ words :=
      fun g hg => mem g hg
    have := Set.ncard_le_ncard h (words.finite_toSet)
    rw [Set.ncard_coe_finset] at this
    exact this.trans (show words.card ≤ 8 by decide)
  have c24 : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have ne : Subgroup.closure ({r, s} : Set (Perm (Fin 4))) ≠ ⊤ := by
    intro h
    rw [h, Subgroup.card_top, c24] at le8
    omega
  refine ⟨by decide, rfl, sw, hs, tr, by decide, by decide, ?_, le8, c24, ne, ?_⟩
  · intro g hg
    have h := mem g hg
    simp only [words, Finset.mem_union, Finset.mem_image, Finset.mem_range] at h
    rcases h with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · exact ⟨i, hi, Or.inl e.symm⟩
    · exact ⟨i, hi, Or.inr e.symm⟩
  · intro H
    exact ne (H 4 _ tr ⟨s, hs, sw⟩)

end Transitive

end Arche.Lessons.Sol.L3.B25
