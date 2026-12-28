import Mathlib

/-!
Certificates for the worked solutions of the exercises
`x.grp.order.sets-families-multisets.05` to `.12`.
-/

namespace Arche.Lessons.Sol.L2.B29

open scoped Pointwise

/-- `x.grp.order.sets-families-multisets.05.solution` -/
theorem preimage_image_kernel {G K : Type*} [Group G] [Group K] (f : G →* K) (H : Subgroup G) :
    (f ⁻¹' (f '' (H : Set G)) = (H : Set G) * (f.ker : Set G)) ∧
    (f ⁻¹' (f '' (H : Set G)) = (H : Set G) ↔ f.ker ≤ H) ∧
    (∀ L : Subgroup K, f '' (f ⁻¹' (L : Set K)) = (L : Set K) ∩ Set.range f) := by
  have a : f ⁻¹' (f '' (H : Set G)) = (H : Set G) * (f.ker : Set G) := by
    ext g
    constructor
    · rintro ⟨h, hh, e⟩
      refine Set.mem_mul.2 ⟨h, hh, h⁻¹ * g, ?_, by group⟩
      simp [MonoidHom.mem_ker, e]
    · intro hg
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.1 hg
      refine ⟨h, hh, ?_⟩
      rw [map_mul, MonoidHom.mem_ker.1 hk, mul_one]
  refine ⟨a, ?_, fun L => Set.image_preimage_eq_inter_range⟩
  rw [a]
  constructor
  · intro e k hk
    have : k ∈ (H : Set G) * (f.ker : Set G) :=
      Set.mem_mul.2 ⟨1, H.one_mem, k, hk, one_mul k⟩
    rwa [e] at this
  · intro le
    ext g
    constructor
    · intro hg
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.1 hg
      exact H.mul_mem hh (le hk)
    · intro hg
      exact Set.mem_mul.2 ⟨g, hg, 1, f.ker.one_mem, mul_one g⟩

/-! ### Counting maps and relations -/

section Relations

variable (α : Type*)

theorem card_all [Finite α] : Nat.card (α → α → Prop) = 2 ^ (Nat.card α ^ 2) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  simp [Nat.card_eq_fintype_card, ← pow_mul, sq]

theorem card_reflexive [Finite α] :
    Nat.card {r : α → α → Prop // ∀ a, r a a} = 2 ^ (Nat.card α ^ 2 - Nat.card α) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  let e : {r : α → α → Prop // ∀ a, r a a} ≃ ({p : α × α // p.1 ≠ p.2} → Prop) :=
    { toFun := fun r p => r.1 p.1.1 p.1.2
      invFun := fun s => ⟨fun a b => if h : a = b then True else s ⟨(a, b), h⟩,
        fun a => by simp⟩
      left_inv := fun r => by
        apply Subtype.ext
        funext a b
        by_cases h : a = b
        · subst h; simp [r.2 a]
        · simp [h]
      right_inv := fun s => by
        funext ⟨⟨a, b⟩, h⟩
        have h' : a ≠ b := h
        simp [h'] }
  have hc : Fintype.card {p : α × α // p.1 ≠ p.2}
      = Fintype.card α ^ 2 - Fintype.card α := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun p : α × α => p.1 ≠ p.2) = Finset.univ.offDiag := by
      ext p; simp
    rw [this, Finset.offDiag_card, Finset.card_univ, sq]
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prop, hc]

theorem card_symmetric_sym2 [Finite α] :
    Nat.card {r : α → α → Prop // ∀ a b, r a b → r b a} = 2 ^ ((Nat.card α + 1).choose 2) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  let e : {r : α → α → Prop // ∀ a b, r a b → r b a} ≃ (Sym2 α → Prop) :=
    { toFun := fun r => Sym2.lift ⟨r.1, fun a b => propext ⟨r.2 a b, r.2 b a⟩⟩
      invFun := fun s => ⟨fun a b => s s(a, b), fun a b h => by
          change s s(b, a)
          rw [Sym2.eq_swap]; exact h⟩
      left_inv := fun r => by
        apply Subtype.ext
        funext a b
        rfl
      right_inv := fun s => by
        funext z
        induction z using Sym2.ind
        rfl }
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prop, Sym2.card]

theorem card_both_sym2 [Finite α] :
    Nat.card {r : α → α → Prop // (∀ a, r a a) ∧ ∀ a b, r a b → r b a}
      = 2 ^ ((Nat.card α).choose 2) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  let e : {r : α → α → Prop // (∀ a, r a a) ∧ ∀ a b, r a b → r b a} ≃
      ({z : Sym2 α // ¬ z.IsDiag} → Prop) :=
    { toFun := fun r z => Sym2.lift ⟨r.1, fun a b => propext ⟨r.2.2 a b, r.2.2 b a⟩⟩ z.1
      invFun := fun s => ⟨fun a b => if h : a = b then True else s ⟨s(a, b), by simpa using h⟩, by
        refine ⟨fun a => by simp, fun a b h => ?_⟩
        by_cases hab : a = b
        · subst hab; exact h
        · have hba : b ≠ a := Ne.symm hab
          simp only [dite_eq_right hab] at h
          simp only [dite_eq_right hba]
          have : (⟨s(b, a), by simpa using hba⟩ : {z : Sym2 α // ¬ z.IsDiag})
              = ⟨s(a, b), by simpa using hab⟩ := Subtype.ext Sym2.eq_swap
          rw [this]; exact h⟩
      left_inv := fun r => by
        apply Subtype.ext
        funext a b
        by_cases h : a = b
        · subst h; simp [r.2.1 a]
        · simp [h]
      right_inv := fun s => by
        funext ⟨z, hz⟩
        induction z using Sym2.ind with
        | _ a b =>
          have h : a ≠ b := by simpa using hz
          simp [h] }
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prop,
    Sym2.card_subtype_not_diag]

theorem card_antisymmetric_aux [Fintype α] [LinearOrder α] :
    Nat.card {r : α → α → Prop // ∀ a b, r a b → r b a → a = b}
      = 2 ^ Fintype.card α * 3 ^ ((Fintype.card α).choose 2) := by
  classical
  let T := {q : Prop × Prop // ¬ (q.1 ∧ q.2)}
  let P := {p : α × α // p.1 < p.2}
  have hT : Fintype.card T = 3 := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun q : Prop × Prop => ¬ (q.1 ∧ q.2))
        = {(False, False), (True, False), (False, True)} := by
      ext ⟨x, y⟩
      by_cases hx : x <;> by_cases hy : y <;> simp [hx, hy]
    rw [this]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp
  have hP : Fintype.card P = (Fintype.card α).choose 2 := by
    rw [← Sym2.card_subtype_not_diag (α := α)]
    refine Fintype.card_of_bijective
      (f := fun p : P => (⟨s(p.1.1, p.1.2), by simpa using ne_of_lt p.2⟩ :
        {z : Sym2 α // ¬ z.IsDiag})) ⟨?_, ?_⟩
    · rintro ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, h'⟩ e
      have e' := congrArg Subtype.val e
      simp only [Sym2.eq_iff] at e'
      rcases e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (lt_trans h h') (lt_irrefl _)
    · rintro ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ a b =>
        have h : a ≠ b := by simpa using hz
        rcases lt_or_gt_of_ne h with h | h
        · exact ⟨⟨(a, b), h⟩, rfl⟩
        · exact ⟨⟨(b, a), h⟩, Subtype.ext Sym2.eq_swap⟩
  let e : {r : α → α → Prop // ∀ a b, r a b → r b a → a = b} ≃ (α → Prop) × (P → T) :=
    { toFun := fun r => (fun a => r.1 a a, fun p => ⟨(r.1 p.1.1 p.1.2, r.1 p.1.2 p.1.1),
        fun h => (ne_of_lt p.2) (r.2 _ _ h.1 h.2)⟩)
      invFun := fun s => ⟨fun a b => if h : a < b then (s.2 ⟨(a, b), h⟩).1.1
          else if h' : b < a then (s.2 ⟨(b, a), h'⟩).1.2 else s.1 a, by
        intro a b h1 h2
        rcases lt_trichotomy a b with h | h | h
        · have n : ¬ b < a := not_lt_of_gt h
          simp only [dite_eq_left h] at h1
          simp only [dite_eq_right n, dite_eq_left h] at h2
          exact ((s.2 ⟨(a, b), h⟩).2 ⟨h1, h2⟩).elim
        · exact h
        · have n : ¬ a < b := not_lt_of_gt h
          simp only [dite_eq_right n, dite_eq_left h] at h1
          simp only [dite_eq_left h] at h2
          exact ((s.2 ⟨(b, a), h⟩).2 ⟨h2, h1⟩).elim⟩
      left_inv := fun r => by
        apply Subtype.ext
        funext a b
        rcases lt_trichotomy a b with h | h | h
        · simp [h]
        · subst h; simp
        · have n : ¬ a < b := not_lt_of_gt h
          simp [h, n]
      right_inv := fun s => by
        refine Prod.ext ?_ ?_
        · funext a; simp
        · funext ⟨⟨a, b⟩, h⟩
          have h' : a < b := h
          have n : ¬ b < a := not_lt_of_gt h'
          apply Subtype.ext
          simp [h', n] }
  rw [Nat.card_congr e, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prop, hT, hP]

theorem card_antisymmetric [Finite α] :
    Nat.card {r : α → α → Prop // ∀ a b, r a b → r b a → a = b}
      = 2 ^ Nat.card α * 3 ^ ((Nat.card α).choose 2) := by
  have : Fintype α := Fintype.ofFinite α
  let : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  rw [Nat.card_eq_fintype_card (α := α)]
  exact card_antisymmetric_aux α

end Relations

/-- `x.grp.order.sets-families-multisets.06.solution` -/
theorem count_maps_and_relations :
    (Fintype.card (Fin 3 → Fin 4) = 64 ∧
      Fintype.card {f : Fin 3 → Fin 4 // Function.Injective f} = 24 ∧
      Fintype.card {f : Fin 3 → Fin 4 // Function.Bijective f} = 0) ∧
    (Fintype.card (Fin 4 → Fin 3) = 81 ∧
      Fintype.card {f : Fin 4 → Fin 3 // Function.Surjective f} = 36 ∧
      (∀ x : Fin 3, Fintype.card {f : Fin 4 → Fin 3 // ∀ a, f a ≠ x} = 16) ∧
      (∀ x y : Fin 3, x ≠ y →
        Fintype.card {f : Fin 4 → Fin 3 // (∀ a, f a ≠ x) ∧ ∀ a, f a ≠ y} = 1) ∧
      Fintype.card {f : Fin 4 → Fin 3 // ∃ x, ∀ a, f a ≠ x} = 45 ∧
      (∀ f : Fin 4 → Fin 3, Function.Surjective f →
        (Finset.univ.val.map fun y => (Finset.univ.filter fun a => f a = y).card)
          = ({2, 1, 1} : Multiset ℕ))) ∧
    (∀ (S : Type*) [Finite S] (n : ℕ), Nat.card S = n →
      Nat.card (S → S → Prop) = 2 ^ (n ^ 2) ∧
      Nat.card {r : S → S → Prop // ∀ a, r a a} = 2 ^ (n ^ 2 - n) ∧
      (∃ k, 2 * k = n * (n + 1) ∧
        Nat.card {r : S → S → Prop // ∀ a b, r a b → r b a} = 2 ^ k) ∧
      (∃ k, 2 * k = n * (n - 1) ∧
        Nat.card {r : S → S → Prop // (∀ a, r a a) ∧ ∀ a b, r a b → r b a} = 2 ^ k ∧
        Nat.card {r : S → S → Prop // ∀ a b, r a b → r b a → a = b} = 2 ^ n * 3 ^ k)) ∧
    (∀ (S : Type*) [Finite S], Nat.card S = 3 →
      Nat.card (S → S → Prop) = 512 ∧
      Nat.card {r : S → S → Prop // ∀ a, r a a} = 64 ∧
      Nat.card {r : S → S → Prop // ∀ a b, r a b → r b a} = 64 ∧
      Nat.card {r : S → S → Prop // (∀ a, r a a) ∧ ∀ a b, r a b → r b a} = 8 ∧
      Nat.card {r : S → S → Prop // ∀ a b, r a b → r b a → a = b} = 216) := by
  have two : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := by
    intro m
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  refine ⟨⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro S _ n hn
    subst hn
    refine ⟨card_all S, card_reflexive S, ⟨_, ?_, card_symmetric_sym2 S⟩,
      ⟨_, two _, card_both_sym2 S, card_antisymmetric S⟩⟩
    rw [two, Nat.add_sub_cancel, mul_comm]
  · intro S _ h
    rw [card_all, card_reflexive, card_symmetric_sym2, card_both_sym2, card_antisymmetric, h]
    decide

/-! ### Multisets and cycle types -/

open Equiv Equiv.Perm Nat

theorem parts_eq_iff (σ : Perm (Fin 5)) (m c : Multiset ℕ) (k : ℕ)
    (hm : m = c + Multiset.replicate k 1) (hc : ∀ a ∈ c, 2 ≤ a) (hs : c.sum + k = 5) :
    σ.partition.parts = m ↔ σ.cycleType = c := by
  have h2 : ∀ a ∈ σ.cycleType, 2 ≤ a := fun a ha => two_le_of_mem_cycleType ha
  have filt : ∀ (d : Multiset ℕ) (j : ℕ), (∀ a ∈ d, 2 ≤ a) →
      (d + Multiset.replicate j 1).filter (fun a => 2 ≤ a) = d := by
    intro d j hd
    rw [Multiset.filter_add, Multiset.filter_eq_self.2 hd,
      Multiset.filter_eq_nil.2 (fun a ha => by
        rw [Multiset.eq_of_mem_replicate ha]; omega), add_zero]
  rw [parts_partition, hm]
  constructor
  · intro h
    have := congrArg (Multiset.filter (fun a => 2 ≤ a)) h
    rwa [filt _ _ h2, filt _ _ hc] at this
  · intro h
    have hsup : σ.supportFinset.card = c.sum := by rw [← sum_cycleType, h]
    rw [h, hsup, Fintype.card_fin]
    congr 2
    omega

theorem count_type (m c : Multiset ℕ) (k N : ℕ)
    (hm : m = c + Multiset.replicate k 1) (hc : ∀ a ∈ c, 2 ≤ a) (hs : c.sum + k = 5)
    (hN : (if c.sum ≤ 5 ∧ ∀ a ∈ c, 2 ≤ a then
      (5)! / ((5 - c.sum)! * c.prod * ∏ n ∈ c.toFinset, (c.count n)!) else 0) = N) :
    (Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts = m).card = N := by
  have : (Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts = m)
      = Finset.univ.filter fun σ : Perm (Fin 5) => σ.cycleType = c :=
    Finset.filter_congr fun σ _ => parts_eq_iff σ m c k hm hc hs
  rw [this, card_of_cycleType (Fin 5) c, Fintype.card_fin]
  exact hN

/-- `x.grp.order.sets-families-multisets.07.solution` -/
theorem multisets_and_cycle_types :
    (∀ s : Multiset (Fin 2), s.card = 3 ↔
      s = {0, 0, 0} ∨ s = {0, 0, 1} ∨ s = {0, 1, 1} ∨ s = {1, 1, 1}) ∧
    ([({0, 0, 0} : Multiset (Fin 2)), {0, 0, 1}, {0, 1, 1}, {1, 1, 1}].Nodup) ∧
    Nat.card (Sym (Fin 2) 3) = 4 ∧
    Nat.card (Sym (Fin 3) 4) = 15 ∧
    ((Finset.univ.image fun σ : Perm (Fin 5) => σ.partition.parts)
      = {{1, 1, 1, 1, 1}, {2, 1, 1, 1}, {2, 2, 1}, {3, 1, 1}, {3, 2}, {4, 1}, {5}}) ∧
    (Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts = {1, 1, 1, 1, 1}).card = 1 ∧
    (Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts = {2, 1, 1, 1}).card = 10 ∧
    (Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts = {2, 2, 1}).card = 15 ∧
    (Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts = {3, 1, 1}).card = 20 ∧
    (Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts = {3, 2}).card = 20 ∧
    (Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts = {4, 1}).card = 30 ∧
    (Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts = {5}).card = 24 ∧
    1 + 10 + 15 + 20 + 20 + 30 + 24 = Fintype.card (Perm (Fin 5)) := by
  have c1 := count_type {1, 1, 1, 1, 1} 0 5 1 (by decide) (by decide) (by decide) (by decide)
  have c2 := count_type {2, 1, 1, 1} {2} 3 10 (by decide) (by decide) (by decide) (by decide)
  have c3 := count_type {2, 2, 1} {2, 2} 1 15 (by decide) (by decide) (by decide) (by decide)
  have c4 := count_type {3, 1, 1} {3} 2 20 (by decide) (by decide) (by decide) (by decide)
  have c5 := count_type {3, 2} {3, 2} 0 20 (by decide) (by decide) (by decide) (by decide)
  have c6 := count_type {4, 1} {4} 1 30 (by decide) (by decide) (by decide) (by decide)
  have c7 := count_type {5} {5} 0 24 (by decide) (by decide) (by decide) (by decide)
  have total : 1 + 10 + 15 + 20 + 20 + 30 + 24 = Fintype.card (Perm (Fin 5)) := by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl
  refine ⟨?_, by decide, ?_, ?_, ?_, c1, c2, c3, c4, c5, c6, c7, total⟩
  · intro s
    constructor
    · intro h
      obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.1 h
      revert a b c
      decide
    · rintro (rfl | rfl | rfl | rfl) <;> rfl
  · rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]; decide
  · rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]; decide
  · set L : List (Multiset ℕ) :=
      [{1, 1, 1, 1, 1}, {2, 1, 1, 1}, {2, 2, 1}, {3, 1, 1}, {3, 2}, {4, 1}, {5}] with hL
    have hset : ({{1, 1, 1, 1, 1}, {2, 1, 1, 1}, {2, 2, 1}, {3, 1, 1}, {3, 2}, {4, 1}, {5}} :
        Finset (Multiset ℕ)) = L.toFinset := by
      simp [hL]
    rw [hset]
    have nd : L.Nodup := by decide
    have sumc : ∑ m ∈ L.toFinset,
        (Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts = m).card
          = Fintype.card (Perm (Fin 5)) := by
      rw [List.sum_toFinset _ nd, ← total]
      simp only [hL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        c1, c2, c3, c4, c5, c6, c7]
      rfl
    have all : ∀ σ : Perm (Fin 5), σ.partition.parts ∈ L.toFinset := by
      have h : (Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts ∈ L.toFinset)
          = Finset.univ := by
        apply Finset.eq_univ_of_card
        have fib := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts ∈ L.toFinset)
          (f := fun σ : Perm (Fin 5) => σ.partition.parts) (t := L.toFinset)
          (fun σ hσ => (Finset.mem_filter.1 hσ).2)
        rw [← sumc, fib]
        refine Finset.sum_congr rfl fun m hm => ?_
        refine congrArg Finset.card ?_
        rw [Finset.filter_filter]
        exact Finset.filter_congr fun σ _ => ⟨fun h => h.2, fun h => ⟨h ▸ hm, h⟩⟩
      intro σ
      exact (Finset.mem_filter.1 (h.symm ▸ Finset.mem_univ σ :
        σ ∈ Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts ∈ L.toFinset)).2
    apply Finset.Subset.antisymm
    · intro m hm
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hm
      exact all σ
    · intro m hm
      have pos : 0 < (Finset.univ.filter fun σ : Perm (Fin 5) => σ.partition.parts = m).card := by
        have hm' : m ∈ L := List.mem_toFinset.1 hm
        simp only [hL, List.mem_cons, List.not_mem_nil, or_false] at hm'
        rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [c1]; decide
        · rw [c2]; decide
        · rw [c3]; decide
        · rw [c4]; decide
        · rw [c5]; decide
        · rw [c6]; decide
        · rw [c7]; decide
      obtain ⟨σ, hσ⟩ := Finset.card_pos.1 pos
      exact Finset.mem_image.2 ⟨σ, Finset.mem_univ _, (Finset.mem_filter.1 hσ).2⟩

/-! ### One-sided inverses -/

/-- `x.grp.order.sets-families-multisets.08.solution` -/
theorem one_sided_inverses :
    -- (a), with `1, 2` written `0, 1` and `a, b, c` written `0, 1, 2`
    ((∀ k : Fin 3 → Fin 2, k ∘ ![0, 1] = id ↔ k = ![0, 1, 0] ∨ k = ![0, 1, 1]) ∧
      (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![0, 1, 1] ∧
      (∀ h : Fin 3 → Fin 2, (![0, 1] : Fin 2 → Fin 3) ∘ h ≠ id)) ∧
    -- (b), with `1, 2, 3, 4` written `0, 1, 2, 3` and `a, b` written `0, 1`
    ((∀ k : Fin 2 → Fin 4, k ∘ ![0, 0, 0, 1] ≠ id) ∧
      (∀ h : Fin 2 → Fin 4, (![0, 0, 0, 1] : Fin 4 → Fin 2) ∘ h = id ↔
        h = ![0, 3] ∨ h = ![1, 3] ∨ h = ![2, 3]) ∧
      [(![0, 3] : Fin 2 → Fin 4), ![1, 3], ![2, 3]].Nodup) ∧
    -- (c)
    (∀ (X Y : Type*) [Finite X] [Finite Y] (f : X → Y) (m n : ℕ), Nat.card X = m → Nat.card Y = n →
      1 ≤ m → Function.Injective f → Nat.card {k : Y → X // k ∘ f = id} = m ^ (n - m)) ∧
    (∀ (X Y : Type*) [Finite X] [Fintype Y] (f : X → Y), Function.Surjective f →
      Nat.card {h : Y → X // f ∘ h = id} = ∏ y, Nat.card (f ⁻¹' {y})) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro X Y _ _ f m n hm hn h1 hf
    classical
    have : Nonempty X := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card X)).1
    have hfi : ∀ x, Function.invFun f (f x) = x := Function.leftInverse_invFun hf
    let e : {k : Y → X // k ∘ f = id} ≃ (((Set.range f)ᶜ : Set Y) → X) :=
      { toFun := fun k y => k.1 y.1
        invFun := fun s => ⟨fun y => if h : y ∈ Set.range f then Function.invFun f y
            else s ⟨y, h⟩, by
          funext x
          simp [hfi]⟩
        left_inv := fun k => by
          apply Subtype.ext
          funext y
          by_cases h : y ∈ Set.range f
          · obtain ⟨x, rfl⟩ := h
            have : k.1 (f x) = x := congrFun k.2 x
            simp [hfi, this]
          · simp only [dite_eq_right h]
        right_inv := fun s => by
          funext ⟨y, hy⟩
          have hy' : y ∉ Set.range f := hy
          simp only [dite_eq_right hy'] }
    have hc : Nat.card ((Set.range f)ᶜ : Set Y) = n - m := by
      rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_range_of_injective hf, hm, hn]
    rw [Nat.card_congr e, Nat.card_fun, hc, hm]
  · intro X Y _ _ f _
    let e : {h : Y → X // f ∘ h = id} ≃ ((y : Y) → (f ⁻¹' {y})) :=
      { toFun := fun h y => ⟨h.1 y, congrFun h.2 y⟩
        invFun := fun s => ⟨fun y => (s y).1, funext fun y => (s y).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_pi]

/-! ### Cancellation of maps -/

universe u v w

/-- `x.grp.order.sets-families-multisets.09.solution` -/
theorem cancellation {X : Type u} {Y : Type v} (f : X → Y) :
    (Function.Injective f ↔ ∀ (W : Type w) (a b : W → X), f ∘ a = f ∘ b → a = b) ∧
    (Function.Surjective f ↔ ∀ (Z : Type w) (a b : Y → Z), a ∘ f = b ∘ f → a = b) := by
  classical
  refine ⟨⟨fun hf W a b h => funext fun t => hf (congrFun h t), fun h x x' e => ?_⟩,
    ⟨fun hf Z a b h => funext fun y => ?_, fun h y₀ => ?_⟩⟩
  · have := h PUnit.{w+1} (fun _ => x) (fun _ => x') (funext fun _ => e)
    exact congrFun this PUnit.unit
  · obtain ⟨x, rfl⟩ := hf y
    exact congrFun h x
  · by_contra hy
    have := h (ULift.{w} Bool) (fun _ => ⟨false⟩) (fun y => ⟨if y = y₀ then true else false⟩)
      (funext fun x => by
        have : f x ≠ y₀ := fun e => hy ⟨x, e⟩
        simp [this])
    have := congrArg ULift.down (congrFun this y₀)
    simp at this

/-! ### Composites -/

/-- `x.grp.order.sets-families-multisets.10.solution` -/
theorem composites :
    -- (a) true
    (∀ (X Y Z : Type u) (f : X → Y) (g : Y → Z),
      Function.Injective (g ∘ f) → Function.Injective f) ∧
    -- (c) true
    (∀ (X Y Z : Type u) (f : X → Y) (g : Y → Z),
      Function.Surjective (g ∘ f) → Function.Surjective g) ∧
    -- (b) and (d) false, by one witness
    (∃ (f : Fin 1 → Fin 2) (g : Fin 2 → Fin 1), g ∘ f = id ∧ Function.Injective (g ∘ f) ∧
      Function.Surjective (g ∘ f) ∧ ¬ Function.Injective g ∧ ¬ Function.Surjective f) ∧
    -- sizes needed by finite witnesses
    (∀ (X Y Z : Type u) [Finite X] [Finite Y] [Finite Z] (f : X → Y) (g : Y → Z),
      Function.Injective (g ∘ f) → ¬ Function.Injective g → Nat.card X < Nat.card Y) ∧
    (∀ (X Y Z : Type u) [Finite X] [Finite Y] [Finite Z] (f : X → Y) (g : Y → Z),
      Function.Surjective (g ∘ f) → ¬ Function.Surjective f → Nat.card Z < Nat.card Y) ∧
    -- an infinite witness on one set
    (∃ f g : ℕ → ℕ, g ∘ f = id ∧ (∀ n, f n ≠ 0) ∧ g 0 = g 1) := by
  refine ⟨fun X Y Z f g h => h.of_comp, fun X Y Z f g h => h.of_comp,
    ⟨fun _ => 0, fun _ => 0, ?_⟩, ?_, ?_,
    ⟨fun n => n + 1, fun n => n - 1, ?_, fun n => Nat.succ_ne_zero n, rfl⟩⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  · intro X Y Z _ _ _ f g h hg
    have hf : Function.Injective f := h.of_comp
    refine lt_of_le_of_ne (Nat.card_le_card_of_injective f hf) fun e => hg ?_
    have bf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).2 ⟨hf, e⟩
    intro y y' eq
    obtain ⟨x, rfl⟩ := bf.2 y
    obtain ⟨x', rfl⟩ := bf.2 y'
    rw [h eq]
  · intro X Y Z _ _ _ f g h hf
    have hg : Function.Surjective g := h.of_comp
    refine lt_of_le_of_ne (Nat.card_le_card_of_surjective g hg) fun e => hf ?_
    have bg : Function.Bijective g := (Nat.bijective_iff_surjective_and_card g).2 ⟨hg, e.symm⟩
    intro y
    obtain ⟨x, hx⟩ := h (g y)
    exact ⟨x, bg.1 hx⟩
  · funext n
    simp

/-! ### Finite cancellative semigroups and injective endomorphisms -/

/-- `x.grp.order.sets-families-multisets.11.solution` -/
theorem finite_cancellative :
    (∀ (S : Type u) [Semigroup S] [Finite S] [Nonempty S],
      (∀ a b c : S, a * b = a * c → b = c) → (∀ a b c : S, b * a = c * a → b = c) →
      ∃ e : S, (∀ b, e * b = b ∧ b * e = b) ∧ ∀ b : S, ∃ b', b * b' = e ∧ b' * b = e) ∧
    (∀ (G : Type u) [Group G] [Finite G] (f : G →* G), Function.Injective f →
      ∃ a : G ≃* G, ∀ x, a x = f x) ∧
    ((∀ a b c : ℕ+, a + b = a + c → b = c) ∧ (∀ a b c : ℕ+, b + a = c + a → b = c) ∧
      (¬ ∃ e : ℕ+, ∀ b, e + b = b ∧ b + e = b) ∧
      Function.Injective (fun x : ℕ+ => 1 + x) ∧ (∀ x : ℕ+, 1 + x ≠ 1)) ∧
    (∃ f : Multiplicative ℤ →* Multiplicative ℤ,
      (∀ n : ℤ, f (Multiplicative.ofAdd n) = Multiplicative.ofAdd (2 * n)) ∧
      Function.Injective f ∧ ¬ Function.Surjective f) := by
  have miss : ∀ x y : ℕ+, x + y ≠ y := by
    intro x y h
    have h' := congrArg PNat.val h
    rw [PNat.add_coe] at h'
    have := x.pos
    omega
  refine ⟨?_, ?_, ⟨fun a b c h => add_left_cancel h, fun a b c h => add_right_cancel h,
    ?_, fun a b h => add_left_cancel h, fun x h => ?_⟩, ?_⟩
  · intro S _ _ _ hl hr
    have lam : ∀ a : S, Function.Surjective (a * ·) := fun a =>
      Finite.surjective_of_injective fun b c h => hl a b c h
    have rho : ∀ a : S, Function.Surjective (· * a) := fun a =>
      Finite.surjective_of_injective fun b c h => hr a b c h
    obtain ⟨a⟩ := ‹Nonempty S›
    obtain ⟨e, he⟩ := lam a a
    change a * e = a at he
    have right : ∀ b, b * e = b := by
      intro b
      obtain ⟨y, hy⟩ := rho a b
      change y * a = b at hy
      rw [← hy, mul_assoc, he]
    have left : ∀ b, e * b = b := by
      intro b
      apply hl e
      rw [← mul_assoc, right e]
    refine ⟨e, fun b => ⟨left b, right b⟩, fun b => ?_⟩
    obtain ⟨b', h1⟩ := lam b e
    obtain ⟨b'', h2⟩ := rho b e
    change b * b' = e at h1
    change b'' * b = e at h2
    have : b'' = b' := by
      calc b'' = b'' * e := (right _).symm
        _ = b'' * (b * b') := by rw [h1]
        _ = (b'' * b) * b' := (mul_assoc _ _ _).symm
        _ = b' := by rw [h2, left]
    exact ⟨b', h1, this ▸ h2⟩
  · intro G _ _ f hf
    exact ⟨MulEquiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩, fun _ => rfl⟩
  · rintro ⟨e, he⟩
    exact miss e 1 (he 1).1
  · rw [add_comm] at h
    exact miss x 1 h
  · refine ⟨AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (2 : ℤ)), fun n => rfl, ?_, ?_⟩
    · intro a b h
      have h' : 2 * a.toAdd = 2 * b.toAdd := congrArg Multiplicative.toAdd h
      exact Multiplicative.toAdd.injective (by omega)
    · intro h
      obtain ⟨a, ha⟩ := h (Multiplicative.ofAdd 1)
      have h' : 2 * a.toAdd = 1 := congrArg Multiplicative.toAdd ha
      omega

/-! ### Sets of cycle lengths -/

/-- Partitions of `n` as multisets of positive numbers, through the multiplicities. -/
theorem sum_counts (n : ℕ) (m : Multiset ℕ) (hp : ∀ a ∈ m, 0 < a) (hs : m.sum = n) :
    ∑ a ∈ Finset.Icc 1 n, m.count a * a = n := by
  have sub : m.toFinset ⊆ Finset.Icc 1 n := by
    intro a ha
    have ha' := Multiset.mem_toFinset.1 ha
    exact Finset.mem_Icc.2 ⟨hp a ha', hs ▸ Multiset.le_sum_of_mem ha'⟩
  have := Finset.sum_multiset_count_of_subset m _ sub
  simp only [smul_eq_mul] at this
  rw [← this, hs]

theorem eq_of_counts (n : ℕ) (m m' : Multiset ℕ) (hp : ∀ a ∈ m, 0 < a) (hs : m.sum = n)
    (hp' : ∀ a ∈ m', 0 < a) (hs' : m'.sum = n)
    (h : ∀ a ∈ Finset.Icc 1 n, m.count a = m'.count a) : m = m' := by
  ext a
  by_cases ha : a ∈ Finset.Icc 1 n
  · exact h a ha
  · have no : ∀ k : Multiset ℕ, (∀ a ∈ k, 0 < a) → k.sum = n → k.count a = 0 := by
      intro k kp ks
      refine Multiset.count_eq_zero.2 fun mem => ha ?_
      exact Finset.mem_Icc.2 ⟨kp a mem, ks ▸ Multiset.le_sum_of_mem mem⟩
    rw [no m hp hs, no m' hp' hs']

theorem small_partitions (n : ℕ) (hn : n < 5) (m m' : Multiset ℕ)
    (hp : ∀ a ∈ m, 0 < a) (hs : m.sum = n) (hp' : ∀ a ∈ m', 0 < a) (hs' : m'.sum = n)
    (h : m.toFinset = m'.toFinset) : m = m' := by
  apply eq_of_counts n m m' hp hs hp' hs'
  have q : ∀ a, (0 < m.count a ↔ 0 < m'.count a) := fun a => by
    rw [Multiset.count_pos, Multiset.count_pos, ← Multiset.mem_toFinset, h,
      Multiset.mem_toFinset]
  have s := sum_counts n m hp hs
  have s' := sum_counts n m' hp' hs'
  have q1 := q 1
  have q2 := q 2
  have q3 := q 3
  have q4 := q 4
  interval_cases n <;>
    simp [Finset.sum_Icc_succ_top] at s s' ⊢ <;>
    (try intro a h1 h2; interval_cases a) <;> omega

theorem five_list (k : Multiset ℕ) (kp : ∀ a ∈ k, 0 < a) (ks : k.sum = 5) :
    k = {1, 1, 1, 1, 1} ∨ k = {2, 1, 1, 1} ∨ k = {2, 2, 1} ∨ k = {3, 1, 1} ∨ k = {3, 2} ∨
      k = {4, 1} ∨ k = {5} := by
  have s := sum_counts 5 k kp ks
  simp [Finset.sum_Icc_succ_top] at s
  have E : ∀ l : Multiset ℕ, (∀ a ∈ l, 0 < a) → l.sum = 5 → k.count 1 = l.count 1 →
      k.count 2 = l.count 2 → k.count 3 = l.count 3 → k.count 4 = l.count 4 →
      k.count 5 = l.count 5 → k = l := by
    intro l lp ls c1 c2 c3 c4 c5
    refine eq_of_counts 5 k l kp ks lp ls fun a ha => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ha
    interval_cases a <;> assumption
  have key :
      (k.count 1 = 5 ∧ k.count 2 = 0 ∧ k.count 3 = 0 ∧ k.count 4 = 0 ∧ k.count 5 = 0) ∨
      (k.count 1 = 3 ∧ k.count 2 = 1 ∧ k.count 3 = 0 ∧ k.count 4 = 0 ∧ k.count 5 = 0) ∨
      (k.count 1 = 1 ∧ k.count 2 = 2 ∧ k.count 3 = 0 ∧ k.count 4 = 0 ∧ k.count 5 = 0) ∨
      (k.count 1 = 2 ∧ k.count 2 = 0 ∧ k.count 3 = 1 ∧ k.count 4 = 0 ∧ k.count 5 = 0) ∨
      (k.count 1 = 0 ∧ k.count 2 = 1 ∧ k.count 3 = 1 ∧ k.count 4 = 0 ∧ k.count 5 = 0) ∨
      (k.count 1 = 1 ∧ k.count 2 = 0 ∧ k.count 3 = 0 ∧ k.count 4 = 1 ∧ k.count 5 = 0) ∨
      (k.count 1 = 0 ∧ k.count 2 = 0 ∧ k.count 3 = 0 ∧ k.count 4 = 0 ∧ k.count 5 = 1) := by
    revert s
    generalize k.count 1 = x1
    generalize k.count 2 = x2
    generalize k.count 3 = x3
    generalize k.count 4 = x4
    generalize k.count 5 = x5
    intro s
    have h1 : x1 < 6 := by omega
    have h2 : x2 < 3 := by omega
    have h3 : x3 < 2 := by omega
    have h4 : x4 < 2 := by omega
    have h5 : x5 < 2 := by omega
    interval_cases x5 <;> interval_cases x4 <;> interval_cases x3 <;> interval_cases x2 <;> omega
  rcases key with ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ |
    ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩
  · exact Or.inl (E {1, 1, 1, 1, 1} (by decide) (by decide) a b c d e)
  · exact Or.inr (Or.inl (E {2, 1, 1, 1} (by decide) (by decide) a b c d e))
  · exact Or.inr (Or.inr (Or.inl (E {2, 2, 1} (by decide) (by decide) a b c d e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (E {3, 1, 1} (by decide) (by decide) a b c d e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (E {3, 2} (by decide) (by decide) a b c d e)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (E {4, 1} (by decide) (by decide) a b c d e))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (E {5} (by decide) (by decide) a b c d e))))))

theorem five_partitions (m m' : Multiset ℕ)
    (hp : ∀ a ∈ m, 0 < a) (hs : m.sum = 5) (hp' : ∀ a ∈ m', 0 < a) (hs' : m'.sum = 5)
    (h : m.toFinset = m'.toFinset) (ne : m ≠ m') :
    (m = {2, 1, 1, 1} ∧ m' = {2, 2, 1}) ∨ (m = {2, 2, 1} ∧ m' = {2, 1, 1, 1}) := by
  rcases five_list m hp hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases five_list m' hp' hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h ne <;> decide

/-- `x.grp.order.sets-families-multisets.12.solution` -/
theorem least_n_same_cycle_lengths :
    -- no smaller `n` works
    (∀ n < 5, ∀ σ τ : Perm (Fin n),
      σ.partition.parts.toFinset = τ.partition.parts.toFinset → IsConj σ τ) ∧
    -- the correct pairs in `S₅`
    (∀ σ τ : Perm (Fin 5),
      (σ.partition.parts.toFinset = τ.partition.parts.toFinset ∧ ¬ IsConj σ τ) ↔
        (σ.partition.parts = {2, 1, 1, 1} ∧ τ.partition.parts = {2, 2, 1}) ∨
        (σ.partition.parts = {2, 2, 1} ∧ τ.partition.parts = {2, 1, 1, 1})) ∧
    -- the pair `(1 2)`, `(1 2)(3 4)`
    ((swap (0 : Fin 5) 1).partition.parts = {2, 1, 1, 1} ∧
      (swap (0 : Fin 5) 1 * swap 2 3).partition.parts = {2, 2, 1} ∧
      ¬ IsConj (swap (0 : Fin 5) 1) (swap 0 1 * swap 2 3)) := by
  have sm : ∀ (n : ℕ) (σ : Perm (Fin n)), σ.partition.parts.sum = n := fun n σ => by
    rw [σ.partition.parts_sum, Fintype.card_fin]
  have conj : ∀ (n : ℕ) (σ τ : Perm (Fin n)),
      IsConj σ τ ↔ σ.partition.parts = τ.partition.parts := by
    intro n σ τ
    exact partition_eq_of_isConj.trans ⟨fun h => h ▸ rfl, fun h => Nat.Partition.ext h⟩
  have p1 : (swap (0 : Fin 5) 1).partition.parts = {2, 1, 1, 1} := by
    have c : (swap (0 : Fin 5) 1).cycleType = {2} :=
      (swap_isSwap_iff.2 (by decide)).isCycle.cycleType.trans (by
        rw [card_supportFinset_swap (by decide)])
    exact (parts_eq_iff _ {2, 1, 1, 1} {2} 3 (by decide) (by decide) (by decide)).2 c
  have p2 : (swap (0 : Fin 5) 1 * swap 2 3).partition.parts = {2, 2, 1} := by
    have c : ∀ a b : Fin 5, a ≠ b → (swap a b).cycleType = {2} := fun a b h =>
      (swap_isSwap_iff.2 h).isCycle.cycleType.trans (by rw [card_supportFinset_swap h])
    have d : Equiv.Perm.Disjoint (swap (0 : Fin 5) 1) (swap 2 3) := by
      intro x
      revert x
      decide
    have : (swap (0 : Fin 5) 1 * swap 2 3).cycleType = {2, 2} := by
      rw [d.cycleType_mul, c 0 1 (by decide), c 2 3 (by decide)]
      rfl
    exact (parts_eq_iff _ {2, 2, 1} {2, 2} 1 (by decide) (by decide) (by decide)).2 this
  refine ⟨?_, ?_, p1, p2, ?_⟩
  · intro n hn σ τ h
    rw [conj]
    exact small_partitions n hn _ _ (fun a => σ.partition.parts_pos) (sm n σ)
      (fun a => τ.partition.parts_pos) (sm n τ) h
  · intro σ τ
    rw [conj]
    constructor
    · rintro ⟨h, ne⟩
      exact five_partitions _ _ (fun a => σ.partition.parts_pos) (sm 5 σ)
        (fun a => τ.partition.parts_pos) (sm 5 τ) h ne
    · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rw [a, b] <;> decide
  · rw [conj, p1, p2]
    decide

end Arche.Lessons.Sol.L2.B29
