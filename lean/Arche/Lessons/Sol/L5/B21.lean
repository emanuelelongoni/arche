import Mathlib

/-!
Certificates of worked solutions: split extensions, exercises 1 to 7, and exercise 16 of the
page on Schur's theorem about the centre of finite index.
-/

namespace Arche.Lessons.Sol.L5.B21

open scoped commutatorElement Pointwise

set_option linter.unusedSectionVars false

/-! ### Exercise 1: counting sections -/

section Sections

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- The fibre of the quotient map over any point has as many elements as `N`. -/
lemma card_fibre (q : G ⧸ N) : Nat.card {g : G // (g : G ⧸ N) = q} = Nat.card N := by
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
  refine Nat.card_congr
    { toFun := fun g => ⟨g₀⁻¹ * g.1, QuotientGroup.eq.1 g.2.symm⟩
      invFun := fun n => ⟨g₀ * n.1, ?_⟩
      left_inv := fun g => by simp
      right_inv := fun n => by simp }
  exact (QuotientGroup.mk_mul_of_mem g₀ n.2)

lemma counts_of_index_two [Finite G] (h : N.index = 2) :
    Nat.card {s : G ⧸ N → G // ∀ q, (s q : G ⧸ N) = q} = Nat.card N ^ 2 ∧
    Nat.card {s : G ⧸ N → G // (∀ q, (s q : G ⧸ N) = q) ∧ s 1 = 1} = Nat.card N ∧
    Nat.card {s : G ⧸ N → G // (∀ q, (s q : G ⧸ N) = q) ∧ ∀ p q, s (p * q) = s p * s q}
      = Nat.card {g : G // g ∉ N ∧ g * g = 1} := by
  classical
  have hcard : Nat.card (G ⧸ N) = 2 := h
  obtain ⟨x, hx, huniv⟩ := (Nat.card_eq_two_iff' (1 : G ⧸ N)).1 hcard
  have hcases : ∀ q : G ⧸ N, q = 1 ∨ q = x := fun q => by
    by_cases hq : q = 1
    · exact Or.inl hq
    · exact Or.inr (huniv q hq)
  have hxx : x * x = 1 := by
    rcases hcases (x * x) with h1 | h1
    · exact h1
    · exact absurd (mul_left_cancel (h1.trans (mul_one x).symm)) hx
  have key : ∀ (a b : G), (a : G ⧸ N) = 1 → (b : G ⧸ N) = x →
      ∀ q : G ⧸ N, ((if q = 1 then a else b : G) : G ⧸ N) = q := by
    intro a b ha hb q
    split_ifs with hq
    · rw [ha, hq]
    · rw [hb]; exact (huniv q hq).symm
  have ext2 : ∀ s t : G ⧸ N → G, s 1 = t 1 → s x = t x → s = t := by
    intro s t h1 h2
    funext q
    rcases hcases q with rfl | rfl
    · exact h1
    · exact h2
  refine ⟨?_, ?_, ?_⟩
  · have e : {s : G ⧸ N → G // ∀ q, (s q : G ⧸ N) = q} ≃
        {g : G // (g : G ⧸ N) = 1} × {g : G // (g : G ⧸ N) = x} :=
      { toFun := fun s => (⟨s.1 1, s.2 1⟩, ⟨s.1 x, s.2 x⟩)
        invFun := fun p => ⟨fun q => if q = 1 then p.1.1 else p.2.1, key _ _ p.1.2 p.2.2⟩
        left_inv := fun s => Subtype.ext (ext2 _ _ (by simp) (by simp [hx]))
        right_inv := fun p => by
          ext
          · simp
          · simp [hx] }
    rw [Nat.card_congr e, Nat.card_prod, card_fibre, card_fibre, sq]
  · have e : {s : G ⧸ N → G // (∀ q, (s q : G ⧸ N) = q) ∧ s 1 = 1} ≃
        {g : G // (g : G ⧸ N) = x} :=
      { toFun := fun s => ⟨s.1 x, s.2.1 x⟩
        invFun := fun p => ⟨fun q => if q = 1 then 1 else p.1,
          key _ _ (QuotientGroup.mk_one N) p.2, by simp⟩
        left_inv := fun s => Subtype.ext (ext2 _ _ (by simp [s.2.2]) (by simp [hx]))
        right_inv := fun p => by
          ext
          simp [hx] }
    rw [Nat.card_congr e, card_fibre]
  · have hout : ∀ g : G, (g : G ⧸ N) = x ↔ g ∉ N := by
      intro g
      rw [← QuotientGroup.eq_one_iff (N := N) g]
      constructor
      · intro hg hg1; exact hx (hg.symm.trans hg1)
      · intro hg; exact huniv _ hg
    refine Nat.card_congr
      { toFun := fun s => ⟨s.1 x, (hout _).1 (s.2.1 x), ?_⟩
        invFun := fun p => ⟨fun q => if q = 1 then 1 else p.1,
          key _ _ (QuotientGroup.mk_one N) ((hout _).2 p.2.1), ?_⟩
        left_inv := fun s => ?_
        right_inv := fun p => by
          ext
          simp [hx] }
    · have h1 : s.1 1 = 1 := by
        have := s.2.2 1 1
        rw [mul_one] at this
        exact left_eq_mul.1 this
      rw [← s.2.2, hxx, h1]
    · intro a b
      rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
        simp [hx, hxx, p.2.2]
    · have h1 : s.1 1 = 1 := by
        have := s.2.2 1 1
        rw [mul_one] at this
        exact left_eq_mul.1 this
      exact Subtype.ext (ext2 _ _ (by simp [h1]) (by simp [hx]))

end Sections

/-- `{0, 2}` in `C₄`. -/
def N4 : Subgroup (Multiplicative (ZMod 4)) where
  carrier := {g | g.toAdd = 0 ∨ g.toAdd = 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    have h : ∀ x y : ZMod 4, (x = 0 ∨ x = 2) → (y = 0 ∨ y = 2) → (x + y = 0 ∨ x + y = 2) := by
      decide
    exact h _ _ ha hb
  inv_mem' := by
    intro a ha
    have h : ∀ x : ZMod 4, (x = 0 ∨ x = 2) → (-x = 0 ∨ -x = 2) := by decide
    exact h _ ha

instance : DecidablePred (· ∈ N4) := fun g =>
  inferInstanceAs (Decidable (g.toAdd = 0 ∨ g.toAdd = 2))

/-- `C₄ × 0` in `C₄ × C₂`. -/
def N42 : Subgroup (Multiplicative (ZMod 4 × ZMod 2)) where
  carrier := {g | g.toAdd.2 = 0}
  one_mem' := rfl
  mul_mem' := by
    intro a b (ha : a.toAdd.2 = 0) (hb : b.toAdd.2 = 0)
    show a.toAdd.2 + b.toAdd.2 = 0
    rw [ha, hb, add_zero]
  inv_mem' := by
    intro a (ha : a.toAdd.2 = 0)
    show -a.toAdd.2 = 0
    rw [ha, neg_zero]

instance : DecidablePred (· ∈ N42) := fun g => inferInstanceAs (Decidable (g.toAdd.2 = 0))

/-- The numbers of sections, normalised sections and homomorphic sections. -/
def Counts {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (a b c : ℕ) : Prop :=
  Nat.card {s : G ⧸ N → G // ∀ q, (s q : G ⧸ N) = q} = a ∧
  Nat.card {s : G ⧸ N → G // (∀ q, (s q : G ⧸ N) = q) ∧ s 1 = 1} = b ∧
  Nat.card {s : G ⧸ N → G // (∀ q, (s q : G ⧸ N) = q) ∧ ∀ p q, s (p * q) = s p * s q} = c

lemma counts_of {G : Type*} [Group G] [Fintype G] [DecidableEq G] (N : Subgroup G) [N.Normal]
    [DecidablePred (· ∈ N)] (m c : ℕ) (hN : Fintype.card N = m) (hG : Fintype.card G = 2 * m)
    (hm : 0 < m) (hc : Fintype.card {g : G // g ∉ N ∧ g * g = 1} = c) :
    Counts N (m ^ 2) m c := by
  have hi : N.index = 2 := by
    have h := N.card_mul_index
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hN, hG, mul_comm 2 m] at h
    exact Nat.eq_of_mul_eq_mul_left hm h
  obtain ⟨h1, h2, h3⟩ := counts_of_index_two N hi
  rw [Nat.card_eq_fintype_card (α := N), hN] at h1 h2
  rw [Nat.card_eq_fintype_card (α := {g : G // g ∉ N ∧ g * g = 1}), hc] at h3
  exact ⟨h1, h2, h3⟩

instance : DecidablePred (· ∈ alternatingGroup (Fin 3)) := fun _ =>
  decidable_of_iff _ Equiv.Perm.mem_alternatingGroup.symm

/-- `x.grp.extensions.split-extensions.01.solution` -/
theorem split01 :
    Counts N4 4 2 0 ∧ Counts (alternatingGroup (Fin 3)) 9 3 3 ∧ Counts N42 16 4 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact counts_of N4 2 0 (by decide) (by decide) (by decide) (by decide)
  · exact counts_of (alternatingGroup (Fin 3)) 3 3 (by decide) (by decide) (by decide) (by decide)
  · exact counts_of N42 4 2 (by decide) (by decide) (by decide) (by decide)

/-! ### Exercise 2 -/

/-- `x.grp.extensions.split-extensions.02.solution` -/
theorem split02 {G Q : Type*} [Group G] [Group Q] (π : G →* Q) (s : Q → G)
    (hs : ∀ x, π (s x) = x) (g : G) :
    π (g * (s (π g))⁻¹) = 1 ∧ g * (s (π g))⁻¹ ∈ π.ker ∧
      ∃ n ∈ π.ker, ∃ x : Q, g = n * s x := by
  have h : π (g * (s (π g))⁻¹) = 1 := by
    rw [map_mul, map_inv, hs, mul_inv_cancel]
  exact ⟨h, h, _, h, π g, (inv_mul_cancel_right g (s (π g))).symm⟩

/-! ### Exercise 3: complements in `D₄` and `Q₈` -/

section Complements

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Finite subsets that are subgroups. -/
def IsSub (S : Finset G) : Prop := 1 ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S

instance (S : Finset G) : Decidable (IsSub S) := by unfold IsSub; infer_instance

def toSub (S : Finset G) (h : IsSub S) : Subgroup G :=
  { carrier := S
    one_mem' := h.1
    mul_mem' := fun ha hb => h.2 _ ha _ hb
    inv_mem' := by
      intro a ha
      have hp : ∀ n : ℕ, a ^ n ∈ S := by
        intro n
        induction n with
        | zero => simpa using h.1
        | succ n ih => rw [pow_succ]; exact h.2 _ ih _ ha
      have ho : 0 < orderOf a := orderOf_pos a
      have : a⁻¹ = a ^ (orderOf a - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel ho, pow_orderOf_eq_one]
      rw [this]; exact hp _ }

@[simp] lemma coe_toSub (S : Finset G) (h : IsSub S) : (toSub S h : Set G) = S := rfl

lemma card_toSub (S : Finset G) (h : IsSub S) : Nat.card (toSub S h) = S.card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)

def complements (S : Finset G) : Finset (Finset G) :=
  Finset.univ.filter fun T => IsSub T ∧ S.card * T.card = Fintype.card G ∧ ∀ a ∈ S, a ∈ T → a = 1

lemma card_complements (N : Subgroup G) (S : Finset G) (hS : (N : Set G) = S) :
    Nat.card {K : Subgroup G // Subgroup.IsComplement' N K} = (complements S).card := by
  classical
  have hmem : ∀ a, a ∈ N ↔ a ∈ S := fun a => by
    rw [← SetLike.mem_coe, hS, Finset.mem_coe]
  have hN : Nat.card N = S.card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight hmem)
  have hfin : ∀ K : Subgroup G, ∀ a, a ∈ (K : Set G).toFinset ↔ a ∈ K := fun K a => by simp
  have hcard : ∀ K : Subgroup G, Nat.card K = (K : Set G).toFinset.card := fun K => by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a => (hfin K a).symm)
  have hsub : ∀ K : Subgroup G, IsSub (K : Set G).toFinset := fun K =>
    ⟨(hfin K _).2 K.one_mem, fun a ha b hb =>
      (hfin K _).2 (K.mul_mem ((hfin K _).1 ha) ((hfin K _).1 hb))⟩
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun K => ⟨(K.1 : Set G).toFinset, ?_⟩
      invFun := fun T => ⟨toSub T.1 (Finset.mem_filter.1 T.2).2.1, ?_⟩
      left_inv := fun K => ?_
      right_inv := fun T => ?_ }
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub _, ?_, ?_⟩
    · rw [← hN, ← hcard, ← Nat.card_eq_fintype_card]
      exact K.2.card_mul_card
    · intro a ha haK
      exact (Subgroup.disjoint_def.1 K.2.disjoint) ((hmem a).2 ha) ((hfin _ _).1 haK)
  · obtain ⟨_, hT, hc, hd⟩ := Finset.mem_filter.1 T.2
    refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
    · rw [hN, card_toSub, Nat.card_eq_fintype_card]; exact hc
    · rw [Subgroup.disjoint_def]
      intro a ha haK
      exact hd a ((hmem a).1 ha) haK
  · apply Subtype.ext
    apply SetLike.coe_injective
    simp
  · apply Subtype.ext
    ext a
    exact Set.mem_toFinset

/-- A normal subgroup given by a finset, with `k` complements. -/
def Has (N : Subgroup G) (S : Finset G) (k : ℕ) : Prop :=
  (N : Set G) = S ∧ Nat.card {K : Subgroup G // Subgroup.IsComplement' N K} = k

lemma has_of (N : Subgroup G) (S : Finset G) (k : ℕ) (h : (N : Set G) = S)
    (hk : (complements S).card = k) : Has N S k :=
  ⟨h, (card_complements N S h).trans hk⟩

lemma normal_finset (N : Subgroup G) [N.Normal] :
    ∃ S : Finset G, (N : Set G) = S ∧ IsSub S ∧ ∀ g : G, ∀ a ∈ S, g * a * g⁻¹ ∈ S := by
  classical
  refine ⟨(N : Set G).toFinset, by simp, ⟨by simp, ?_⟩, ?_⟩
  · intro a ha b hb
    simp only [Set.mem_toFinset, SetLike.mem_coe] at ha hb ⊢
    exact N.mul_mem ha hb
  · intro g a ha
    simp only [Set.mem_toFinset, SetLike.mem_coe] at ha ⊢
    have hN : N.Normal := inferInstance
    exact hN.conj_mem a ha g

lemma exists_normal (S : Finset G) (h : IsSub S) (hn : ∀ g : G, ∀ a ∈ S, g * a * g⁻¹ ∈ S) :
    ∃ N : Subgroup G, N.Normal ∧ (N : Set G) = S :=
  ⟨toSub S h, ⟨fun a ha g => hn g a ha⟩, rfl⟩

end Complements

open DihedralGroup in
def dList : List (Finset (DihedralGroup 4)) :=
  [{1}, {1, r 2}, {1, r 1, r 2, r 3}, {1, r 2, sr 0, sr 2}, {1, r 2, sr 1, sr 3}, Finset.univ]

open QuaternionGroup in
def qList : List (Finset (QuaternionGroup 2)) :=
  [{1}, {1, a 2}, {1, a 1, a 2, a 3}, {1, a 2, xa 0, xa 2}, {1, a 2, xa 1, xa 3}, Finset.univ]

lemma d_classify : ∀ S : Finset (DihedralGroup 4), IsSub S →
    (∀ g : DihedralGroup 4, ∀ a ∈ S, g * a * g⁻¹ ∈ S) → S ∈ dList := by
  decide +kernel

lemma q_classify : ∀ S : Finset (QuaternionGroup 2), IsSub S →
    (∀ g : QuaternionGroup 2, ∀ a ∈ S, g * a * g⁻¹ ∈ S) → S ∈ qList := by
  decide +kernel

open DihedralGroup QuaternionGroup in
/-- `x.grp.extensions.split-extensions.03.solution`. In `DihedralGroup 4`, `sr i` is the reflection
`s rⁱ`, so `{sr 0, sr 2}` is `{s, r²s}` and `{sr 1, sr 3}` is `{rs, r³s}`. In `QuaternionGroup 2`,
`a 2` is `-1`, `a 1` is `i`, `xa 0` is `j` and `xa 1` is `±k`. -/
theorem split03 :
    (∀ N : Subgroup (DihedralGroup 4), N.Normal →
      Has N {1} 1 ∨ Has N {1, r 2} 0 ∨ Has N {1, r 1, r 2, r 3} 4 ∨
      Has N {1, r 2, sr 0, sr 2} 2 ∨ Has N {1, r 2, sr 1, sr 3} 2 ∨ Has N Finset.univ 1) ∧
    (∀ S ∈ dList, ∃ N : Subgroup (DihedralGroup 4), N.Normal ∧ (N : Set (DihedralGroup 4)) = ↑S) ∧
    (∀ N : Subgroup (QuaternionGroup 2), N.Normal →
      Has N {1} 1 ∨ Has N {1, a 2} 0 ∨ Has N {1, a 1, a 2, a 3} 0 ∨
      Has N {1, a 2, xa 0, xa 2} 0 ∨ Has N {1, a 2, xa 1, xa 3} 0 ∨ Has N Finset.univ 1) ∧
    (∀ S ∈ qList,
      ∃ N : Subgroup (QuaternionGroup 2), N.Normal ∧ (N : Set (QuaternionGroup 2)) = ↑S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN
    obtain ⟨S, hS, h1, h2⟩ := normal_finset N
    have := d_classify S h1 h2
    simp only [dList, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (has_of _ _ _ hS (by decide +kernel))
    · exact Or.inr (Or.inl (has_of _ _ _ hS (by decide +kernel)))
    · exact Or.inr (Or.inr (Or.inl (has_of _ _ _ hS (by decide +kernel))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (has_of _ _ _ hS (by decide +kernel)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (has_of _ _ _ hS (by decide +kernel))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (has_of _ _ _ hS (by decide +kernel))))))
  · intro S hS
    have h : ∀ S ∈ dList, IsSub S ∧ ∀ g : DihedralGroup 4, ∀ a ∈ S, g * a * g⁻¹ ∈ S := by
      decide +kernel
    exact exists_normal S (h S hS).1 (h S hS).2
  · intro N hN
    obtain ⟨S, hS, h1, h2⟩ := normal_finset N
    have := q_classify S h1 h2
    simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (has_of _ _ _ hS (by decide +kernel))
    · exact Or.inr (Or.inl (has_of _ _ _ hS (by decide +kernel)))
    · exact Or.inr (Or.inr (Or.inl (has_of _ _ _ hS (by decide +kernel))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (has_of _ _ _ hS (by decide +kernel)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (has_of _ _ _ hS (by decide +kernel))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (has_of _ _ _ hS (by decide +kernel))))))
  · intro S hS
    have h : ∀ S ∈ qList, IsSub S ∧ ∀ g : QuaternionGroup 2, ∀ a ∈ S, g * a * g⁻¹ ∈ S := by
      decide +kernel
    exact exists_normal S (h S hS).1 (h S hS).2

/-! ### Exercise 4 -/

lemma not_splits_of_meet {A : Type*} [AddCommGroup A] (N : AddSubgroup A) (hN : N ≠ ⊥)
    (hN' : N ≠ ⊤) (meet : ∀ H K : AddSubgroup A, H ≠ ⊥ → K ≠ ⊥ → H ⊓ K ≠ ⊥) :
    (¬ ∃ K : AddSubgroup A, N ⊓ K = ⊥ ∧ N ⊔ K = ⊤) ∧
    ¬ ∃ s : A ⧸ N →+ A, ∀ q, (s q : A ⧸ N) = q := by
  have h1 : ¬ ∃ K : AddSubgroup A, N ⊓ K = ⊥ ∧ N ⊔ K = ⊤ := by
    rintro ⟨K, hb, ht⟩
    by_cases hK : K = ⊥
    · rw [hK, sup_bot_eq] at ht; exact hN' ht
    · exact meet N K hN hK hb
  refine ⟨h1, ?_⟩
  rintro ⟨s, hs⟩
  refine h1 ⟨s.range, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro a ⟨ha, q, rfl⟩
    have : q = 0 := by rw [← hs q, (QuotientAddGroup.eq_zero_iff _).2 ha]
    simp [this]
  · rw [eq_top_iff]
    intro a _
    have : -(s (a : A ⧸ N)) + a ∈ N := QuotientAddGroup.eq.1 (hs _)
    have h2 := AddSubgroup.add_mem (N ⊔ s.range)
      (AddSubgroup.mem_sup_right (S := N) (T := s.range) ⟨(a : A ⧸ N), rfl⟩)
      (AddSubgroup.mem_sup_left (S := N) (T := s.range) this)
    rwa [add_neg_cancel_left] at h2

lemma ne_bot_of_mem {A : Type*} [AddCommGroup A] {H : AddSubgroup A} {x : A} (hx : x ∈ H)
    (h0 : x ≠ 0) : H ≠ ⊥ := fun h => h0 (by simpa [h] using hx)

lemma int_meet (H K : AddSubgroup ℤ) (hH : H ≠ ⊥) (hK : K ≠ ⊥) : H ⊓ K ≠ ⊥ := by
  obtain ⟨a, ha, ha0⟩ := H.bot_or_exists_ne_zero.resolve_left hH
  obtain ⟨b, hb, hb0⟩ := K.bot_or_exists_ne_zero.resolve_left hK
  refine ne_bot_of_mem (x := a * b) ⟨?_, ?_⟩ (mul_ne_zero ha0 hb0)
  · have := H.zsmul_mem ha b
    rwa [smul_eq_mul, mul_comm] at this
  · have := K.zsmul_mem hb a
    rwa [smul_eq_mul] at this

lemma rat_meet (H K : AddSubgroup ℚ) (hH : H ≠ ⊥) (hK : K ≠ ⊥) : H ⊓ K ≠ ⊥ := by
  obtain ⟨a, ha, ha0⟩ := H.bot_or_exists_ne_zero.resolve_left hH
  obtain ⟨b, hb, hb0⟩ := K.bot_or_exists_ne_zero.resolve_left hK
  have hna : (a.num : ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.2 ha0
  have hnb : (b.num : ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.2 hb0
  refine ne_bot_of_mem (x := (a.num : ℚ) * (b.num : ℚ)) ⟨?_, ?_⟩ (mul_ne_zero hna hnb)
  · have := H.zsmul_mem ha (b.num * a.den)
    rw [zsmul_eq_mul] at this
    have e : ((b.num * a.den : ℤ) : ℚ) * a = (a.num : ℚ) * b.num := by
      push_cast
      rw [mul_assoc, mul_comm (a.den : ℚ) a, Rat.mul_den_eq_num, mul_comm]
    rwa [e] at this
  · have := K.zsmul_mem hb (a.num * b.den)
    rw [zsmul_eq_mul] at this
    have e : ((a.num * b.den : ℤ) : ℚ) * b = (a.num : ℚ) * b.num := by
      push_cast
      rw [mul_assoc, mul_comm (b.den : ℚ) b, Rat.mul_den_eq_num]
    rwa [e] at this

lemma split04a (n : ℕ) (hn : 2 ≤ n) :
    let t : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    (∃ s : ℤˣ →* Equiv.Perm (Fin n), s 1 = 1 ∧ s (-1) = t ∧ ∀ u, Equiv.Perm.sign (s u) = u) ∧
    Equiv.Perm.sign t = -1 ∧ orderOf t = 2 ∧
      Subgroup.IsComplement' (alternatingGroup (Fin n)) (Subgroup.zpowers t) := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  set t : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ with ht
  have hsign : Equiv.Perm.sign t = -1 := Equiv.Perm.sign_swap h01
  have htt : t * t = 1 := Equiv.swap_mul_self _ _
  have ht1 : t ≠ 1 := fun h => by
    rw [h, map_one] at hsign
    exact absurd hsign (by decide)
  have hu : ∀ u : ℤˣ, u = 1 ∨ u = -1 := Int.units_eq_one_or
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  let s : ℤˣ →* Equiv.Perm (Fin n) :=
    { toFun := fun u => if u = 1 then 1 else t
      map_one' := by simp
      map_mul' := fun a b => by
        rcases hu a with rfl | rfl <;> rcases hu b with rfl | rfl <;> simp [hne, htt] }
  refine ⟨⟨s, map_one s, by simp [s, hne], fun u => ?_⟩, hsign,
    orderOf_eq_prime (by rw [sq, htt]) ht1, ?_⟩
  · rcases hu u with rfl | rfl
    · simp [s]
    · simp [s, hne, hsign]
  · have hz : ∀ g ∈ Subgroup.zpowers t, g = 1 ∨ g = t := by
      rintro g ⟨k, rfl⟩
      have h2 : t ^ (2 : ℤ) = 1 := by rw [zpow_two, htt]
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left; simp [zpow_mul, h2]
      · right; simp [zpow_add, zpow_mul, h2]
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · rw [Subgroup.disjoint_def]
      intro g hg hgt
      rcases hz g hgt with h | h
      · exact h
      · rw [Equiv.Perm.mem_alternatingGroup, h, hsign] at hg
        exact absurd hg hne
    · apply Set.eq_univ_of_forall
      intro g
      rcases hu (Equiv.Perm.sign g) with h | h
      · exact ⟨g, Equiv.Perm.mem_alternatingGroup.2 h, 1, one_mem _, mul_one g⟩
      · refine ⟨g * t, Equiv.Perm.mem_alternatingGroup.2 ?_, t, Subgroup.mem_zpowers t, ?_⟩
        · rw [map_mul, h, hsign]; decide
        · show g * t * t = g
          rw [mul_assoc, htt, mul_one]

lemma split04b (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    ∃ d : Fˣ →* Matrix.GeneralLinearGroup (Fin n) F,
      (∀ a, (d a : Matrix (Fin n) (Fin n) F) =
        Matrix.diagonal (Pi.mulSingle (⟨0, by omega⟩ : Fin n) (a : F))) ∧
      (∀ a, Matrix.GeneralLinearGroup.det (d a) = a) ∧
      ∃ φ : Fˣ →* MulAut (Matrix.SpecialLinearGroup (Fin n) F),
        Nonempty (Matrix.SpecialLinearGroup (Fin n) F ⋊[φ] Fˣ ≃*
          Matrix.GeneralLinearGroup (Fin n) F) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let D : F →* Matrix (Fin n) (Fin n) F :=
    (Matrix.diagonalRingHom (Fin n) F).toMonoidHom.comp (MonoidHom.mulSingle (fun _ => F) i₀)
  let d : Fˣ →* Matrix.GeneralLinearGroup (Fin n) F := Units.map D
  have hd : ∀ a, Matrix.GeneralLinearGroup.det (d a) = a := by
    intro a
    apply Units.ext
    show (Matrix.diagonal (Pi.mulSingle i₀ (a : F))).det = (a : F)
    rw [Matrix.det_diagonal, Finset.prod_pi_mulSingle']
    simp
  refine ⟨d, fun a => rfl, hd, ?_⟩
  let ι : Matrix.SpecialLinearGroup (Fin n) F →* Matrix.GeneralLinearGroup (Fin n) F :=
    Matrix.SpecialLinearGroup.toGL
  have hι : Function.Injective ι := Matrix.SpecialLinearGroup.toGL_injective
  have hdetι : ∀ A, Matrix.GeneralLinearGroup.det (ι A) = 1 := fun A => by
    apply Units.ext
    exact A.2
  have hrange : ι.range = (Matrix.GeneralLinearGroup.det (n := Fin n) (R := F)).ker := by
    ext g
    constructor
    · rintro ⟨A, rfl⟩; exact hdetι A
    · intro hg
      have h1 : (g : Matrix (Fin n) (Fin n) F).det = 1 := congrArg Units.val hg
      exact ⟨⟨g, h1⟩, Units.ext rfl⟩
  have : ι.range.Normal := hrange ▸ inferInstance
  let e : Matrix.SpecialLinearGroup (Fin n) F ≃* ι.range := MonoidHom.ofInjective hι
  let ψ : Fˣ →* MulAut ι.range := (MulAut.conjNormal (H := ι.range)).comp d
  let φ : Fˣ →* MulAut (Matrix.SpecialLinearGroup (Fin n) F) :=
    (MulAut.congr e.symm).toMonoidHom.comp ψ
  have hφ : ∀ (a : Fˣ) (A), ι (φ a A) = d a * ι A * (d a)⁻¹ := by
    intro a A
    have h1 : e (φ a A) = ψ a (e A) := by
      show e (e.symm (ψ a (e.symm.symm A))) = ψ a (e A)
      simp
    have h2 := congrArg Subtype.val h1
    exact h2.trans (MulAut.conjNormal_apply (d a) (e A))
  let f : Matrix.SpecialLinearGroup (Fin n) F ⋊[φ] Fˣ →* Matrix.GeneralLinearGroup (Fin n) F :=
    SemidirectProduct.lift ι d (fun a => by
      refine MonoidHom.ext fun A => ?_
      show ι (φ a A) = d a * ι A * (d a)⁻¹
      exact hφ a A)
  have hf : ∀ x, f x = ι x.left * d x.right := fun x => rfl
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro x hx
    rw [hf] at hx
    have h2 := congrArg Matrix.GeneralLinearGroup.det hx
    rw [map_mul, hdetι, hd, one_mul, map_one] at h2
    rw [h2, map_one, mul_one] at hx
    have h3 : x.left = 1 := hι (by rw [hx, map_one])
    exact SemidirectProduct.ext h3 h2
  have hsur : Function.Surjective f := by
    intro g
    have hg : g * (d (Matrix.GeneralLinearGroup.det g))⁻¹ ∈ ι.range := by
      rw [hrange, MonoidHom.mem_ker, map_mul, map_inv, hd, mul_inv_cancel]
    obtain ⟨A, hA⟩ := hg
    refine ⟨⟨A, Matrix.GeneralLinearGroup.det g⟩, ?_⟩
    rw [hf]
    show ι A * d _ = g
    rw [hA, inv_mul_cancel_right]
  exact ⟨φ, ⟨MulEquiv.ofBijective f ⟨hinj, hsur⟩⟩⟩

/-- `x.grp.extensions.split-extensions.04.solution` -/
theorem split04 :
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let t : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      (∃ s : ℤˣ →* Equiv.Perm (Fin n), s 1 = 1 ∧ s (-1) = t ∧ ∀ u, Equiv.Perm.sign (s u) = u) ∧
      Equiv.Perm.sign t = -1 ∧ orderOf t = 2 ∧
        Subgroup.IsComplement' (alternatingGroup (Fin n)) (Subgroup.zpowers t)) ∧
    (∀ (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n),
      ∃ d : Fˣ →* Matrix.GeneralLinearGroup (Fin n) F,
        (∀ a, (d a : Matrix (Fin n) (Fin n) F) =
          Matrix.diagonal (Pi.mulSingle (⟨0, by omega⟩ : Fin n) (a : F))) ∧
        (∀ a, Matrix.GeneralLinearGroup.det (d a) = a) ∧
        ∃ φ : Fˣ →* MulAut (Matrix.SpecialLinearGroup (Fin n) F),
          Nonempty (Matrix.SpecialLinearGroup (Fin n) F ⋊[φ] Fˣ ≃*
            Matrix.GeneralLinearGroup (Fin n) F)) ∧
    ((¬ ∃ K : AddSubgroup ℚ, AddSubgroup.zmultiples (1 : ℚ) ⊓ K = ⊥ ∧
        AddSubgroup.zmultiples (1 : ℚ) ⊔ K = ⊤) ∧
      ¬ ∃ s : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) →+ ℚ,
        ∀ q, (s q : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = q) ∧
    (∀ n : ℕ, 2 ≤ n →
      (¬ ∃ K : AddSubgroup ℤ, AddSubgroup.zmultiples (n : ℤ) ⊓ K = ⊥ ∧
        AddSubgroup.zmultiples (n : ℤ) ⊔ K = ⊤) ∧
      ¬ ∃ s : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ) →+ ℤ,
        ∀ q, (s q : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = q) ∧
    (∀ H K : AddSubgroup ℚ, H ≠ ⊥ → K ≠ ⊥ → H ⊓ K ≠ ⊥) ∧
    (∀ H K : AddSubgroup ℤ, H ≠ ⊥ → K ≠ ⊥ → H ⊓ K ≠ ⊥) ∧
    (∀ H : AddSubgroup ℚ, H ≠ ⊥ → H ≠ ⊤ → ¬ ∃ K : AddSubgroup ℚ, H ⊓ K = ⊥ ∧ H ⊔ K = ⊤) ∧
    (∀ H : AddSubgroup ℤ, H ≠ ⊥ → H ≠ ⊤ → ¬ ∃ K : AddSubgroup ℤ, H ⊓ K = ⊥ ∧ H ⊔ K = ⊤) := by
  refine ⟨split04a, fun F _ n hn => split04b F n hn, ?_, ?_, rat_meet, int_meet,
    fun H h1 h2 => (not_splits_of_meet H h1 h2 rat_meet).1,
    fun H h1 h2 => (not_splits_of_meet H h1 h2 int_meet).1⟩
  · refine not_splits_of_meet _ (ne_bot_of_mem (AddSubgroup.mem_zmultiples (1 : ℚ)) one_ne_zero)
      (fun h => ?_) rat_meet
    have : (1 / 2 : ℚ) ∈ AddSubgroup.zmultiples (1 : ℚ) := h ▸ AddSubgroup.mem_top _
    obtain ⟨k, hk⟩ := this
    simp only [zsmul_eq_mul, mul_one] at hk
    have h2 : ((2 * k : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; rw [hk]; norm_num
    have := Int.cast_injective h2
    omega
  · intro n hn
    refine not_splits_of_meet _
      (ne_bot_of_mem (AddSubgroup.mem_zmultiples (n : ℤ)) (by omega)) (fun h => ?_) int_meet
    have : (1 : ℤ) ∈ AddSubgroup.zmultiples (n : ℤ) := h ▸ AddSubgroup.mem_top _
    rw [Int.mem_zmultiples_iff] at this
    have := Int.le_of_dvd one_pos this
    omega

/-! ### Exercise 5 -/

lemma split05a {G : Type*} [Group G] (N K M : Subgroup G) [N.Normal] [M.Normal]
    (h : Subgroup.IsComplement' N K) (hM : M ≤ N) :
    Subgroup.IsComplement' (N.map (QuotientGroup.mk' M)) (K.map (QuotientGroup.mk' M)) := by
  have : (N.map (QuotientGroup.mk' M)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective M)
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [Subgroup.disjoint_def]
    rintro x ⟨n, hn, rfl⟩ ⟨k, hk, hkn⟩
    have h1 : k⁻¹ * n ∈ M := QuotientGroup.eq.1 hkn
    have h2 : k ∈ N := by
      have := N.mul_mem hn (N.inv_mem (hM h1))
      simpa [mul_inv_rev] using this
    have h3 : k = 1 := Subgroup.disjoint_def.1 h.disjoint h2 hk
    rw [← hkn, h3, map_one]
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M x
    have hg : g ∈ (N : Set G) * (K : Set G) := by
      rw [h.mul_eq]; trivial
    obtain ⟨n, hn, k, hk, rfl⟩ := hg
    exact ⟨_, ⟨n, hn, rfl⟩, _, ⟨k, hk, rfl⟩, (map_mul _ n k).symm⟩

lemma split05b {G : Type*} [Group G] (N K K' : Subgroup G) [N.Normal]
    (h : Subgroup.IsComplement' N K) (h' : Subgroup.IsComplement' N K') :
    Nonempty (K ≃* K') := by
  have iso : ∀ L : Subgroup G, Subgroup.IsComplement' N L → Nonempty (L ≃* G ⧸ N) := by
    intro L hL
    refine ⟨MulEquiv.ofBijective ((QuotientGroup.mk' N).comp L.subtype) ⟨?_, ?_⟩⟩
    · rw [injective_iff_map_eq_one]
      intro a ha
      have : (a : G) ∈ N := (QuotientGroup.eq_one_iff _).1 ha
      exact Subtype.ext (Subgroup.disjoint_def.1 hL.disjoint this a.2)
    · intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
      have hg : g ∈ (N : Set G) * (L : Set G) := by
        rw [hL.mul_eq]; trivial
      obtain ⟨n, hn, l, hl, rfl⟩ := hg
      refine ⟨⟨l, hl⟩, ?_⟩
      show (QuotientGroup.mk' N) l = (QuotientGroup.mk' N) (n * l)
      rw [map_mul, show (QuotientGroup.mk' N) n = 1 from (QuotientGroup.eq_one_iff n).2 hn,
        one_mul]
  obtain ⟨e⟩ := iso K h
  obtain ⟨e'⟩ := iso K' h'
  exact ⟨e.trans e'.symm⟩

lemma split05c :
    let N := Subgroup.zpowers (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
    let K := Subgroup.zpowers (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))
    let K' := Subgroup.zpowers (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2))
    Subgroup.IsComplement' N K ∧ Subgroup.IsComplement' N K' ∧
      ¬ ∃ g, K.map (MulAut.conj g).toMonoidHom = K' := by
  intro N K K'
  have hz : ∀ a x : Multiplicative (ZMod 2 × ZMod 2), x ∈ Subgroup.zpowers a ↔ x = 1 ∨ x = a := by
    intro a x
    have ha : a * a = 1 := by
      have : ∀ a : Multiplicative (ZMod 2 × ZMod 2), a * a = 1 := by decide
      exact this a
    constructor
    · rintro ⟨k, rfl⟩
      have h2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two, ha]
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left; simp [zpow_mul, h2]
      · right; simp [zpow_add, zpow_mul, h2]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  have comp : ∀ a b : Multiplicative (ZMod 2 × ZMod 2),
      (∀ x, (x = 1 ∨ x = a) → (x = 1 ∨ x = b) → x = 1) →
      (∀ g, ∃ x, (x = 1 ∨ x = a) ∧ ∃ y, (y = 1 ∨ y = b) ∧ x * y = g) →
      Subgroup.IsComplement' (Subgroup.zpowers a) (Subgroup.zpowers b) := by
    intro a b h1 h2
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · rw [Subgroup.disjoint_def]
      intro x hx hy
      exact h1 x ((hz _ _).1 hx) ((hz _ _).1 hy)
    · apply Set.eq_univ_of_forall
      intro g
      obtain ⟨x, hx, y, hy, h⟩ := h2 g
      exact ⟨x, (hz _ _).2 hx, y, (hz _ _).2 hy, h⟩
  refine ⟨comp _ _ (by decide) (by decide), comp _ _ (by decide) (by decide), ?_⟩
  rintro ⟨g, hg⟩
  have : (MulAut.conj g).toMonoidHom = MonoidHom.id _ := by
    ext x
    all_goals simp
  rw [this, Subgroup.map_id] at hg
  have h1 : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) ∈ K' := hg ▸ Subgroup.mem_zpowers _
  exact absurd ((hz _ _).1 h1) (by decide)

abbrev C42 := Multiplicative (ZMod 4 × ZMod 2)

def N40 : Subgroup C42 := N42
def K02 : Subgroup C42 where
  carrier := {g | g.toAdd.1 = 0}
  one_mem' := rfl
  mul_mem' := by
    intro a b (ha : a.toAdd.1 = 0) (hb : b.toAdd.1 = 0)
    show a.toAdd.1 + b.toAdd.1 = 0
    rw [ha, hb, add_zero]
  inv_mem' := by
    intro a (ha : a.toAdd.1 = 0)
    show -a.toAdd.1 = 0
    rw [ha, neg_zero]

lemma split05d : Subgroup.IsComplement' N40 K02 := by
  · apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · rw [Subgroup.disjoint_def]
      intro x (hx : x.toAdd.2 = 0) (hy : x.toAdd.1 = 0)
      exact Multiplicative.toAdd.injective (Prod.ext hy hx)
    · apply Set.eq_univ_of_forall
      intro g
      refine ⟨Multiplicative.ofAdd (g.toAdd.1, 0), (rfl : (0 : ZMod 2) = 0),
        Multiplicative.ofAdd (0, g.toAdd.2), (rfl : (0 : ZMod 4) = 0), ?_⟩
      apply Multiplicative.toAdd.injective
      show (g.toAdd.1, (0 : ZMod 2)) + (0, g.toAdd.2) = g.toAdd
      ext <;> simp

lemma split05e :
    ¬ ∃ L : Subgroup (Subgroup.zpowers (Multiplicative.ofAdd (1, 1) : C42)),
      Subgroup.IsComplement' ((N40 ⊓ Subgroup.zpowers (Multiplicative.ofAdd (1, 1))).subgroupOf
        (Subgroup.zpowers (Multiplicative.ofAdd (1, 1)))) L := by
  · set h : C42 := Multiplicative.ofAdd (1, 1) with hh
    have ho : orderOf h = 4 := by
      rw [orderOf_eq_iff (by norm_num)]
      exact ⟨by decide, by decide⟩
    rintro ⟨L, hL⟩
    let H : Subgroup C42 := Subgroup.zpowers h
    let g : H := ⟨h, Subgroup.mem_zpowers h⟩
    have hgo : orderOf g = 4 := (Subgroup.orderOf_mk _ _).trans ho
    have hg2 : g ^ 2 ∈ (N40 ⊓ H).subgroupOf H := by
      refine ⟨?_, pow_mem (Subgroup.mem_zpowers h) 2⟩
      show ((h ^ 2 : C42)).toAdd.2 = 0
      rw [hh]; decide
    have hg21 : g ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
    have hg1 : g ∉ (N40 ⊓ H).subgroupOf H := by
      intro hm
      have : h.toAdd.2 = 0 := hm.1
      rw [hh] at this
      exact absurd this (by decide)
    obtain ⟨⟨⟨n, hn⟩, ⟨l, hl⟩⟩, hnl⟩ := hL.surjective g
    change n * l = g at hnl
    have hl1 : l ≠ 1 := fun e => by
      rw [e, mul_one] at hnl; exact hg1 (hnl ▸ hn)
    have hcomm : ∀ x y : H, x * y = y * x := fun x y => by
      have : ∀ x y : C42, x * y = y * x := fun x y => mul_comm x y
      exact Subtype.ext (this _ _)
    have hl2 : l ^ 2 ∈ (N40 ⊓ H).subgroupOf H := by
      refine ⟨?_, pow_mem l.2 2⟩
      obtain ⟨k, hk⟩ := l.2
      show ((l : C42) ^ 2).toAdd.2 = 0
      have : ∀ c : C42, (c ^ 2).toAdd.2 = 0 := by decide
      exact this _
    have hl2' : l ^ 2 = 1 :=
      Subgroup.disjoint_def.1 hL.disjoint hl2 (pow_mem hl 2)
    have : g ^ 2 ∈ L := by
      -- the only element of order two of the cyclic group `H` is `g ^ 2`
      have hlg : l = g ^ 2 := by
        obtain ⟨k, hk⟩ : l ∈ Subgroup.zpowers g := by
          obtain ⟨k, hk⟩ := l.2
          exact ⟨k, Subtype.ext (by simpa [g] using hk)⟩
        change g ^ k = l at hk
        have h4 : g ^ (4 : ℤ) = 1 := by
          have := pow_orderOf_eq_one g
          rw [hgo] at this
          exact_mod_cast this
        have h2k : (4 : ℤ) ∣ k * 2 := by
          have : g ^ (k * 2) = 1 := by
            rw [zpow_mul, hk]; exact_mod_cast hl2'
          have := orderOf_dvd_iff_zpow_eq_one.2 this
          rwa [hgo] at this
        obtain ⟨m, hm⟩ : (2 : ℤ) ∣ k := by omega
        rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
        · exfalso
          apply hl1
          rw [← hk, hm, show (2 : ℤ) * (2 * j) = 4 * j by ring, zpow_mul, h4, one_zpow]
        · rw [← hk, hm, show (2 : ℤ) * (2 * j + 1) = 4 * j + 2 by ring, zpow_add, zpow_mul, h4,
            one_zpow, one_mul]
          rfl
      exact hlg ▸ hl
    exact hg21 (Subgroup.disjoint_def.1 hL.disjoint hg2 this)

/-- `x.grp.extensions.split-extensions.05.solution` -/
theorem split05 :
    (∀ (G : Type*) [Group G] (N K M : Subgroup G) [N.Normal] [M.Normal],
      Subgroup.IsComplement' N K → M ≤ N →
      Subgroup.IsComplement' (N.map (QuotientGroup.mk' M)) (K.map (QuotientGroup.mk' M))) ∧
    (∀ (G : Type*) [Group G] (N K K' : Subgroup G) [N.Normal],
      Subgroup.IsComplement' N K → Subgroup.IsComplement' N K' → Nonempty (K ≃* K')) ∧
    (let N := Subgroup.zpowers (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
      let K := Subgroup.zpowers (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))
      let K' := Subgroup.zpowers (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2))
      N.Normal ∧ Subgroup.IsComplement' N K ∧ Subgroup.IsComplement' N K' ∧
      ¬ ∃ g, K.map (MulAut.conj g).toMonoidHom = K') ∧
    (let N : Subgroup C42 := Subgroup.zpowers (Multiplicative.ofAdd (1, 0))
      let K : Subgroup C42 := Subgroup.zpowers (Multiplicative.ofAdd (0, 1))
      let H : Subgroup C42 := Subgroup.zpowers (Multiplicative.ofAdd (1, 1))
      N.Normal ∧ Subgroup.IsComplement' N K ∧ IsCyclic H ∧ Nat.card H = 4 ∧
      (∀ g : C42, g ∈ N ⊓ H ↔ g = 1 ∨ g = Multiplicative.ofAdd (2, 0)) ∧
      Nat.card (N ⊓ H : Subgroup C42) = 2 ∧
      ¬ ∃ L : Subgroup H, Subgroup.IsComplement' ((N ⊓ H).subgroupOf H) L) := by
  refine ⟨fun G _ N K M _ _ => split05a N K M, fun G _ N K K' _ => split05b N K K', ?_, ?_⟩
  · intro N K K'
    exact ⟨inferInstance, split05c⟩
  · intro N K H
    have hN : N = N40 := by
      ext g
      constructor
      · rintro ⟨k, rfl⟩
        show (k • ((1, 0) : ZMod 4 × ZMod 2)).2 = 0
        simp
      · intro (hg : g.toAdd.2 = 0)
        refine ⟨(g.toAdd.1.val : ℤ), Multiplicative.toAdd.injective ?_⟩
        show ((g.toAdd.1.val : ℤ)) • ((1, 0) : ZMod 4 × ZMod 2) = g.toAdd
        ext <;> simp [hg]
    have hK : K = K02 := by
      ext g
      constructor
      · rintro ⟨k, rfl⟩
        show (k • ((0, 1) : ZMod 4 × ZMod 2)).1 = 0
        simp
      · intro (hg : g.toAdd.1 = 0)
        refine ⟨(g.toAdd.2.val : ℤ), Multiplicative.toAdd.injective ?_⟩
        show ((g.toAdd.2.val : ℤ)) • ((0, 1) : ZMod 4 × ZMod 2) = g.toAdd
        ext <;> simp [hg]
    have key : ∀ g : C42, g ∈ N ⊓ H ↔ g = 1 ∨ g = Multiplicative.ofAdd (2, 0) := by
      intro g
      rw [Subgroup.mem_inf, hN]
      constructor
      · rintro ⟨h2, ⟨k, rfl⟩⟩
        change (k • ((1, 1) : ZMod 4 × ZMod 2)).2 = 0 at h2
        have hk : (k : ZMod 2) = 0 := by simpa using h2
        obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).1 hk
        have hz : Multiplicative.ofAdd ((1, 1) : ZMod 4 × ZMod 2) ^ (((2 : ℕ) : ℤ) * m)
            = Multiplicative.ofAdd ((2, 0) : ZMod 4 × ZMod 2) ^ m := by
          rw [zpow_mul, zpow_natCast]; rfl
        change Multiplicative.ofAdd ((1, 1) : ZMod 4 × ZMod 2) ^ (((2 : ℕ) : ℤ) * m) = 1 ∨
          Multiplicative.ofAdd ((1, 1) : ZMod 4 × ZMod 2) ^ (((2 : ℕ) : ℤ) * m)
            = Multiplicative.ofAdd (2, 0)
        rw [hz]
        have h4 : Multiplicative.ofAdd ((2, 0) : ZMod 4 × ZMod 2) ^ (2 : ℤ) = 1 := by
          rw [zpow_two]; decide
        rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
        · left; rw [zpow_mul, h4, one_zpow]
        · right; rw [zpow_add, zpow_mul, h4, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact ⟨one_mem _, one_mem _⟩
        · refine ⟨(rfl : (0 : ZMod 2) = 0), ⟨2, ?_⟩⟩
          show Multiplicative.ofAdd ((1, 1) : ZMod 4 × ZMod 2) ^ (2 : ℤ) = _
          rw [zpow_two]; decide
    have hcard : Nat.card (N ⊓ H : Subgroup C42) = 2 := by
      have hs : ((N ⊓ H : Subgroup C42) : Set C42) = {1, Multiplicative.ofAdd (2, 0)} := by
        ext g; exact key g
      rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hs]
      exact Set.ncard_pair (by decide)
    have h1 := split05d
    have ho : orderOf (Multiplicative.ofAdd ((1, 1) : ZMod 4 × ZMod 2)) = 4 := by
      rw [orderOf_eq_iff (by norm_num)]
      exact ⟨by decide, by decide⟩
    refine ⟨inferInstance, by rw [hN, hK]; exact h1, inferInstance,
      by rw [Nat.card_zpowers, ho], key, hcard, ?_⟩
    rw [hN]
    exact split05e

/-! ### Exercise 6: `SL₂(F₃)` -/

abbrev SL23 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

/-- One spanning vector of each of the four lines of `F₃²`. -/
def rep (i : Fin 4) : Fin 2 → ZMod 3 := ![![1, 0], ![0, 1], ![1, 1], ![1, 2]] i

def lineOf (v : Fin 2 → ZMod 3) : Fin 4 :=
  if v 1 = 0 then 0 else if v 0 = 0 then 1 else if v 0 = v 1 then 2 else 3

lemma lineOf_spec : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ c : ZMod 3, c ≠ 0 ∧ v = c • rep (lineOf v) := by
  decide

lemma lineOf_smul : ∀ c : ZMod 3, c ≠ 0 → ∀ i : Fin 4, lineOf (c • rep i) = i := by decide

lemma rep_ne : ∀ i : Fin 4, rep i ≠ 0 := by decide

def actM (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (i : Fin 4) : Fin 4 := lineOf (M.mulVec (rep i))

lemma actM_mul (M N : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (hM : ∀ v, v ≠ 0 → M.mulVec v ≠ 0) (hN : ∀ v, v ≠ 0 → N.mulVec v ≠ 0) (i : Fin 4) :
    actM (M * N) i = actM M (actM N i) := by
  obtain ⟨c, hc, h⟩ := lineOf_spec _ (hN _ (rep_ne i))
  have h : N.mulVec (rep i) = c • rep (actM N i) := h
  obtain ⟨c', hc', h'⟩ := lineOf_spec _ (hM _ (rep_ne (actM N i)))
  have h' : M.mulVec (rep (actM N i)) = c' • rep (actM M (actM N i)) := h'
  have e : (M * N).mulVec (rep i) = (c * c') • rep (actM M (actM N i)) := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h', smul_smul]
  exact (congrArg lineOf e).trans (lineOf_smul _ (mul_ne_zero hc hc') _)

def act (A : SL23) (i : Fin 4) : Fin 4 := actM A.1 i

lemma act_one (i : Fin 4) : act 1 i = i := by
  have h : lineOf ((1 : ZMod 3) • rep i) = i := lineOf_smul 1 (by decide) i
  rw [one_smul] at h
  show lineOf ((1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).mulVec (rep i)) = i
  rw [Matrix.one_mulVec, h]

lemma mulVec_ne (A : SL23) (v : Fin 2 → ZMod 3) (hv : v ≠ 0) : A.1.mulVec v ≠ 0 := by
  intro h
  apply hv
  have hi : (A⁻¹).1 * A.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have := congrArg ((A⁻¹).1.mulVec) h
  rwa [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec, Matrix.mulVec_zero] at this

lemma act_mul (A B : SL23) (i : Fin 4) : act (A * B) i = act A (act B i) :=
  actM_mul A.1 B.1 (mulVec_ne A) (mulVec_ne B) i

def lines : SL23 →* Equiv.Perm (Fin 4) where
  toFun A :=
    { toFun := act A
      invFun := act A⁻¹
      left_inv := fun i => by rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := fun i => by rw [← act_mul, mul_inv_cancel, act_one] }
  map_one' := Equiv.ext act_one
  map_mul' A B := Equiv.ext (act_mul A B)

lemma card_SL23 : Fintype.card SL23 = 24 := by decide +kernel

lemma lines_ker : ∀ A : SL23, (∀ i, act A i = i) ↔ A = 1 ∨ A = -1 := by decide +kernel

lemma sq_one_SL23 : ∀ A : SL23, A * A = 1 → A = 1 ∨ A = -1 := by decide +kernel

lemma neg_one_ne : (-1 : SL23) ≠ 1 ∧ (-1 : SL23) * -1 = 1 := by decide +kernel

lemma mem_ker_lines (A : SL23) : A ∈ lines.ker ↔ A = 1 ∨ A = -1 := by
  rw [MonoidHom.mem_ker, ← lines_ker]
  exact Equiv.ext_iff

/-- `x.grp.extensions.split-extensions.06.solution` -/
theorem split06 :
    Nat.card SL23 = 24 ∧
    (∀ A : SL23, orderOf A = 2 ↔ A = -1) ∧
    (∀ A : SL23, A * -1 = -1 * A) ∧
    (∃ N : Subgroup SL23, ∃ _ : N.Normal, (N : Set SL23) = {1, -1} ∧ Nat.card N = 2 ∧
      Nonempty (SL23 ⧸ N ≃* alternatingGroup (Fin 4)) ∧
      ¬ ∃ K : Subgroup SL23, Subgroup.IsComplement' N K) ∧
    (∀ φ : alternatingGroup (Fin 4) →* MulAut (Multiplicative (ZMod 2)), φ = 1 ∧
      Nonempty (Multiplicative (ZMod 2) ⋊[φ] alternatingGroup (Fin 4) ≃*
        Multiplicative (ZMod 2) × alternatingGroup (Fin 4))) ∧
    Nat.card {g : Multiplicative (ZMod 2) × alternatingGroup (Fin 4) // orderOf g = 2} = 7 := by
  have hcard : Nat.card SL23 = 24 := by rw [Nat.card_eq_fintype_card, card_SL23]
  have hord : ∀ A : SL23, orderOf A = 2 ↔ A = -1 := by
    intro A
    rw [orderOf_eq_prime_iff, sq]
    constructor
    · rintro ⟨h1, h2⟩
      exact (sq_one_SL23 A h1).resolve_left h2
    · rintro rfl
      exact ⟨neg_one_ne.2, neg_one_ne.1⟩
  have hset : (lines.ker : Set SL23) = {1, -1} := by
    ext A; exact mem_ker_lines A
  have hker : Nat.card lines.ker = 2 := by
    have := Set.ncard_pair neg_one_ne.1.symm
    rw [← hset] at this
    exact this
  have hrange : lines.range = alternatingGroup (Fin 4) := by
    apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    have h1 : Nat.card lines.range = 12 := by
      have h := lines.ker.card_mul_index
      rw [hker, hcard, Subgroup.index_ker] at h
      omega
    have h2 := lines.range.card_mul_index
    rw [h1, Nat.card_perm, Nat.card_fin] at h2
    have : (4 : ℕ).factorial = 24 := rfl
    omega
  have e : SL23 ⧸ lines.ker ≃* alternatingGroup (Fin 4) :=
    (QuotientGroup.quotientKerEquivRange lines).trans (MulEquiv.subgroupCongr hrange)
  have hcentral : ∀ A : SL23, A * -1 = -1 * A := fun A => by rw [mul_neg_one, neg_one_mul]
  refine ⟨hcard, hord, hcentral, ⟨lines.ker, inferInstance, hset, hker, ⟨e⟩, ?_⟩, ?_, ?_⟩
  · rintro ⟨K, hK⟩
    obtain ⟨eK⟩ := split05b lines.ker K K hK hK
    have iso : Nonempty (K ≃* SL23 ⧸ lines.ker) := by
      refine ⟨MulEquiv.ofBijective ((QuotientGroup.mk' lines.ker).comp K.subtype) ⟨?_, ?_⟩⟩
      · rw [injective_iff_map_eq_one]
        intro a ha
        have : (a : SL23) ∈ lines.ker := (QuotientGroup.eq_one_iff _).1 ha
        exact Subtype.ext (Subgroup.disjoint_def.1 hK.disjoint this a.2)
      · intro x
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective lines.ker x
        have hg : g ∈ (lines.ker : Set SL23) * (K : Set SL23) := by
          rw [hK.mul_eq]; trivial
        obtain ⟨n, hn, l, hl, rfl⟩ := hg
        refine ⟨⟨l, hl⟩, ?_⟩
        show (QuotientGroup.mk' lines.ker) l = (QuotientGroup.mk' lines.ker) (n * l)
        rw [map_mul, show (QuotientGroup.mk' lines.ker) n = 1 from
          (QuotientGroup.eq_one_iff n).2 hn, one_mul]
    obtain ⟨f⟩ := iso
    have hv : ∃ v : alternatingGroup (Fin 4), orderOf v = 2 := by
      refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 2 3, ?_⟩, ?_⟩
      · rw [Equiv.Perm.mem_alternatingGroup]; decide
      · rw [Subgroup.orderOf_mk]
        exact orderOf_eq_prime (by decide) (by decide)
    obtain ⟨v, hv⟩ := hv
    set k : K := (f.trans e).symm v with hk
    have hko : orderOf (k : SL23) = 2 := by
      rw [Subgroup.orderOf_coe, hk, MulEquiv.orderOf_eq, hv]
    have hk1 : (k : SL23) = -1 := (hord _).1 hko
    have hN : (-1 : SL23) ∈ lines.ker := (mem_ker_lines _).2 (Or.inr rfl)
    exact neg_one_ne.1 (Subgroup.disjoint_def.1 hK.disjoint hN (hk1 ▸ k.2))
  · intro φ
    have hsub : ∀ x y : MulAut (Multiplicative (ZMod 2)), x = y := by
      intro x y
      apply MulEquiv.ext
      intro c
      have h : ∀ c : Multiplicative (ZMod 2), c ≠ 1 → c = Multiplicative.ofAdd 1 := by decide
      by_cases hc : c = 1
      · rw [hc, map_one, map_one]
      · rw [h _ ((MulEquiv.map_ne_one_iff x).2 hc), h _ ((MulEquiv.map_ne_one_iff y).2 hc)]
    have hφ : φ = 1 := MonoidHom.ext fun a => hsub _ _
    subst hφ
    exact ⟨rfl, ⟨SemidirectProduct.mulEquivProd⟩⟩
  · have h : ∀ g : Multiplicative (ZMod 2) × alternatingGroup (Fin 4),
        orderOf g = 2 ↔ g * g = 1 ∧ g ≠ 1 := fun g => by rw [orderOf_eq_prime_iff, sq]
    rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
    decide +kernel

/-! ### Exercise 7: the flawed splitting of `Q₈` -/

abbrev Q8 := QuaternionGroup 2

def Z8 : Subgroup Q8 := toSub {1, QuaternionGroup.a 2} (by unfold IsSub; decide)

instance : Z8.Normal :=
  ⟨fun n hn g => by
    have h : ∀ g : Q8, ∀ n ∈ ({1, QuaternionGroup.a 2} : Finset Q8),
        g * n * g⁻¹ ∈ ({1, QuaternionGroup.a 2} : Finset Q8) := by decide
    exact h g n hn⟩

lemma mem_Z8 (g : Q8) : g ∈ Z8 ↔ g = 1 ∨ g = QuaternionGroup.a 2 := by
  show g ∈ ({1, QuaternionGroup.a 2} : Finset Q8) ↔ _
  simp

instance : DecidablePred (· ∈ Z8) := fun g => decidable_of_iff _ (mem_Z8 g).symm

lemma complement_of_section {G Q : Type*} [Group G] [Group Q] (π : G →* Q) (s : Q →* G)
    (hs : ∀ x, π (s x) = x) : Subgroup.IsComplement' π.ker s.range := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [Subgroup.disjoint_def]
    rintro g hg ⟨x, rfl⟩
    have : x = 1 := by rw [← hs x]; exact hg
    rw [this, map_one]
  · apply Set.eq_univ_of_forall
    intro g
    refine ⟨g * (s (π g))⁻¹, ?_, s (π g), ⟨_, rfl⟩, by simp⟩
    show π (g * (s (π g))⁻¹) = 1
    rw [map_mul, map_inv, hs, mul_inv_cancel]

lemma no_complement_Z8 : ¬ ∃ K : Subgroup Q8, Subgroup.IsComplement' Z8 K := by
  rintro ⟨K, hK⟩
  have hZ : Nat.card Z8 = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have h := hK.card_mul_card
  have hG : Nat.card Q8 = 8 := by rw [Nat.card_eq_fintype_card]; decide
  rw [hZ, hG] at h
  have hK1 : K ≠ ⊥ := fun e => by
    rw [e, Subgroup.card_bot] at h; omega
  obtain ⟨g, hg, hg1⟩ := K.bot_or_exists_ne_one.resolve_left hK1
  have key : ∀ g : Q8, g ≠ 1 → QuaternionGroup.a 2 = g ∨ QuaternionGroup.a 2 = g * g := by decide
  have h2 : (QuaternionGroup.a 2 : Q8) ∈ K := by
    rcases key g hg1 with h | h
    · exact h ▸ hg
    · exact h ▸ K.mul_mem hg hg
  have h3 := Subgroup.disjoint_def.1 hK.disjoint ((mem_Z8 _).2 (Or.inr rfl)) h2
  exact absurd h3 (by decide)

open QuaternionGroup in
/-- `x.grp.extensions.split-extensions.07.solution`. Here `a 1` is `i`, `xa 0` is `j`, their product
is `k` and `a 2` is `-1`. -/
theorem split07 :
    let i : Q8 := a 1
    let j : Q8 := xa 0
    let k : Q8 := i * j
    let π := QuotientGroup.mk' Z8
    -- step (1)
    ((∀ g : Q8, g ^ 2 ∈ Z8) ∧ Nat.card (Q8 ⧸ Z8) = 4 ∧ (∀ y : Q8 ⧸ Z8, y ^ 2 = 1) ∧
      π i ≠ 1 ∧ π j ≠ 1 ∧ π i ≠ π j ∧ π i * π j ≠ 1 ∧ π i * π j = π j * π i) ∧
    -- steps (2), (3) and the failure of step (4)
    (∃ s : Q8 ⧸ Z8 → Q8, s 1 = 1 ∧ s (π i) = i ∧ s (π j) = j ∧ s (π i * π j) = k ∧
      (∀ y, π (s y) = y) ∧ s (π i) * s (π i) = a 2 ∧ s (π i) * s (π i) ≠ s (π i * π i) ∧
      ¬ ∀ y z, s (y * z) = s y * s z) ∧
    -- step (5) follows from step (4)
    (∀ s : Q8 ⧸ Z8 →* Q8, (∀ y, π (s y) = y) → Subgroup.IsComplement' Z8 s.range) ∧
    (¬ ∃ H : Subgroup Q8, (H : Set Q8) = {1, i, j, k}) ∧
    -- no repair
    (∀ g : Q8, g ∉ Z8 → orderOf g = 4) ∧
    (¬ ∃ K : Subgroup Q8, Subgroup.IsComplement' Z8 K) ∧
    (¬ ∃ s : Q8 ⧸ Z8 →* Q8, ∀ y, π (s y) = y) := by
  intro i j k π
  have hsq : ∀ g : Q8, g ^ 2 ∈ Z8 := by decide
  have hmk : ∀ g h : Q8, π g = π h ↔ g⁻¹ * h ∈ Z8 := fun g h => QuotientGroup.eq
  have h1 : ∀ g : Q8, π g = 1 ↔ g ∈ Z8 := fun g => QuotientGroup.eq_one_iff g
  have hi1 : π i ≠ 1 := by rw [Ne, h1]; decide
  have hj1 : π j ≠ 1 := by rw [Ne, h1]; decide
  have hij : π i ≠ π j := by rw [Ne, hmk]; decide
  have hk1 : π i * π j ≠ 1 := by rw [← map_mul, Ne, h1]; decide
  have hcomm : π i * π j = π j * π i := by rw [← map_mul, ← map_mul, hmk]; decide
  have hi2 : π i * π i = 1 := by rw [← map_mul, h1]; decide
  have hki : π i * π j ≠ π i := fun h => hj1 (mul_eq_left.1 h)
  have hkj : π i * π j ≠ π j := fun h => hi1 (mul_eq_right.1 h)
  have hcard : Nat.card (Q8 ⧸ Z8) = 4 := by
    have h := Z8.card_mul_index
    have hZ : Nat.card Z8 = 2 := by rw [Nat.card_eq_fintype_card]; decide
    have hG : Nat.card Q8 = 8 := by rw [Nat.card_eq_fintype_card]; decide
    rw [hZ, hG] at h
    change Z8.index = 4
    omega
  have hcompl : ∀ s : Q8 ⧸ Z8 →* Q8, (∀ y, π (s y) = y) → Subgroup.IsComplement' Z8 s.range := by
    intro s hs
    have := complement_of_section π s hs
    rwa [show π.ker = Z8 from QuotientGroup.ker_mk' Z8] at this
  refine ⟨⟨hsq, hcard, ?_, hi1, hj1, hij, hk1, hcomm⟩, ?_, hcompl, ?_, ?_, no_complement_Z8, ?_⟩
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z8 y
    rw [← map_pow]
    exact (h1 _).2 (hsq g)
  · classical
    let s : Q8 ⧸ Z8 → Q8 := fun y =>
      if y = 1 then 1 else if y = π i then i else if y = π j then j else k
    have s1 : s 1 = 1 := by simp [s]
    have si : s (π i) = i := by simp [s, hi1]
    have sj : s (π j) = j := by simp [s, hj1, hij.symm]
    have sk : s (π i * π j) = k := by simp [s, hk1, hki, hkj]
    have hii : s (π i) * s (π i) = a 2 := by rw [si]; decide
    have hne : s (π i) * s (π i) ≠ s (π i * π i) := by rw [hii, hi2, s1]; decide
    refine ⟨s, s1, si, sj, sk, ?_, hii, hne, fun h => hne (h _ _).symm⟩
    intro y
    have hall : y = 1 ∨ y = π i ∨ y = π j ∨ y = π i * π j := by
      have : Fintype (Q8 ⧸ Z8) := Fintype.ofFinite _
      have hu : ({1, π i, π j, π i * π j} : Finset (Q8 ⧸ Z8)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [← Nat.card_eq_fintype_card, hcard]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hkj.symm
        · simp [hij, hki.symm]
        · simp [hi1.symm, hj1.symm, hk1.symm]
      have := Finset.mem_univ y
      rw [← hu] at this
      simpa using this
    rcases hall with rfl | rfl | rfl | rfl
    · rw [s1, map_one]
    · rw [si]
    · rw [sj]
    · rw [sk, map_mul]
  · rintro ⟨H, hH⟩
    have hi : i ∈ H := by rw [← SetLike.mem_coe, hH]; simp
    have h2 : i * i ∈ (H : Set Q8) := H.mul_mem hi hi
    rw [hH] at h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
    revert h2
    show ¬ (i * i = 1 ∨ i * i = i ∨ i * i = j ∨ i * i = i * j)
    decide
  · intro g hg
    have h : ∀ g : Q8, g ∉ Z8 → g ^ 2 ≠ 1 ∧ g ^ 4 = 1 := by decide
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using (h g hg).1)
      (by simpa using (h g hg).2)
  · rintro ⟨s, hs⟩
    exact no_complement_Z8 ⟨_, hcompl s hs⟩

/-! ### Exercise 16 of the Schur centre page: the groups `G_d` -/

section Schur

variable (d : ℕ)

/-- The index set `i < j` of the basis `e_ij`. -/
abbrev Pairs := {p : Fin d × Fin d // p.1 < p.2}
abbrev V := Fin d → ZMod 2
abbrev W := Pairs d → ZMod 2

/-- The group `G_d`. -/
@[ext] structure Gd where
  v : V d
  w : W d

variable {d}

def cocycle (v v' : V d) : W d := fun p => v p.1.1 * v' p.1.2

lemma cocycle_add_left (a b c : V d) : cocycle (a + b) c = cocycle a c + cocycle b c := by
  funext p; simp [cocycle, add_mul]

lemma cocycle_add_right (a b c : V d) : cocycle a (b + c) = cocycle a b + cocycle a c := by
  funext p; simp [cocycle, mul_add]

@[simp] lemma cocycle_zero_left (a : V d) : cocycle 0 a = 0 := by funext p; simp [cocycle]
@[simp] lemma cocycle_zero_right (a : V d) : cocycle a 0 = 0 := by funext p; simp [cocycle]

lemma two_zmod {ι : Type*} (a : ι → ZMod 2) : a + a = 0 := by
  funext i
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  exact this _

instance : Mul (Gd d) := ⟨fun x y => ⟨x.v + y.v, x.w + y.w + cocycle x.v y.v⟩⟩
instance : One (Gd d) := ⟨⟨0, 0⟩⟩
instance : Inv (Gd d) := ⟨fun x => ⟨x.v, x.w + cocycle x.v x.v⟩⟩

@[simp] lemma mul_v (x y : Gd d) : (x * y).v = x.v + y.v := rfl
@[simp] lemma mul_w (x y : Gd d) : (x * y).w = x.w + y.w + cocycle x.v y.v := rfl
@[simp] lemma one_v : (1 : Gd d).v = 0 := rfl
@[simp] lemma one_w : (1 : Gd d).w = 0 := rfl

instance : Group (Gd d) :=
  Group.ofLeftAxioms
    (fun a b c => by
      ext1
      · simp [add_assoc]
      · simp only [mul_v, mul_w, cocycle_add_left, cocycle_add_right]; abel)
    (fun a => by
      ext1
      · simp
      · simp)
    (fun a => by
      ext1
      · show a.v + a.v = 0
        exact two_zmod _
      · show a.w + cocycle a.v a.v + a.w + cocycle a.v a.v = 0
        have : a.w + cocycle a.v a.v + a.w + cocycle a.v a.v
            = (a.w + a.w) + (cocycle a.v a.v + cocycle a.v a.v) := by abel
        rw [this, two_zmod, two_zmod, add_zero])

/-- `v_i v'_j + v_j v'_i`. -/
def wedge (v v' : V d) : W d := fun p => v p.1.1 * v' p.1.2 + v p.1.2 * v' p.1.1

lemma commutator_eq (x y : Gd d) : ⁅x, y⁆ = ⟨0, wedge x.v y.v⟩ := by
  have h : x * y = ⟨0, wedge x.v y.v⟩ * (y * x) := by
    ext1
    · simp [add_comm]
    · funext p
      simp only [mul_v, mul_w, cocycle_zero_left, Pi.add_apply, Pi.zero_apply, wedge, cocycle]
      generalize x.w p = a, y.w p = b, x.v p.1.1 = c, y.v p.1.2 = e, x.v p.1.2 = f,
        y.v p.1.1 = g
      revert a b c e f g
      decide
  rw [commutatorElement_def]
  calc x * y * x⁻¹ * y⁻¹ = (x * y) * (y * x)⁻¹ := by group
    _ = _ := by rw [h, mul_inv_cancel_right]

/-- The central subgroup `0 × W_d`. -/
def Wsub : Subgroup (Gd d) where
  carrier := {x | x.v = 0}
  one_mem' := rfl
  mul_mem' := by
    intro a b (ha : a.v = 0) (hb : b.v = 0)
    show a.v + b.v = 0
    rw [ha, hb, add_zero]
  inv_mem' := fun ha => ha

lemma mem_Wsub (x : Gd d) : x ∈ (Wsub : Subgroup (Gd d)) ↔ x.v = 0 := Iff.rfl

lemma Wsub_le_center : (Wsub : Subgroup (Gd d)) ≤ Subgroup.center (Gd d) := by
  intro x hx
  rw [mem_Wsub] at hx
  rw [Subgroup.mem_center_iff]
  intro g
  ext1
  · simp [add_comm]
  · simp [hx, add_comm]

lemma exists_ne_fin (hd : 2 ≤ d) (i : Fin d) : ∃ k : Fin d, k ≠ i := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  exact exists_ne i

lemma wedge_apply_single (v : V d) {i k : Fin d} (h : i ≠ k) (p : Pairs d)
    (hp : p.1 = (i, k) ∨ p.1 = (k, i)) : wedge v (Pi.single k 1) p = v i := by
  rcases hp with hp | hp <;> simp [wedge, hp, h]

lemma center_eq (hd : 2 ≤ d) : Subgroup.center (Gd d) = Wsub := by
  refine le_antisymm (fun x hx => ?_) Wsub_le_center
  rw [mem_Wsub]
  funext i
  obtain ⟨k, hk⟩ := exists_ne_fin hd i
  have hc : wedge x.v (Pi.single k 1) = 0 := by
    have h1 : ⁅x, (⟨Pi.single k 1, 0⟩ : Gd d)⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.2 ((Subgroup.mem_center_iff.1 hx _).symm)
    rw [commutator_eq] at h1
    exact congrArg Gd.w h1
  rcases lt_or_gt_of_ne hk.symm with h | h
  · have := congrFun hc ⟨(i, k), h⟩
    rwa [wedge_apply_single x.v hk.symm _ (Or.inl rfl)] at this
  · have := congrFun hc ⟨(k, i), h⟩
    rwa [wedge_apply_single x.v hk.symm _ (Or.inr rfl)] at this

lemma commutator_eq_Wsub : commutator (Gd d) = Wsub := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [commutator_eq, mem_Wsub]
  · intro x (hx : x.v = 0)
    have gen : ∀ p : Pairs d, ∀ c : ZMod 2, (⟨0, Pi.single p c⟩ : Gd d) ∈ commutator (Gd d) := by
      intro p c
      have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      rcases h01 c with rfl | rfl
      · rw [Pi.single_zero]; exact one_mem _
      · have e : ⁅(Gd.mk (Pi.single p.1.1 1) 0 : Gd d), Gd.mk (Pi.single p.1.2 1) 0⁆
            = Gd.mk 0 (Pi.single p 1) := by
          rw [commutator_eq]
          congr 1
          funext q
          have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
          have hq := q.2
          have hp := p.2
          by_cases h : q = p
          · subst h
            simp [wedge, hne]
          · rw [Pi.single_eq_of_ne h]
            have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨a, b⟩ =>
              h (Subtype.ext (Prod.ext a b))
            have h2 : ¬ (q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := fun ⟨a, b⟩ => by
              rw [a, b] at hq
              exact lt_asymm hq hp
            have t1 : (Pi.single p.1.1 1 : V d) q.1.1 * (Pi.single p.1.2 1 : V d) q.1.2 = 0 := by
              by_cases a : q.1.1 = p.1.1
              · rw [Pi.single_eq_of_ne (fun b => h1 ⟨a, b⟩), mul_zero]
              · rw [Pi.single_eq_of_ne a, zero_mul]
            have t2 : (Pi.single p.1.1 1 : V d) q.1.2 * (Pi.single p.1.2 1 : V d) q.1.1 = 0 := by
              by_cases a : q.1.2 = p.1.1
              · rw [Pi.single_eq_of_ne (fun b => h2 ⟨a, b⟩), mul_zero]
              · rw [Pi.single_eq_of_ne a, zero_mul]
            show _ + _ = (0 : ZMod 2)
            rw [t1, t2, add_zero]
        rw [← e]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    let K : AddSubgroup (W d) :=
      { carrier := {w | (⟨0, w⟩ : Gd d) ∈ commutator (Gd d)}
        zero_mem' := one_mem (commutator (Gd d))
        add_mem' := by
          intro a b ha hb
          have e : (⟨0, a⟩ : Gd d) * ⟨0, b⟩ = ⟨0, a + b⟩ := by ext1 <;> simp
          show _ ∈ commutator (Gd d)
          rw [← e]; exact mul_mem ha hb
        neg_mem' := by
          intro a ha
          have e : -a = a := neg_eq_of_add_eq_zero_left (two_zmod a)
          rwa [e] }
    have : x.w ∈ K := by
      rw [← Finset.univ_sum_single x.w]
      exact sum_mem fun p _ => gen p _
    have e : x = ⟨0, x.w⟩ := by ext1 <;> simp [hx]
    rw [e]; exact this

def WsubEquiv : (Wsub : Subgroup (Gd d)) ≃ W d where
  toFun x := x.1.w
  invFun w := ⟨⟨0, w⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext
    ext1
    · exact (x.2 : x.1.v = 0).symm
    · rfl
  right_inv _ := rfl

def prodEquiv : Gd d ≃ V d × W d where
  toFun x := (x.v, x.w)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (Gd d) := Finite.of_equiv _ (prodEquiv (d := d)).symm

lemma card_Pairs : Fintype.card (Pairs d) = d * (d - 1) / 2 := by
  have e : Pairs d ≃ Σ j : Fin d, Fin j.1 :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1.1, p.2⟩⟩
      invFun := fun q => ⟨(⟨q.2.1, q.2.2.trans q.1.2⟩, q.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]

lemma card_W : Nat.card (W d) = 2 ^ (d * (d - 1) / 2) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, card_Pairs]

lemma card_commutator : Nat.card (commutator (Gd d)) = 2 ^ (d * (d - 1) / 2) := by
  rw [commutator_eq_Wsub, Nat.card_congr WsubEquiv, card_W]

lemma index_center (hd : 2 ≤ d) : (Subgroup.center (Gd d)).index = 2 ^ d := by
  have h := (Subgroup.center (Gd d)).card_mul_index
  rw [center_eq hd, Nat.card_congr WsubEquiv, Nat.card_congr prodEquiv, Nat.card_prod] at h
  rw [center_eq hd]
  have hV : Nat.card (V d) = 2 ^ d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hV, mul_comm (2 ^ d)] at h
  have hW : 0 < Nat.card (W d) := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hW h

/-! #### Counting the commutators -/

def Good (p : V d × V d) : Prop := p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2

lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

lemma wedge_ne_zero {v v' : V d} (h : Good (v, v')) : wedge v v' ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  intro hw
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
  have hi1 : v i = 1 := (zmod2_cases _).resolve_left hi
  have all : ∀ j, v' j = v j * v' i := by
    intro j
    rcases lt_trichotomy i j with h | h | h
    · have := congrFun hw ⟨(i, j), h⟩
      simp only [wedge, hi1, one_mul, Pi.zero_apply] at this
      have k : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact k _ _ this
    · subst h; rw [hi1, one_mul]
    · have := congrFun hw ⟨(j, i), h⟩
      simp only [wedge, hi1, Pi.zero_apply] at this
      have k : ∀ a b : ZMod 2, b + 1 * a = 0 → a = b := by decide
      exact k _ _ this
  rcases zmod2_cases (v' i) with h0 | h0
  · exact h2 (funext fun j => by rw [all j, h0, mul_zero]; rfl)
  · exact h3 (funext fun j => by rw [all j, h0, mul_one])

lemma good_of_wedge_ne_zero {v v' : V d} (h : wedge v v' ≠ 0) : Good (v, v') := by
  refine ⟨fun e => h ?_, fun e => h ?_, fun e => h ?_⟩
  · dsimp only at e; subst e; funext p; simp [wedge]
  · dsimp only at e; subst e; funext p; simp [wedge]
  · dsimp only at e; subst e; funext p
    have : ∀ a b : ZMod 2, a * b + b * a = 0 := by decide
    exact this _ _

/-- The six ordered bases of the plane spanned by `v`, `v'`. -/
def six (v v' : V d) : Finset (V d × V d) :=
  {(v, v'), (v', v), (v, v + v'), (v + v', v), (v', v + v'), (v + v', v')}

lemma add_facts {v v' : V d} (h : Good (v, v')) :
    v + v' ≠ 0 ∧ v + v' ≠ v ∧ v + v' ≠ v' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e => h3 ?_, fun e => h2 (add_eq_left.1 e), fun e => h1 (add_eq_right.1 e)⟩
  have := congrArg (· + v') e
  simpa [add_assoc, two_zmod] using this

lemma card_six {v v' : V d} (h : Good (v, v')) : (six v v').card = 6 := by
  obtain ⟨a1, a2, a3⟩ := add_facts h
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  unfold six
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
  simp [h3, h3.symm, a2, a2.symm, a3, a3.symm]

lemma wedge_six {v v' : V d} {p : V d × V d} (hp : p ∈ six v v') :
    wedge p.1 p.2 = wedge v v' := by
  simp only [six, Finset.mem_insert, Finset.mem_singleton] at hp
  funext q
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [wedge, Pi.add_apply] <;>
    generalize v q.1.1 = x, v q.1.2 = y, v' q.1.1 = z, v' q.1.2 = t <;>
    revert x y z t <;> decide

/-- The full symmetric matrix of a wedge. -/
lemma wedge_full {v v' u u' : V d} (h : wedge v v' = wedge u u') (i j : Fin d) :
    v i * v' j + v j * v' i = u i * u' j + u j * u' i := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact congrFun h ⟨(i, j), hij⟩
  · subst hij
    have : ∀ a b : ZMod 2, a * b + a * b = 0 := by decide
    rw [this, this]
  · have := congrFun h ⟨(j, i), hij⟩
    simp only [wedge] at this
    rwa [add_comm (v i * _), add_comm (u i * _)]

/-- The plane is recovered from the wedge. -/
lemma span_of_wedge {v v' u u' : V d} (h : wedge v v' = wedge u u') (hg : Good (v, v')) :
    (∃ a b : ZMod 2, v = a • u + b • u') ∧ (∃ a b : ZMod 2, v' = a • u + b • u') := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (wedge_ne_zero hg)
  have h1 : v p.1.1 * v' p.1.2 + v p.1.2 * v' p.1.1 = 1 := (zmod2_cases _).resolve_left hp
  set i := p.1.1
  set j := p.1.2
  have row : ∀ i k : Fin d, v i * v' k + v' i * v k = u i * u' k + u' i * u k := by
    intro i k
    linear_combination wedge_full h i k
  have hv : ∀ k, v k = v j * (u i * u' k + u' i * u k) + v i * (u j * u' k + u' j * u k) := by
    intro k
    rw [← row i k, ← row j k]
    have key : ∀ a b c e x y : ZMod 2, a * e + b * c = 1 →
        x = b * (a * y + c * x) + a * (b * y + e * x) := by decide
    exact key _ _ _ _ _ _ h1
  have hv' : ∀ k, v' k = v' j * (u i * u' k + u' i * u k) + v' i * (u j * u' k + u' j * u k) := by
    intro k
    rw [← row i k, ← row j k]
    have key : ∀ a b c e x y : ZMod 2, a * e + b * c = 1 →
        y = e * (a * y + c * x) + c * (b * y + e * x) := by decide
    exact key _ _ _ _ _ _ h1
  constructor
  · refine ⟨v j * u' i + v i * u' j, v j * u i + v i * u j, funext fun k => ?_⟩
    rw [hv k]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · refine ⟨v' j * u' i + v' i * u' j, v' j * u i + v' i * u j, funext fun k => ?_⟩
    rw [hv' k]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma comb (u u' : V d) (a b : ZMod 2) :
    a • u + b • u' = 0 ∨ a • u + b • u' = u ∨ a • u + b • u' = u' ∨ a • u + b • u' = u + u' := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp

lemma wedge_eq_iff_mem_six {v v' u u' : V d} (hg : Good (v, v')) :
    wedge u u' = wedge v v' ↔ (u, u') ∈ six v v' := by
  refine ⟨fun h => ?_, fun h => wedge_six h⟩
  have hg' : Good (u, u') := good_of_wedge_ne_zero (h ▸ wedge_ne_zero hg)
  obtain ⟨⟨a, b, hu⟩, ⟨c, e, hu'⟩⟩ := span_of_wedge h hg'
  obtain ⟨h1, h2, h3⟩ := hg'
  dsimp only at h1 h2 h3
  have m : ∀ x : V d, (∃ a b : ZMod 2, x = a • v + b • v') → x ≠ 0 →
      x = v ∨ x = v' ∨ x = v + v' := by
    rintro x ⟨a, b, rfl⟩ hx
    exact (comb v v' a b).resolve_left hx
  have mu := m u ⟨a, b, hu⟩ h1
  have mu' := m u' ⟨c, e, hu'⟩ h2
  simp only [six, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases mu with rfl | rfl | rfl <;> rcases mu' with rfl | rfl | rfl <;>
    first
    | exact absurd rfl h3
    | simp

variable (d) in
/-- The set of commutators of `G_d`. -/
def comms : Set (Gd d) := {g | ∃ x y : Gd d, ⁅x, y⁆ = g}

variable (d) in
abbrev Planes := {P : Submodule (ZMod 2) (V d) // Module.finrank (ZMod 2) P = 2}

lemma mem_span2 (v v' x : V d) :
    x ∈ Submodule.span (ZMod 2) ({v, v'} : Set (V d)) ↔ x = 0 ∨ x = v ∨ x = v' ∨ x = v + v' := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩; exact comb v v' a b
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp⟩

lemma card_plane (P : Submodule (ZMod 2) (V d)) (hP : Module.finrank (ZMod 2) P = 2) :
    Nat.card P = 4 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hP, Nat.card_zmod]
  norm_num

lemma finrank_span_good {v v' : V d} (hg : Good (v, v')) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v, v'} : Set (V d))) = 2 := by
  have h1 := hg.1
  have h2 := hg.2.1
  have h3 := hg.2.2
  dsimp only at h1 h2 h3
  have hli : LinearIndependent (ZMod 2) ![v, v'] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp [h2] at h
    · simp [h1] at h
    · rw [one_smul, one_smul] at h
      exact absurd (by simpa [add_assoc, two_zmod] using congrArg (· + v') h) h3
  have := finrank_span_eq_card hli
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at this

lemma exists_good_of_plane (P : Planes d) :
    ∃ v v' : V d, Good (v, v') ∧ Submodule.span (ZMod 2) ({v, v'} : Set (V d)) = P.1 := by
  obtain ⟨P, hP⟩ := P
  have hc := card_plane P hP
  have pick : ∀ a b : P, ∃ x : P, x ≠ a ∧ x ≠ b := by
    intro a b
    by_contra h
    push Not at h
    classical
    have : Fintype P := Fintype.ofFinite _
    have : (Finset.univ : Finset P) ⊆ {a, b} := fun x _ => by
      by_cases hx : x = a
      · simp [hx]
      · simp [h x hx]
    have := (Finset.card_le_card this).trans (Finset.card_le_two)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hc] at this
    omega
  obtain ⟨v, hv, -⟩ := pick 0 0
  obtain ⟨v', hv', hvv⟩ := pick 0 v
  have hg : Good ((v : V d), (v' : V d)) :=
    ⟨fun h => hv (Subtype.ext h), fun h => hv' (Subtype.ext h),
      fun h => hvv (Subtype.ext h.symm)⟩
  refine ⟨v, v', hg, ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact v.2
    · exact v'.2
  · rw [finrank_span_good hg, hP]

/-- Two good pairs have the same wedge exactly when they span the same plane. -/
lemma wedge_eq_iff_span {v v' u u' : V d} (hg : Good (v, v')) (hg' : Good (u, u')) :
    wedge u u' = wedge v v' ↔ Submodule.span (ZMod 2) ({u, u'} : Set (V d))
      = Submodule.span (ZMod 2) ({v, v'} : Set (V d)) := by
  constructor
  · intro h
    apply Submodule.eq_of_le_of_finrank_eq
    · obtain ⟨⟨a, b, hu⟩, ⟨c, e, hu'⟩⟩ := span_of_wedge h hg'
      rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact Submodule.mem_span_pair.2 ⟨a, b, hu.symm⟩
      · exact Submodule.mem_span_pair.2 ⟨c, e, hu'.symm⟩
    · rw [finrank_span_good hg, finrank_span_good hg']
  · intro h
    rw [wedge_eq_iff_mem_six hg]
    have mu : u ∈ Submodule.span (ZMod 2) ({v, v'} : Set (V d)) :=
      h ▸ Submodule.subset_span (Set.mem_insert _ _)
    have mu' : u' ∈ Submodule.span (ZMod 2) ({v, v'} : Set (V d)) :=
      h ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [mem_span2] at mu mu'
    obtain ⟨h1, h2, h3⟩ := hg'
    dsimp only at h1 h2 h3
    simp only [six, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases mu with rfl | rfl | rfl | rfl <;> rcases mu' with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | simp

lemma card_good :
    Nat.card {p : V d × V d // Good p} = (2 ^ d - 1) * (2 ^ d - 2) := by
  classical
  have hV : Fintype.card (V d) = 2 ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have e : {p : V d × V d // Good p} ≃
      Σ v : {v : V d // v ≠ 0}, {v' : V d // v' ∈ (({0, v.1} : Finset (V d)))ᶜ} :=
    { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, by
        simp [p.2.2.1, Ne.symm p.2.2.2]⟩⟩
      invFun := fun q => ⟨(q.1.1, q.2.1), by
        have := q.2.2
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at this
        exact ⟨q.1.2, this.1, Ne.symm this.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfib : ∀ v : {v : V d // v ≠ 0},
      Fintype.card {v' : V d // v' ∈ (({0, v.1} : Finset (V d)))ᶜ} = 2 ^ d - 2 := by
    intro v
    rw [Fintype.card_coe, Finset.card_compl, Finset.card_pair v.2.symm, hV]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine (Finset.sum_congr rfl fun v _ => ?_).trans (?_ : ∑ _v : {v : V d // v ≠ 0}, (2 ^ d - 2)
    = (2 ^ d - 1) * (2 ^ d - 2))
  · convert hfib v
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hV,
    smul_eq_mul]

lemma card_comms :
    Nat.card (comms d) = 1 + Nat.card (Planes d) ∧
    Nat.card (Planes d) * 6 = (2 ^ d - 1) * (2 ^ d - 2) := by
  classical
  let G : Finset (V d × V d) := Finset.univ.filter Good
  let T : Finset (W d) := G.image (fun p => wedge p.1 p.2)
  have hmemG : ∀ p, p ∈ G ↔ Good p := fun p => by simp [G]
  -- six pairs over each value
  have h6 : G.card = T.card * 6 := by
    rw [Finset.card_eq_sum_card_image (fun p => wedge p.1 p.2) G]
    rw [Finset.sum_const_nat]
    intro w hw
    obtain ⟨⟨v, v'⟩, hp, rfl⟩ := Finset.mem_image.1 hw
    have hg := (hmemG _).1 hp
    have : G.filter (fun p => wedge p.1 p.2 = wedge v v') = six v v' := by
      ext ⟨u, u'⟩
      rw [Finset.mem_filter, hmemG]
      constructor
      · rintro ⟨-, h⟩; exact (wedge_eq_iff_mem_six hg).1 h
      · intro h
        have h' := wedge_six h
        exact ⟨good_of_wedge_ne_zero (h' ▸ wedge_ne_zero hg), h'⟩
    rw [this, card_six hg]
  -- values correspond to planes
  have hT : ∀ w : T, ∃ v v' : V d, Good (v, v') ∧ wedge v v' = w.1 := by
    intro w
    obtain ⟨⟨v, v'⟩, hp, h⟩ := Finset.mem_image.1 w.2
    exact ⟨v, v', (hmemG _).1 hp, h⟩
  choose a b hab hw using hT
  let f : T → Planes d := fun w => ⟨_, finrank_span_good (hab w)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have h' := (wedge_eq_iff_span (hab y) (hab x)).2 (congrArg Subtype.val h)
      rw [hw, hw] at h'
      exact Subtype.ext h'
    · intro P
      obtain ⟨v, v', hg, hP⟩ := exists_good_of_plane P
      have hm : wedge v v' ∈ T := Finset.mem_image.2 ⟨(v, v'), (hmemG _).2 hg, rfl⟩
      refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
      show Submodule.span (ZMod 2) ({a ⟨_, hm⟩, b ⟨_, hm⟩} : Set (V d)) = P.1
      rw [← hP]
      exact (wedge_eq_iff_span hg (hab _)).1 (hw _)
  have hP : Nat.card (Planes d) = T.card := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_finsetCard]
  have h0 : (0 : W d) ∉ T := by
    intro h
    obtain ⟨⟨v, v'⟩, hp, h⟩ := Finset.mem_image.1 h
    exact wedge_ne_zero ((hmemG _).1 hp) h
  have hc : comms d = (fun w => (⟨0, w⟩ : Gd d)) '' ((insert 0 T : Finset (W d)) : Set (W d)) := by
    ext g
    constructor
    · rintro ⟨x, y, rfl⟩
      refine ⟨wedge x.v y.v, ?_, (commutator_eq x y).symm⟩
      rw [Finset.coe_insert]
      by_cases h : wedge x.v y.v = 0
      · exact Or.inl h
      · exact Or.inr (Finset.mem_image.2
          ⟨(x.v, y.v), (hmemG _).2 (good_of_wedge_ne_zero h), rfl⟩)
    · rintro ⟨w, hw', rfl⟩
      rw [Finset.coe_insert] at hw'
      rcases hw' with rfl | hw'
      · refine ⟨1, 1, ?_⟩
        rw [commutatorElement_self]
        rfl
      · obtain ⟨⟨v, v'⟩, -, rfl⟩ := Finset.mem_image.1 hw'
        exact ⟨⟨v, 0⟩, ⟨v', 0⟩, commutator_eq _ _⟩
  have hinj : Function.Injective (fun w => (⟨0, w⟩ : Gd d)) := fun x y h => congrArg Gd.w h
  refine ⟨?_, ?_⟩
  · rw [hc, Nat.card_image_of_injective hinj, hP]
    change Nat.card (insert 0 T : Finset (W d)) = _
    rw [Nat.card_eq_finsetCard, Finset.card_insert_of_notMem h0, add_comm]
  · rw [hP, ← h6, ← card_good, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma card_comms_formula :
    Nat.card (comms d) = 1 + (2 ^ d - 1) * (2 ^ d - 2) / 6 := by
  obtain ⟨h1, h2⟩ := card_comms (d := d)
  rw [h1, ← h2, Nat.mul_div_cancel _ (by norm_num)]

lemma comms_subset : comms d ⊆ (commutator (Gd d) : Set (Gd d)) := by
  rintro g ⟨x, y, rfl⟩
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma comms_eq_of (h : Nat.card (comms d) = 2 ^ (d * (d - 1) / 2)) :
    comms d = (commutator (Gd d) : Set (Gd d)) := by
  apply Set.eq_of_subset_of_ncard_le comms_subset _ (Set.toFinite _)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, h]
  exact card_commutator.le

/-- The element `(0, e₁₂ + e₃₄)` of `G_d`, for `d ≥ 4` (indices start at `0`). -/
def e12e34 (d : ℕ) (hd : 4 ≤ d) : Gd d :=
  ⟨0, Pi.single (⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 (by norm_num)⟩ : Pairs d) 1 +
    Pi.single (⟨(⟨2, by omega⟩, ⟨3, by omega⟩), Fin.mk_lt_mk.2 (by norm_num)⟩ : Pairs d) 1⟩

/-- For `d ≥ 4`, `e₁₂ + e₃₄` is in the derived subgroup and is not a commutator. -/
lemma e12e34_spec (hd : 4 ≤ d) :
    e12e34 d hd ∈ commutator (Gd d) ∧ e12e34 d hd ∉ comms d := by
  have hm : e12e34 d hd ∈ commutator (Gd d) := by
    rw [commutator_eq_Wsub]; rfl
  refine ⟨hm, fun hmc => ?_⟩
  have l01 : (⟨0, by omega⟩ : Fin d) < ⟨1, by omega⟩ := Fin.mk_lt_mk.2 (by norm_num)
  have l23 : (⟨2, by omega⟩ : Fin d) < ⟨3, by omega⟩ := Fin.mk_lt_mk.2 (by norm_num)
  have l02 : (⟨0, by omega⟩ : Fin d) < ⟨2, by omega⟩ := Fin.mk_lt_mk.2 (by norm_num)
  have l13 : (⟨1, by omega⟩ : Fin d) < ⟨3, by omega⟩ := Fin.mk_lt_mk.2 (by norm_num)
  have l03 : (⟨0, by omega⟩ : Fin d) < ⟨3, by omega⟩ := Fin.mk_lt_mk.2 (by norm_num)
  have l12 : (⟨1, by omega⟩ : Fin d) < ⟨2, by omega⟩ := Fin.mk_lt_mk.2 (by norm_num)
  let p01 : Pairs d := ⟨(_, _), l01⟩
  let p23 : Pairs d := ⟨(_, _), l23⟩
  let w : W d := Pi.single p01 1 + Pi.single p23 1
  obtain ⟨x, y, hxy⟩ := hmc
  rw [commutator_eq] at hxy
  have hw : wedge x.v y.v = w := congrArg Gd.w hxy
  have e : ∀ p : Pairs d, wedge x.v y.v p = w p := fun p => congrFun hw p
  have ne : ∀ p q : Pairs d, p.1.1.1 ≠ q.1.1.1 ∨ p.1.2.1 ≠ q.1.2.1 → p ≠ q := by
    rintro p q h rfl
    simp at h
  have w01 : w p01 = 1 := by
    have : p01 ≠ p23 := ne _ _ (Or.inl (by simp [p01, p23]))
    simp [w, this]
  have w23 : w p23 = 1 := by
    have : p23 ≠ p01 := ne _ _ (Or.inl (by simp [p01, p23]))
    simp [w, this]
  have w0 : ∀ p : Pairs d, p ≠ p01 → p ≠ p23 → w p = 0 := fun p a b => by simp [w, a, b]
  have plucker : ∀ a b c e f g h k : ZMod 2,
      (a * f + b * e) * (c * h + e * g * 0 + k * g) = 0 → True := fun _ _ _ _ _ _ _ _ _ => trivial
  have P : ∀ a b c e a' b' c' e' : ZMod 2,
      (a * b' + b * a') * (c * e' + e * c') + (a * c' + c * a') * (b * e' + e * b')
        + (a * e' + e * a') * (b * c' + c * b') = 0 := by decide
  have hP := P (x.v ⟨0, by omega⟩) (x.v ⟨1, by omega⟩) (x.v ⟨2, by omega⟩) (x.v ⟨3, by omega⟩)
    (y.v ⟨0, by omega⟩) (y.v ⟨1, by omega⟩) (y.v ⟨2, by omega⟩) (y.v ⟨3, by omega⟩)
  have e01 := (e p01).trans w01
  have e23 := (e p23).trans w23
  have e02 := (e ⟨(_, _), l02⟩).trans
    (w0 _ (ne _ _ (Or.inr (by simp [p01]))) (ne _ _ (Or.inl (by simp [p23]))))
  have e13 := (e ⟨(_, _), l13⟩).trans
    (w0 _ (ne _ _ (Or.inl (by simp [p01]))) (ne _ _ (Or.inl (by simp [p23]))))
  have e03 := (e ⟨(_, _), l03⟩).trans
    (w0 _ (ne _ _ (Or.inr (by simp [p01]))) (ne _ _ (Or.inl (by simp [p23]))))
  have e12 := (e ⟨(_, _), l12⟩).trans
    (w0 _ (ne _ _ (Or.inl (by simp [p01]))) (ne _ _ (Or.inl (by simp [p23]))))
  simp only [wedge, p01, p23] at e01 e23 e02 e13 e03 e12
  rw [e01, e23, e02, e13, e03, e12] at hP
  exact absurd hP (by decide)

lemma comms_ne (hd : 4 ≤ d) : comms d ≠ (commutator (Gd d) : Set (Gd d)) := by
  intro h
  obtain ⟨h1, h2⟩ := e12e34_spec hd
  exact h2 (h ▸ h1)

end Schur

/-- `x.grp.extensions.schur-centre-finite-index.16.solution` -/
theorem schur16 :
    -- (a)
    (∀ d : ℕ, 2 ≤ d →
      (∀ x y : Gd d, ⁅x, y⁆ = ⟨0, wedge x.v y.v⟩) ∧
      Subgroup.center (Gd d) = Wsub ∧ commutator (Gd d) = Wsub ∧
      (Subgroup.center (Gd d)).index = 2 ^ d ∧
      Nat.card (commutator (Gd d)) = 2 ^ (d * (d - 1) / 2) ∧
      Nat.card (commutator (Gd d)) ^ 2 = (Subgroup.center (Gd d)).index ^ (d - 1)) ∧
    (∀ c d : ℕ, 2 * c + 2 ≤ d →
      (Subgroup.center (Gd d)).index ^ c < Nat.card (commutator (Gd d))) ∧
    -- (b)
    (∀ (d : ℕ) (v v' : V d), ¬ (v ≠ 0 ∧ v' ≠ 0 ∧ v ≠ v') → wedge v v' = 0) ∧
    (∀ (d : ℕ) (v v' u u' : V d), v ≠ 0 ∧ v' ≠ 0 ∧ v ≠ v' → u ≠ 0 ∧ u' ≠ 0 ∧ u ≠ u' →
      (wedge u u' = wedge v v' ↔ Submodule.span (ZMod 2) ({u, u'} : Set (V d))
        = Submodule.span (ZMod 2) ({v, v'} : Set (V d)))) ∧
    (∀ d : ℕ, Nat.card (comms d) = 1 + Nat.card (Planes d) ∧
      Nat.card (Planes d) = (2 ^ d - 1) * (2 ^ d - 2) / 6 ∧
      Nat.card (comms d) = 1 + (2 ^ d - 1) * (2 ^ d - 2) / 6) ∧
    (Nat.card (comms 2) = 2 ∧ Nat.card (comms 3) = 8 ∧ Nat.card (comms 4) = 36 ∧
      Nat.card (comms 5) = 156) ∧
    (Nat.card (commutator (Gd 2)) = 2 ∧ Nat.card (commutator (Gd 3)) = 8 ∧
      Nat.card (commutator (Gd 4)) = 64 ∧ Nat.card (commutator (Gd 5)) = 1024) ∧
    ((Subgroup.center (Gd 2)).index = 4 ∧ (Subgroup.center (Gd 3)).index = 8 ∧
      (Subgroup.center (Gd 4)).index = 16 ∧ (Subgroup.center (Gd 5)).index = 32) ∧
    (∀ d : ℕ, 2 ≤ d → (comms d = (commutator (Gd d) : Set (Gd d)) ↔ d ≤ 3)) ∧
    (∀ (d : ℕ) (hd : 4 ≤ d), e12e34 d hd ∈ commutator (Gd d) ∧ e12e34 d hd ∉ comms d) ∧
    -- (c)
    (∀ f : ℕ → ℕ,
      (∀ (G : Type) [Group G] [(Subgroup.center G).FiniteIndex],
        Nat.card (commutator G) ≤ f (Subgroup.center G).index) →
      ∀ d : ℕ, 2 ≤ d → 2 ^ (d * (d - 1) / 2) ≤ f (2 ^ d)) ∧
    (∀ c : ℕ, ¬ ∀ (G : Type) [Group G] [(Subgroup.center G).FiniteIndex],
        Nat.card (commutator G) ≤ (Subgroup.center G).index ^ c) := by
  have grow : ∀ c d : ℕ, 2 * c + 2 ≤ d →
      (Subgroup.center (Gd d)).index ^ c < Nat.card (commutator (Gd d)) := by
    intro c d h
    rw [index_center (by omega), card_commutator, ← pow_mul]
    apply Nat.pow_lt_pow_right (by norm_num)
    have h1 : d * (2 * c + 1) ≤ d * (d - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : d * (2 * c + 1) = 2 * (d * c) + d := by ring
    omega
  have low : ∀ d, d = 2 ∨ d = 3 → comms d = (commutator (Gd d) : Set (Gd d)) := by
    rintro d (rfl | rfl) <;> exact comms_eq_of (by rw [card_comms_formula]; norm_num)
  have bound : ∀ f : ℕ → ℕ,
      (∀ (G : Type) [Group G] [(Subgroup.center G).FiniteIndex],
        Nat.card (commutator G) ≤ f (Subgroup.center G).index) →
      ∀ d : ℕ, 2 ≤ d → 2 ^ (d * (d - 1) / 2) ≤ f (2 ^ d) := by
    intro f hf d hd
    have := hf (Gd d)
    rwa [card_commutator, index_center hd] at this
  refine ⟨?_, grow, fun d v v' h => ?_, fun d v v' u u' h h' => wedge_eq_iff_span h h',
    ?_, ?_, ?_, ?_, ?_, fun d hd => e12e34_spec hd, bound, ?_⟩
  · intro d hd
    refine ⟨commutator_eq, center_eq hd, commutator_eq_Wsub, index_center hd, card_commutator, ?_⟩
    rw [card_commutator, index_center hd, ← pow_mul, ← pow_mul]
    congr 1
    have h2 : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
    exact Nat.div_mul_cancel h2
  · by_contra hw
    exact h (good_of_wedge_ne_zero hw)
  · intro d
    obtain ⟨h1, h2⟩ := card_comms (d := d)
    exact ⟨h1, by rw [← h2, Nat.mul_div_cancel _ (by norm_num)], card_comms_formula⟩
  · simp only [card_comms_formula]
    norm_num
  · simp only [card_commutator]
    norm_num
  · rw [index_center (le_refl 2), index_center (by norm_num : 2 ≤ 3),
      index_center (by norm_num : 2 ≤ 4), index_center (by norm_num : 2 ≤ 5)]
    norm_num
  · intro d hd
    constructor
    · intro h
      by_contra h'
      exact comms_ne (by omega) h
    · intro h
      exact low d (by omega)
  · intro c h
    have h1 := grow c (2 * c + 2) le_rfl
    have h2 := h (Gd (2 * c + 2))
    omega

end Arche.Lessons.Sol.L5.B21
