import Mathlib

/-!
Certificates for solutions of the subgroup exercises (13 to 19) and for witnesses of false
claims in the cosets cluster.
-/

namespace Arche.Lessons.Sol.L1.B29

open scoped Pointwise commutatorElement

universe u

/-! ### Subgroups 13 -/

/-- x.grp.foundations.subgroups.13.solution -/
theorem subgroups13 (G : Type u) [Group G] (H : Subgroup G) (g : G) :
    (∃ K : Subgroup G, (K : Set G) = (fun h => g * h * g⁻¹) '' (H : Set G)) ∧
    Set.BijOn (fun h => g * h * g⁻¹) (H : Set G) ((fun h => g * h * g⁻¹) '' (H : Set G)) ∧
    (∀ a : G, (fun h => g * h * g⁻¹) '' (Subgroup.zpowers a : Set G)
        = (Subgroup.zpowers (g * a * g⁻¹) : Set G)) ∧
    (∀ a : G, orderOf (g * a * g⁻¹) = orderOf a) := by
  have hf : ∀ h, (MulAut.conj g) h = g * h * g⁻¹ := fun h => rfl
  refine ⟨⟨H.map (MulAut.conj g).toMonoidHom, rfl⟩, ?_, ?_, ?_⟩
  · exact Set.InjOn.bijOn_image (fun a _ b _ h => (MulAut.conj g).injective h)
  · intro a
    have : (Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom
        = Subgroup.zpowers (g * a * g⁻¹) := by
      rw [MonoidHom.map_zpowers]; rfl
    rw [← this]; rfl
  · intro a
    exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective a

/-! ### Subgroups 14 -/

/-- x.grp.foundations.subgroups.14.solution -/
theorem subgroups14 (G : Type u) [Group G] (H : Subgroup G) (hH : H ≠ ⊤) :
    (∀ g ∈ H, ∃ u v : G, u ∉ H ∧ v ∉ H ∧ g = u * v) ∧
    (∀ K : Subgroup G, (∀ x, x ∉ H → x ∈ K) → K = ⊤) ∧
    (∀ A B : Subgroup G, A ≠ ⊤ → B ≠ ⊤ → ¬ ∀ x : G, x ∈ A ∨ x ∈ B) ∧
    ((∃ a b : Quotient (QuotientGroup.rightRel H), a ≠ b ∧ ∀ c, c = a ∨ c = b) →
      ∀ u v : G, u ∉ H → v ∉ H → u * v ∈ H) ∧
    ((∃ a b c : Quotient (QuotientGroup.rightRel H), a ≠ b ∧ a ≠ c ∧ b ≠ c) →
      ∀ g : G, g ∉ H → ∃ u v : G, u ∉ H ∧ v ∉ H ∧ g = u * v) := by
  have part_a : ∀ (L : Subgroup G), L ≠ ⊤ → ∀ g ∈ L, ∃ u v : G, u ∉ L ∧ v ∉ L ∧ g = u * v := by
    intro L hL g hg
    obtain ⟨x, hx⟩ : ∃ x, x ∉ L := by
      by_contra h
      push Not at h
      exact hL ((Subgroup.eq_top_iff' L).2 h)
    refine ⟨g * x, x⁻¹, ?_, fun h => hx (inv_mem_iff.1 h), by group⟩
    exact fun h => hx ((L.mul_mem_cancel_left hg).1 h)
  have part_b : ∀ (L : Subgroup G), L ≠ ⊤ → ∀ K : Subgroup G, (∀ x, x ∉ L → x ∈ K) → K = ⊤ := by
    intro L hL K hK
    rw [Subgroup.eq_top_iff']
    intro g
    by_cases hg : g ∈ L
    · obtain ⟨u, v, hu, hv, rfl⟩ := part_a L hL g hg
      exact mul_mem (hK u hu) (hK v hv)
    · exact hK g hg
  have key : ∀ a b : G, (Quotient.mk (QuotientGroup.rightRel H) a
      = Quotient.mk (QuotientGroup.rightRel H) b) ↔ b * a⁻¹ ∈ H := by
    intro a b
    rw [Quotient.eq]
    exact QuotientGroup.rightRel_apply
  refine ⟨part_a H hH, part_b H hH, ?_, ?_, ?_⟩
  · intro A B hA hB h
    exact hB (part_b A hA B (fun x hx => (h x).resolve_left hx))
  · rintro ⟨a, b, _, hall⟩ u v hu hv
    have h1 : Quotient.mk (QuotientGroup.rightRel H) 1
        ≠ Quotient.mk (QuotientGroup.rightRel H) u := by
      rw [Ne, key]; simpa using hu
    have h2 : Quotient.mk (QuotientGroup.rightRel H) 1
        ≠ Quotient.mk (QuotientGroup.rightRel H) v⁻¹ := by
      rw [Ne, key]; simpa using hv
    have h3 : Quotient.mk (QuotientGroup.rightRel H) v⁻¹
        = Quotient.mk (QuotientGroup.rightRel H) u := by
      rcases hall (Quotient.mk _ 1) with e1 | e1 <;>
      rcases hall (Quotient.mk _ u) with e2 | e2 <;>
      rcases hall (Quotient.mk _ v⁻¹) with e3 | e3 <;>
      first
        | exact e3.trans e2.symm
        | exact absurd (e1.trans e2.symm) h1
        | exact absurd (e1.trans e3.symm) h2
    simpa using (key _ _).1 h3
  · rintro ⟨a, b, c, hab, hac, hbc⟩ g hg
    have hg1 : Quotient.mk (QuotientGroup.rightRel H) 1
        ≠ Quotient.mk (QuotientGroup.rightRel H) g := by
      rw [Ne, key]; simpa using hg
    have : ∃ q : Quotient (QuotientGroup.rightRel H),
        q ≠ Quotient.mk _ 1 ∧ q ≠ Quotient.mk _ g := by
      by_contra hc
      push Not at hc
      have two : ∀ q : Quotient (QuotientGroup.rightRel H),
          q = Quotient.mk _ 1 ∨ q = Quotient.mk _ g := by
        intro q
        by_cases h : q = Quotient.mk _ 1
        · exact Or.inl h
        · exact Or.inr (hc q h)
      rcases two a with h1 | h1 <;> rcases two b with h2 | h2 <;> rcases two c with h3 | h3 <;>
        first
          | exact hab (h1.trans h2.symm)
          | exact hac (h1.trans h3.symm)
          | exact hbc (h2.trans h3.symm)
    obtain ⟨q, hq1, hq2⟩ := this
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    have hz : z ∉ H := by
      intro h
      apply hq1
      rw [key]; simpa using inv_mem h
    refine ⟨g * z⁻¹, z, ?_, hz, by group⟩
    intro h
    apply hq2
    rw [key]
    exact h

/-- x.grp.foundations.subgroups.14.solution, the closing instances in `S_3`. -/
theorem subgroups14_instances :
    let r : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2;
    let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
    (∃ H : Subgroup (Equiv.Perm (Fin 3)), (∀ x, x ∈ H ↔ x = 1 ∨ x = r ∨ x = r * r) ∧
      H.index = 2 ∧ ∀ u v, u ∉ H → v ∉ H → u * v = 1 ∨ u * v = r ∨ u * v = r * r) ∧
    (∃ H : Subgroup (Equiv.Perm (Fin 3)), (∀ x, x ∈ H ↔ x = 1 ∨ x = t) ∧ H.index = 3 ∧
      (∀ s : Equiv.Perm (Fin 3), s.IsSwap → ∃ u v, u ∉ H ∧ v ∉ H ∧ s = u * v) ∧
      t = Equiv.swap 0 2 * r) := by
  intro r t
  have c : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨?_, ?_⟩
  · let H : Subgroup (Equiv.Perm (Fin 3)) :=
      { carrier := {x | x = 1 ∨ x = r ∨ x = r * r}
        one_mem' := Or.inl rfl
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq] at *
          revert a b; decide
        inv_mem' := by
          intro a ha
          simp only [Set.mem_ofPred_eq] at *
          revert a; decide }
    have hm : ∀ x, x ∈ H ↔ x = 1 ∨ x = r ∨ x = r * r := fun x => Iff.rfl
    have h3 : Nat.card H = 3 := by
      have : Nat.card H = Nat.card {x : Equiv.Perm (Fin 3) // x = 1 ∨ x = r ∨ x = r * r} :=
        Nat.card_congr (Equiv.subtypeEquivRight hm)
      rw [this, Nat.card_eq_fintype_card]; decide
    refine ⟨H, hm, ?_, ?_⟩
    · have := H.card_mul_index
      rw [h3, c] at this; omega
    · intro u v hu hv
      rw [hm] at hu hv
      revert u v; decide
  · let H : Subgroup (Equiv.Perm (Fin 3)) :=
      { carrier := {x | x = 1 ∨ x = t}
        one_mem' := Or.inl rfl
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq] at *
          revert a b; decide
        inv_mem' := by
          intro a ha
          simp only [Set.mem_ofPred_eq] at *
          revert a; decide }
    have hm : ∀ x, x ∈ H ↔ x = 1 ∨ x = t := fun x => Iff.rfl
    have h2 : Nat.card H = 2 := by
      have : Nat.card H = Nat.card {x : Equiv.Perm (Fin 3) // x = 1 ∨ x = t} :=
        Nat.card_congr (Equiv.subtypeEquivRight hm)
      rw [this, Nat.card_eq_fintype_card]; decide
    refine ⟨H, hm, ?_, ?_, by decide⟩
    · have := H.card_mul_index
      rw [h2, c] at this; omega
    · intro s hs
      simp only [hm, Equiv.Perm.IsSwap] at *
      obtain ⟨x, y, hxy, rfl⟩ := hs
      revert x y; decide

/-- x.grp.foundations.subgroups.14.solution, all parts together. -/
theorem subgroups14_all :
    (∀ (G : Type u) [Group G] (H : Subgroup G) (hH : H ≠ ⊤),
      (∀ g ∈ H, ∃ u v : G, u ∉ H ∧ v ∉ H ∧ g = u * v) ∧
      (∀ K : Subgroup G, (∀ x, x ∉ H → x ∈ K) → K = ⊤) ∧
      (∀ A B : Subgroup G, A ≠ ⊤ → B ≠ ⊤ → ¬ ∀ x : G, x ∈ A ∨ x ∈ B) ∧
      ((∃ a b : Quotient (QuotientGroup.rightRel H), a ≠ b ∧ ∀ c, c = a ∨ c = b) →
      ∀ u v : G, u ∉ H → v ∉ H → u * v ∈ H) ∧
      ((∃ a b c : Quotient (QuotientGroup.rightRel H), a ≠ b ∧ a ≠ c ∧ b ≠ c) →
      ∀ g : G, g ∉ H → ∃ u v : G, u ∉ H ∧ v ∉ H ∧ g = u * v)) ∧
    (      let r : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2;
      let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
      (∃ H : Subgroup (Equiv.Perm (Fin 3)), (∀ x, x ∈ H ↔ x = 1 ∨ x = r ∨ x = r * r) ∧
      H.index = 2 ∧ ∀ u v, u ∉ H → v ∉ H → u * v = 1 ∨ u * v = r ∨ u * v = r * r) ∧
      (∃ H : Subgroup (Equiv.Perm (Fin 3)), (∀ x, x ∈ H ↔ x = 1 ∨ x = t) ∧ H.index = 3 ∧
      (∀ s : Equiv.Perm (Fin 3), s.IsSwap → ∃ u v, u ∉ H ∧ v ∉ H ∧ s = u * v) ∧
      t = Equiv.swap 0 2 * r)) :=
  ⟨@subgroups14, @subgroups14_instances⟩

/-! ### Subgroups 15 -/

lemma not_union_two {G : Type*} [Group G] (A B : Subgroup G) (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    ¬ ∀ x : G, x ∈ A ∨ x ∈ B :=
  (subgroups14 G A hA).2.2.1 A B hA hB

lemma three_nonempty {G : Type*} [Group G] (A B C : Subgroup G) (hB : B ≠ ⊤) (hC : C ≠ ⊤)
    (h : ∀ x : G, x ∈ A ∨ x ∈ B ∨ x ∈ C) : ∃ a ∈ A, a ∉ B ∧ a ∉ C := by
  by_contra hc
  push Not at hc
  apply not_union_two B C hB hC
  intro x
  rcases h x with hx | hx
  · by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · exact Or.inr (hc x hx hxB)
  · exact hx

lemma three_inter {G : Type*} [Group G] (A B C : Subgroup G) (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (h : ∀ x : G, x ∈ A ∨ x ∈ B ∨ x ∈ C) : A ⊓ B ≤ C := by
  obtain ⟨c, hcC, hcA, hcB⟩ := three_nonempty C A B hA hB (fun x => by
    rcases h x with h | h | h <;> tauto)
  intro g hg
  obtain ⟨hgA, hgB⟩ := Subgroup.mem_inf.1 hg
  have hgc : g * c ∈ C := by
    rcases h (g * c) with h | h | h
    · exact absurd ((A.mul_mem_cancel_left hgA).1 h) hcA
    · exact absurd ((B.mul_mem_cancel_left hgB).1 h) hcB
    · exact h
  exact (C.mul_mem_cancel_right hcC).1 hgc

lemma three_index {G : Type*} [Group G] (A B C : Subgroup G) (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hC : C ≠ ⊤) (h : ∀ x : G, x ∈ A ∨ x ∈ B ∨ x ∈ C) : A.index = 2 := by
  have hBC : B ⊓ C ≤ A := three_inter B C A hB hC (fun x => by
    rcases h x with h | h | h <;> tauto)
  obtain ⟨b, hbB, hbA, hbC⟩ := three_nonempty B A C hA hC (fun x => by
    rcases h x with h | h | h <;> tauto)
  obtain ⟨c, hcC, hcA, hcB⟩ := three_nonempty C A B hA hB (fun x => by
    rcases h x with h | h | h <;> tauto)
  have prod : ∀ b ∈ B, ∀ c ∈ C, b ∉ C → c ∉ B → b * c ∈ A ∧ c * b ∈ A := by
    intro b hb c hc hbC hcB
    constructor
    · rcases h (b * c) with h | h | h
      · exact h
      · exact absurd ((B.mul_mem_cancel_left hb).1 h) hcB
      · exact absurd ((C.mul_mem_cancel_right hc).1 h) hbC
    · rcases h (c * b) with h | h | h
      · exact h
      · exact absurd ((B.mul_mem_cancel_right hb).1 h) hcB
      · exact absurd ((C.mul_mem_cancel_left hc).1 h) hbC
  have compl : ∀ x, x ∉ A → (x ∈ B ∧ x ∉ C) ∨ (x ∈ C ∧ x ∉ B) := by
    intro x hx
    rcases h x with h | h | h
    · exact absurd h hx
    · exact Or.inl ⟨h, fun h' => hx (hBC ⟨h, h'⟩)⟩
    · exact Or.inr ⟨h, fun h' => hx (hBC ⟨h', h⟩)⟩
  have diff : ∀ u v, u ∉ A → v ∉ A → u * v ∈ A := by
    intro u v hu hv
    rcases compl u hu with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;>
    rcases compl v hv with ⟨v1, v2⟩ | ⟨v1, v2⟩
    · have h1 := (prod u u1 c hcC u2 hcB).1
      have h2 := (prod v⁻¹ (inv_mem v1) c hcC (by simpa using v2) hcB).1
      have := mul_mem h1 (inv_mem h2)
      have e : u * c * (v⁻¹ * c)⁻¹ = u * v := by group
      rwa [e] at this
    · exact (prod u u1 v v1 u2 v2).1
    · exact (prod v v1 u u1 v2 u2).2
    · have h1 := (prod b hbB u u1 hbC u2).2
      have h2 := (prod b hbB v⁻¹ (inv_mem v1) hbC (by simpa using v2)).2
      have := mul_mem h1 (inv_mem h2)
      have e : u * b * (v⁻¹ * b)⁻¹ = u * v := by group
      rwa [e] at this
  rw [Subgroup.index_eq_two_iff]
  refine ⟨b, fun x => ?_⟩
  by_cases hx : x ∈ A
  · refine Or.inr ⟨hx, fun h' => hbA ?_⟩
    exact (A.mul_mem_cancel_left hx).1 h'
  · exact Or.inl ⟨diff x b hx hbA, hx⟩

/-- x.grp.foundations.subgroups.15.solution, parts (a), (b) and (c). -/
theorem subgroups15 (G : Type u) [Group G] (A B C : Subgroup G) (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hC : C ≠ ⊤) (h : ∀ x : G, x ∈ A ∨ x ∈ B ∨ x ∈ C) :
    (¬ (A : Set G) ⊆ (B : Set G) ∪ C ∧ ¬ (B : Set G) ⊆ (A : Set G) ∪ C ∧
      ¬ (C : Set G) ⊆ (A : Set G) ∪ B) ∧
    (A ⊓ B ≤ C ∧ A ⊓ B = B ⊓ C ∧ B ⊓ C = C ⊓ A) ∧
    (A.index = 2 ∧ B.index = 2 ∧ C.index = 2) := by
  have hb : ∀ x : G, x ∈ B ∨ x ∈ A ∨ x ∈ C := fun x => by rcases h x with h | h | h <;> tauto
  have hc : ∀ x : G, x ∈ C ∨ x ∈ A ∨ x ∈ B := fun x => by rcases h x with h | h | h <;> tauto
  have hbc : ∀ x : G, x ∈ B ∨ x ∈ C ∨ x ∈ A := fun x => by rcases h x with h | h | h <;> tauto
  have hca : ∀ x : G, x ∈ C ∨ x ∈ A ∨ x ∈ B := hc
  have sub : ∀ X Y Z : Subgroup G, Y ≠ ⊤ → Z ≠ ⊤ → (∀ x : G, x ∈ X ∨ x ∈ Y ∨ x ∈ Z) →
      ¬ (X : Set G) ⊆ (Y : Set G) ∪ Z := by
    intro X Y Z hY hZ h' hs
    obtain ⟨a, ha, ha1, ha2⟩ := three_nonempty X Y Z hY hZ h'
    rcases hs ha with h1 | h1
    exacts [ha1 h1, ha2 h1]
  have i1 := three_inter A B C hA hB h
  have i2 := three_inter B C A hB hC hbc
  have i3 := three_inter C A B hC hA hca
  refine ⟨⟨sub A B C hB hC h, sub B A C hA hC hb, sub C A B hA hB hc⟩, ⟨i1, ?_, ?_⟩,
    three_index A B C hA hB hC h, three_index B A C hB hA hC hb, three_index C A B hC hA hB hc⟩
  · exact le_antisymm (le_inf inf_le_right i1) (le_inf i2 inf_le_left)
  · exact le_antisymm (le_inf inf_le_right i2) (le_inf i3 inf_le_left)

/-- x.grp.foundations.subgroups.15.solution, part (d): the check on `Q_8`, with
`a 1 = i`, `xa 0 = j`, `xa 1 = ±k`. -/
theorem subgroups15_q8 :
    let I : Set (QuaternionGroup 2) := (Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) : Set _);
    let J : Set (QuaternionGroup 2) := (Subgroup.zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2) : Set _);
    let K : Set (QuaternionGroup 2) := (Subgroup.zpowers (QuaternionGroup.xa 1 : QuaternionGroup 2) : Set _);
    let D : Set (QuaternionGroup 2) := {1, QuaternionGroup.a 2};
    (I ∪ J ∪ K = Set.univ) ∧ (I ∩ J = D ∧ J ∩ K = D ∧ K ∩ I = D) ∧
    ((Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 2)).index = 2 ∧
      (Subgroup.zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2)).index = 2 ∧
      (Subgroup.zpowers (QuaternionGroup.xa 1 : QuaternionGroup 2)).index = 2) ∧
    (QuaternionGroup.xa 0 : QuaternionGroup 2) • I = Iᶜ := by
  intro I J K D
  have gen : ∀ g : QuaternionGroup 2, orderOf g = 4 →
      (Subgroup.zpowers g : Set (QuaternionGroup 2)) = {1, g, g * g, g * g * g} := by
    intro g hg
    have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
    ext x
    rw [SetLike.mem_coe, ← hfin.mem_powers_iff_mem_zpowers,
      hfin.mem_powers_iff_mem_range_orderOf, hg]
    simp [Finset.range_add_one, pow_succ]
    tauto
  have o : ∀ g : QuaternionGroup 2, g * g ≠ 1 → g * g * g * g = 1 → orderOf g = 4 := by
    intro g h2 h4
    have h : orderOf g = 2 ^ (1 + 1) := by
      apply orderOf_eq_prime_pow
      · simpa [sq] using h2
      · simpa [pow_succ] using h4
    simpa using h
  have o1 := o (QuaternionGroup.a 1) (by decide) (by decide)
  have o2 := o (QuaternionGroup.xa 0) (by decide) (by decide)
  have o3 := o (QuaternionGroup.xa 1) (by decide) (by decide)
  have hI := gen _ o1
  have hJ := gen _ o2
  have hK := gen _ o3
  have idx : ∀ g : QuaternionGroup 2, orderOf g = 4 → (Subgroup.zpowers g).index = 2 := by
    intro g hg
    have := (Subgroup.zpowers g).card_mul_index
    rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, QuaternionGroup.card] at this
    omega
  have dec : ∀ x : QuaternionGroup 2,
      (x ∈ I ↔ x ∈ ({1, .a 1, .a 1 * .a 1, .a 1 * .a 1 * .a 1} : Finset (QuaternionGroup 2))) ∧
      (x ∈ J ↔ x ∈ ({1, .xa 0, .xa 0 * .xa 0, .xa 0 * .xa 0 * .xa 0} :
        Finset (QuaternionGroup 2))) ∧
      (x ∈ K ↔ x ∈ ({1, .xa 1, .xa 1 * .xa 1, .xa 1 * .xa 1 * .xa 1} :
        Finset (QuaternionGroup 2))) ∧
      (x ∈ D ↔ x ∈ ({1, .a 2} : Finset (QuaternionGroup 2))) := by
    intro x
    refine ⟨?_, ?_, ?_, ?_⟩
    · change x ∈ (Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) : Set (QuaternionGroup 2)) ↔ _
      rw [hI]; simp
    · change x ∈ (Subgroup.zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2) : Set (QuaternionGroup 2)) ↔ _
      rw [hJ]; simp
    · change x ∈ (Subgroup.zpowers (QuaternionGroup.xa 1 : QuaternionGroup 2) : Set (QuaternionGroup 2)) ↔ _
      rw [hK]; simp
    · simp [D]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨idx _ o1, idx _ o2, idx _ o3⟩, ?_⟩
  · ext x
    simp only [Set.mem_union, (dec x).1, (dec x).2.1, (dec x).2.2.1, Set.mem_univ, iff_true]
    revert x; decide
  · ext x
    simp only [Set.mem_inter_iff, (dec x).1, (dec x).2.1, (dec x).2.2.2]
    revert x; decide
  · ext x
    simp only [Set.mem_inter_iff, (dec x).2.1, (dec x).2.2.1, (dec x).2.2.2]
    revert x; decide
  · ext x
    simp only [Set.mem_inter_iff, (dec x).1, (dec x).2.2.1, (dec x).2.2.2]
    revert x; decide
  · ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_compl_iff, smul_eq_mul, (dec _).1,
      (dec x).1]
    revert x; decide

/-- x.grp.foundations.subgroups.15.solution, all parts together. -/
theorem subgroups15_all :
    (∀ (G : Type u) [Group G] (A B C : Subgroup G) (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hC : C ≠ ⊤) (h : ∀ x : G, x ∈ A ∨ x ∈ B ∨ x ∈ C),
      (¬ (A : Set G) ⊆ (B : Set G) ∪ C ∧ ¬ (B : Set G) ⊆ (A : Set G) ∪ C ∧
      ¬ (C : Set G) ⊆ (A : Set G) ∪ B) ∧
      (A ⊓ B ≤ C ∧ A ⊓ B = B ⊓ C ∧ B ⊓ C = C ⊓ A) ∧
      (A.index = 2 ∧ B.index = 2 ∧ C.index = 2)) ∧
    (      let I : Set (QuaternionGroup 2) := (Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) : Set _);
      let J : Set (QuaternionGroup 2) := (Subgroup.zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2) : Set _);
      let K : Set (QuaternionGroup 2) := (Subgroup.zpowers (QuaternionGroup.xa 1 : QuaternionGroup 2) : Set _);
      let D : Set (QuaternionGroup 2) := {1, QuaternionGroup.a 2};
      (I ∪ J ∪ K = Set.univ) ∧ (I ∩ J = D ∧ J ∩ K = D ∧ K ∩ I = D) ∧
      ((Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 2)).index = 2 ∧
      (Subgroup.zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2)).index = 2 ∧
      (Subgroup.zpowers (QuaternionGroup.xa 1 : QuaternionGroup 2)).index = 2) ∧
      (QuaternionGroup.xa 0 : QuaternionGroup 2) • I = Iᶜ) :=
  ⟨@subgroups15, @subgroups15_q8⟩

/-! ### Subgroups 16 -/

/-- x.grp.foundations.subgroups.16.solution -/
theorem subgroups16 {α : Type u} (S : ℕ → Set α) (hS : ∀ i, S i ⊆ S (i + 1))
    [∀ i, Group (S i)]
    (hmul : ∀ (i : ℕ) (a b : S i),
      (Set.inclusion (hS i) (a * b)) = Set.inclusion (hS i) a * Set.inclusion (hS i) b) :
    ∃! m : Group (⋃ i, S i : Set α), ∀ (i : ℕ) (a b : S i),
      m.mul (Set.inclusion (Set.subset_iUnion S i) a) (Set.inclusion (Set.subset_iUnion S i) b)
        = Set.inclusion (Set.subset_iUnion S i) (a * b) := by
  have mono : Monotone S := monotone_nat_of_le_succ hS
  have step : ∀ (i j : ℕ) (h : i ≤ j) (a b : S i),
      Set.inclusion (mono h) (a * b) = Set.inclusion (mono h) a * Set.inclusion (mono h) b := by
    intro i j h
    induction h with
    | refl => intro a b; rfl
    | @step j h ih =>
      intro a b
      have h1 := hmul j (Set.inclusion (mono h) a) (Set.inclusion (mono h) b)
      rw [← ih a b] at h1
      exact h1
  have ex : ∀ a : (⋃ i, S i : Set α), ∃ i, (a : α) ∈ S i := fun a => Set.mem_iUnion.1 a.2
  choose lv hlv using ex
  let inc : ∀ i, S i → (⋃ i, S i : Set α) := fun i => Set.inclusion (Set.subset_iUnion S i)
  -- the product computed at level `i`
  let p : ∀ (i : ℕ) (a b : α), a ∈ S i → b ∈ S i → α := fun i a b ha hb =>
    ((⟨a, ha⟩ * ⟨b, hb⟩ : S i) : α)
  have indep : ∀ (i j : ℕ) (a b : α) (ha : a ∈ S i) (hb : b ∈ S i) (ha' : a ∈ S j)
      (hb' : b ∈ S j), p i a b ha hb = p j a b ha' hb' := by
    have aux : ∀ (i j : ℕ) (h : i ≤ j) (a b : α) (ha : a ∈ S i) (hb : b ∈ S i)
        (ha' : a ∈ S j) (hb' : b ∈ S j), p i a b ha hb = p j a b ha' hb' := by
      intro i j h a b ha hb ha' hb'
      exact congrArg Subtype.val (step i j h ⟨a, ha⟩ ⟨b, hb⟩)
    intro i j a b ha hb ha' hb'
    rcases le_total i j with h | h
    · exact aux i j h a b ha hb ha' hb'
    · exact (aux j i h a b ha' hb' ha hb).symm
  have pmem : ∀ i a b ha hb, p i a b ha hb ∈ S i := fun i a b ha hb => Subtype.mem _
  let M : Mul (⋃ i, S i : Set α) := ⟨fun a b =>
    ⟨p (max (lv a) (lv b)) a b (mono (le_max_left _ _) (hlv a))
      (mono (le_max_right _ _) (hlv b)), Set.mem_iUnion.2 ⟨_, pmem _ _ _ _ _⟩⟩⟩
  have val : ∀ (a b : (⋃ i, S i : Set α)) (i : ℕ) (ha : (a : α) ∈ S i) (hb : (b : α) ∈ S i),
      ((M.mul a b : (⋃ i, S i : Set α)) : α) = p i a b ha hb := fun a b i ha hb =>
    indep _ _ _ _ _ _ _ _
  have incmul : ∀ (i : ℕ) (a b : S i), M.mul (inc i a) (inc i b) = inc i (a * b) := by
    intro i a b
    exact Subtype.ext (val (inc i a) (inc i b) i a.2 b.2)
  -- the common identity
  have one_eq : ∀ i, (((1 : S i)) : α) = ((1 : S 0) : α) := by
    intro i
    induction i with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      have h1 : Set.inclusion (hS n) (1 : S n) * Set.inclusion (hS n) (1 : S n)
          = Set.inclusion (hS n) (1 : S n) := by rw [← hmul, mul_one]
      have h2 := mul_eq_left.1 h1
      exact (congrArg Subtype.val h2).symm
  let e : (⋃ i, S i : Set α) := inc 0 1
  have einc : ∀ i, inc i 1 = e := fun i => Subtype.ext (one_eq i)
  have assoc : ∀ a b c : (⋃ i, S i : Set α), M.mul (M.mul a b) c = M.mul a (M.mul b c) := by
    intro a b c
    let i := max (lv a) (max (lv b) (lv c))
    have ha : (a : α) ∈ S i := mono (le_max_left _ _) (hlv a)
    have hb : (b : α) ∈ S i := mono (le_trans (le_max_left _ _) (le_max_right _ _)) (hlv b)
    have hc : (c : α) ∈ S i := mono (le_trans (le_max_right _ _) (le_max_right _ _)) (hlv c)
    have ea : a = inc i ⟨a, ha⟩ := rfl
    have eb : b = inc i ⟨b, hb⟩ := rfl
    have ec : c = inc i ⟨c, hc⟩ := rfl
    rw [ea, eb, ec, incmul, incmul, incmul, incmul, mul_assoc]
  have onemul : ∀ a, M.mul e a = a := by
    intro a
    have ea : a = inc (lv a) ⟨a, hlv a⟩ := rfl
    rw [← einc (lv a)]
    conv_lhs => rw [ea]
    rw [incmul, one_mul]
  have invex : ∀ a, ∃ a', M.mul a' a = e := by
    intro a
    refine ⟨inc (lv a) (⟨a, hlv a⟩)⁻¹, ?_⟩
    have ea : a = inc (lv a) ⟨a, hlv a⟩ := rfl
    conv_lhs => arg 2; rw [ea]
    rw [incmul, inv_mul_cancel, einc]
  choose iv hiv using invex
  let I : Inv (⋃ i, S i : Set α) := ⟨iv⟩
  let O : One (⋃ i, S i : Set α) := ⟨e⟩
  let G : Group (⋃ i, S i : Set α) := Group.ofLeftAxioms assoc onemul hiv
  refine ⟨G, incmul, ?_⟩
  intro m' hm'
  apply Group.ext
  funext a b
  let i := max (lv a) (lv b)
  have ha : (a : α) ∈ S i := mono (le_max_left _ _) (hlv a)
  have hb : (b : α) ∈ S i := mono (le_max_right _ _) (hlv b)
  have ea : a = inc i ⟨a, ha⟩ := rfl
  have eb : b = inc i ⟨b, hb⟩ := rfl
  rw [ea, eb]
  exact (hm' i _ _).trans (incmul i _ _).symm

/-! ### Subgroups 17 -/

/-- The set `Q_n` of the exercise. -/
def Q (n : ℕ) : AddSubgroup ℚ where
  carrier := {x | ∃ k : ℤ, x = (k : ℚ) / (n.factorial : ℚ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨k, rfl⟩
    exact ⟨-k, by push_cast; ring⟩

lemma mem_Q (n : ℕ) (x : ℚ) : x ∈ Q n ↔ ∃ k : ℤ, x = (k : ℚ) / (n.factorial : ℚ) := Iff.rfl

lemma fac_ne (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero

lemma mem_Q_frac (a b n : ℕ) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    (a : ℚ) / b ∈ Q n ↔ b ∣ n.factorial := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [mem_Q]
  constructor
  · rintro ⟨k, hk⟩
    rw [div_eq_div_iff hb' (fac_ne n)] at hk
    have h1 : (a : ℤ) * n.factorial = k * b := by exact_mod_cast hk
    have h2 : (b : ℤ) ∣ (a : ℤ) * n.factorial := ⟨k, by rw [h1]; ring⟩
    have h3 : b ∣ a * n.factorial := by exact_mod_cast h2
    exact hab.symm.dvd_of_dvd_mul_left h3
  · rintro ⟨m, hm⟩
    refine ⟨(a : ℤ) * m, ?_⟩
    rw [div_eq_div_iff hb' (fac_ne n), hm]
    push_cast; ring

/-- x.grp.foundations.subgroups.17.solution -/
theorem subgroups17 :
    (∀ n, 1 ≤ n → ((Q n : Set ℚ) = {x | ∃ k : ℤ, x = (k : ℚ) / (n.factorial : ℚ)})) ∧
    (∀ n, Q n ≤ Q (n + 1)) ∧ (⋃ n ∈ Set.Ici 1, (Q n : Set ℚ)) = Set.univ ∧
    IsLeast {n | 1 ≤ n ∧ (7 / 30 : ℚ) ∈ Q n} 5 ∧
    IsLeast {n | 1 ≤ n ∧ (1 / 7 : ℚ) ∈ Q n} 7 ∧
    (∀ n, 1 ≤ n → Q n ≠ ⊤) := by
  have mono : Monotone Q := by
    apply monotone_nat_of_le_succ
    rintro n x ⟨k, rfl⟩
    refine ⟨k * (n + 1), ?_⟩
    rw [div_eq_div_iff (fac_ne _) (fac_ne _), Nat.factorial_succ]
    push_cast; ring
  have h30 : ∀ n, (7 / 30 : ℚ) ∈ Q n ↔ 30 ∣ n.factorial := by
    intro n
    have := mem_Q_frac 7 30 n (by norm_num) (by norm_num)
    simpa using this
  have h7 : ∀ n, (1 / 7 : ℚ) ∈ Q n ↔ 7 ∣ n.factorial := by
    intro n
    have := mem_Q_frac 1 7 n (by norm_num) (by norm_num)
    simpa using this
  refine ⟨fun n _ => rfl, fun n => mono (Nat.le_succ n), ?_, ⟨⟨by norm_num, ?_⟩, ?_⟩,
    ⟨⟨by norm_num, ?_⟩, ?_⟩, ?_⟩
  · rw [Set.eq_univ_iff_forall]
    intro x
    rw [Set.mem_iUnion₂]
    refine ⟨x.den, Set.mem_Ici.2 x.den_pos, ?_⟩
    obtain ⟨m, hm⟩ := Nat.dvd_factorial x.den_pos le_rfl
    refine ⟨x.num * m, ?_⟩
    have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hm0 : (m : ℚ) ≠ 0 := by
      intro h
      have : m = 0 := by exact_mod_cast h
      rw [this, mul_zero] at hm
      exact x.den.factorial_ne_zero hm
    conv_lhs => rw [← Rat.num_div_den x]
    rw [hm]; push_cast
    rw [mul_div_mul_right _ _ hm0]
  · rw [h30]; decide
  · rintro n ⟨_, hn⟩
    rw [h30] at hn
    by_contra h
    have : n ≤ 4 := by omega
    have h4 := hn.trans (Nat.factorial_dvd_factorial this)
    revert h4; decide
  · rw [h7]; decide
  · rintro n ⟨_, hn⟩
    rw [h7] at hn
    by_contra h
    have : n ≤ 6 := by omega
    have h6 := hn.trans (Nat.factorial_dvd_factorial this)
    revert h6; decide
  · intro n hn h
    have hmem : ((1 : ℕ) : ℚ) / ((n + 1).factorial : ℕ) ∈ Q n := by rw [h]; trivial
    rw [mem_Q_frac _ _ _ (Nat.factorial_ne_zero _) (Nat.coprime_one_left _)] at hmem
    have h1 := Nat.le_of_dvd n.factorial_pos hmem
    have h2 : n.factorial < (n + 1).factorial :=
      (Nat.factorial_lt (by omega)).2 (by omega)
    omega

/-! ### Subgroups 19 -/

/-- Addition modulo one on the rationals of `[0, 1)`. -/
def op1 (x y : ℚ) : ℚ := if x + y < 1 then x + y else x + y - 1

/-- A non-empty set of elements of finite order closed under the product is a subgroup. -/
lemma subgroup_of_finOrder {G : Type*} [Group G] (S : Set G) (hne : S.Nonempty)
    (hfo : ∀ x ∈ S, IsOfFinOrder x) (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) :
    ∃ H : Subgroup G, (H : Set G) = S := by
  have pw : ∀ x ∈ S, ∀ n : ℕ, x ^ (n + 1) ∈ S := by
    intro x hx n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ]; exact hmul _ ih _ hx
  have one : ∀ x ∈ S, (1 : G) ∈ S := by
    intro x hx
    have h := pw x hx (orderOf x - 1)
    have hp := (hfo x hx).orderOf_pos
    rwa [Nat.sub_add_cancel hp, pow_orderOf_eq_one] at h
  have inv : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    have hp := (hfo x hx).orderOf_pos
    have e : x⁻¹ = x ^ (orderOf x - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hp, pow_orderOf_eq_one]
    rcases Nat.eq_zero_or_pos (orderOf x - 1) with h | h
    · rw [e, h, pow_zero]; exact one x hx
    · have := pw x hx (orderOf x - 1 - 1)
      rwa [Nat.sub_add_cancel h, ← e] at this
  obtain ⟨a, ha⟩ := hne
  let H : Subgroup G :=
    { carrier := S
      one_mem' := one a ha
      mul_mem' := fun {x y} h1 h2 => hmul x h1 y h2
      inv_mem' := fun {x} h => inv x h }
  exact ⟨H, rfl⟩

/-- x.grp.foundations.subgroups.19.solution -/
theorem subgroups19 :
    (∀ S : Set ℚ, S ⊆ Set.Ico 0 1 → S.Nonempty → (∀ x ∈ S, ∀ y ∈ S, op1 x y ∈ S) →
      (0 : ℚ) ∈ S ∧ ∀ x ∈ S, ∃ y ∈ S, op1 x y = 0) ∧
    (¬ ∀ S : Set ℚ, S.Nonempty → (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) →
      ∃ H : AddSubgroup ℚ, (H : Set ℚ) = S) ∧
    (∀ S : Set ℂˣ, S.Nonempty → (∀ z ∈ S, ∃ n : ℕ, 0 < n ∧ z ^ n = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) → ∃ H : Subgroup ℂˣ, (H : Set ℂˣ) = S) ∧
    (¬ ∀ S : Set (Equiv.Perm ℤ), S.Nonempty → (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) →
      ∃ H : Subgroup (Equiv.Perm ℤ), (H : Set (Equiv.Perm ℤ)) = S) ∧
    (∀ x : ℚ, x ∈ Set.Ico (0 : ℚ) 1 → ∃ q : ℕ, 0 < q ∧ Int.fract ((q : ℚ) * x) = 0) ∧
    (let D : Set ℚ := {x | x ∈ Set.Ico (0 : ℚ) 1 ∧ ∃ (m : ℤ) (j : ℕ), x = m / 2 ^ j};
      D.Infinite ∧ D.Nonempty ∧ ∀ x ∈ D, ∀ y ∈ D, op1 x y ∈ D) ∧
    (let P : Set ℚ := {x | 0 < x};
      P.Nonempty ∧ (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) ∧ (0 : ℚ) ∉ P ∧
        ¬ ∃ H : AddSubgroup ℚ, (H : Set ℚ) = P) ∧
    (let T : Set (Equiv.Perm ℤ) := {f | ∃ k : ℤ, 0 < k ∧ f = Equiv.addRight k};
      T.Nonempty ∧ (∀ x ∈ T, ∀ y ∈ T, x * y ∈ T) ∧ (1 : Equiv.Perm ℤ) ∉ T ∧
        (Equiv.addRight (1 : ℤ))⁻¹ ∉ T ∧
        ¬ ∃ H : Subgroup (Equiv.Perm ℤ), (H : Set (Equiv.Perm ℤ)) = T) := by
  have pos : let P : Set ℚ := {x | 0 < x};
      P.Nonempty ∧ (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) ∧ (0 : ℚ) ∉ P ∧
        ¬ ∃ H : AddSubgroup ℚ, (H : Set ℚ) = P := by
    intro P
    refine ⟨⟨1, show (0 : ℚ) < 1 by norm_num⟩, fun x hx y hy => add_pos (α := ℚ) hx hy,
      lt_irrefl (0 : ℚ), ?_⟩
    rintro ⟨H, hH⟩
    have h0 : (0 : ℚ) ∈ (H : Set ℚ) := H.zero_mem
    rw [hH] at h0
    exact lt_irrefl (0 : ℚ) h0
  have shifts : let T : Set (Equiv.Perm ℤ) := {f | ∃ k : ℤ, 0 < k ∧ f = Equiv.addRight k};
      T.Nonempty ∧ (∀ x ∈ T, ∀ y ∈ T, x * y ∈ T) ∧ (1 : Equiv.Perm ℤ) ∉ T ∧
        (Equiv.addRight (1 : ℤ))⁻¹ ∉ T ∧
        ¬ ∃ H : Subgroup (Equiv.Perm ℤ), (H : Set (Equiv.Perm ℤ)) = T := by
    intro T
    have one : (1 : Equiv.Perm ℤ) ∉ T := by
      rintro ⟨k, hk, e⟩
      have := congrArg (fun f : Equiv.Perm ℤ => f 0) e
      simp at this
      omega
    refine ⟨⟨_, 1, by norm_num, rfl⟩, ?_, one, ?_, ?_⟩
    · rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩
      refine ⟨l + k, by omega, ?_⟩
      ext x
      simp [add_assoc]
    · rintro ⟨k, hk, e⟩
      have := congrArg (fun f : Equiv.Perm ℤ => f (Equiv.addRight (1 : ℤ) 0)) e
      simp at this
      omega
    · rintro ⟨H, hH⟩
      have h1 : (1 : Equiv.Perm ℤ) ∈ (H : Set (Equiv.Perm ℤ)) := H.one_mem
      rw [hH] at h1
      exact one h1
  have fin : ∀ x : ℚ, x ∈ Set.Ico (0 : ℚ) 1 → ∃ q : ℕ, 0 < q ∧ Int.fract ((q : ℚ) * x) = 0 := by
    intro x _
    refine ⟨x.den, x.den_pos, ?_⟩
    rw [mul_comm, Rat.mul_den_eq_num, Int.fract_intCast]
  have dyadic : let D : Set ℚ := {x | x ∈ Set.Ico (0 : ℚ) 1 ∧ ∃ (m : ℤ) (j : ℕ), x = m / 2 ^ j};
      D.Infinite ∧ D.Nonempty ∧ ∀ x ∈ D, ∀ y ∈ D, op1 x y ∈ D := by
    intro D
    have mem : ∀ j : ℕ, (1 : ℚ) / 2 ^ (j + 1) ∈ D := by
      intro j
      refine ⟨⟨by positivity, ?_⟩, 1, j + 1, by norm_num⟩
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by norm_num) (by omega)
    refine ⟨?_, ⟨_, mem 0⟩, ?_⟩
    · refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => (1 : ℚ) / 2 ^ (j + 1)) ?_ mem
      intro a b h
      simp only [one_div, inv_inj] at h
      have := pow_right_injective₀ (M₀ := ℚ) (by norm_num) (by norm_num) h
      omega
    · rintro x ⟨⟨x0, x1⟩, m, j, hx⟩ y ⟨⟨y0, y1⟩, n, k, hy⟩
      have hs : x + y = ((m * 2 ^ k + n * 2 ^ j : ℤ) : ℚ) / 2 ^ (j + k) := by
        rw [hx, hy, pow_add, div_add_div _ _ (by positivity) (by positivity)]
        push_cast; ring
      unfold op1
      split_ifs with h
      · exact ⟨⟨by linarith, h⟩, _, _, hs⟩
      · refine ⟨⟨by linarith, by linarith⟩, m * 2 ^ k + n * 2 ^ j - 2 ^ (j + k), j + k, ?_⟩
        rw [hs, Int.cast_sub, sub_div]
        push_cast
        rw [div_self (by positivity : (2 : ℚ) ^ (j + k) ≠ 0)]
  refine ⟨?_, ?_, ?_, ?_, fin, dyadic, pos, shifts⟩
  · intro S hS hne hcl
    have fr : ∀ x y : ℚ, x ∈ S → y ∈ S → op1 x y = Int.fract (x + y) := by
      intro x y hx hy
      obtain ⟨x0, x1⟩ := hS hx
      obtain ⟨y0, y1⟩ := hS hy
      unfold op1
      symm
      split_ifs with h
      · rw [Int.fract_eq_self]; exact ⟨by linarith, h⟩
      · rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, 1, by push_cast; ring⟩
    have mult : ∀ x ∈ S, ∀ n : ℕ, Int.fract (((n : ℚ) + 1) * x) ∈ S := by
      intro x hx n
      induction n with
      | zero =>
        have : Int.fract x = x := Int.fract_eq_self.2 (hS hx)
        simpa [this] using hx
      | succ n ih =>
        have h := hcl _ ih _ hx
        rw [fr _ _ ih hx] at h
        have e : Int.fract (Int.fract (((n : ℚ) + 1) * x) + x)
            = Int.fract ((((n + 1 : ℕ) : ℚ) + 1) * x) := by
          rw [Int.fract_eq_fract]
          refine ⟨-⌊((n : ℚ) + 1) * x⌋, ?_⟩
          unfold Int.fract
          push_cast; ring
        rwa [e] at h
    have dmul : ∀ x : ℚ, ∀ m : ℕ, ∃ k : ℤ, ((m * x.den : ℕ) : ℚ) * x = k := by
      intro x m
      refine ⟨m * x.num, ?_⟩
      have := Rat.mul_den_eq_num x
      push_cast
      rw [← this]; ring
    have zero : ∀ x ∈ S, (0 : ℚ) ∈ S := by
      intro x hx
      have h := mult x hx (x.den - 1)
      have e : ((x.den - 1 : ℕ) : ℚ) + 1 = x.den := by
        have := x.den_pos
        exact_mod_cast Nat.sub_add_cancel this
      rw [e, mul_comm, Rat.mul_den_eq_num, Int.fract_intCast] at h
      exact h
    obtain ⟨a, ha⟩ := hne
    have z := zero a ha
    refine ⟨z, fun x hx => ?_⟩
    have neg : Int.fract (-x) ∈ S := by
      rcases Nat.lt_or_ge x.den 2 with h | h
      · have hd : x.den = 1 := by have := x.den_pos; omega
        have hx1 : x = x.num := (Rat.den_eq_one_iff x).1 hd |>.symm
        have : Int.fract (-x) = 0 := by
          rw [hx1, ← Int.cast_neg, Int.fract_intCast]
        rw [this]; exact z
      · have h' := mult x hx (x.den - 2)
        have e : ((x.den - 2 : ℕ) : ℚ) + 1 = (x.den : ℚ) - 1 := by
          rw [Nat.cast_sub h]; push_cast; ring
        have e2 : Int.fract (((x.den : ℚ) - 1) * x) = Int.fract (-x) := by
          rw [Int.fract_eq_fract]
          refine ⟨x.num, ?_⟩
          have := Rat.mul_den_eq_num x
          rw [← this]; ring
        rwa [e, e2] at h'
    refine ⟨_, neg, ?_⟩
    rw [fr _ _ hx neg]
    have : Int.fract (x + Int.fract (-x)) = Int.fract (0 : ℚ) := by
      rw [Int.fract_eq_fract]
      refine ⟨-⌊-x⌋, ?_⟩
      unfold Int.fract
      push_cast; ring
    simpa using this
  · intro h
    exact pos.2.2.2 (h _ pos.1 pos.2.1)
  · intro S hne hfo hcl
    exact subgroup_of_finOrder S hne
      (fun z hz => isOfFinOrder_iff_pow_eq_one.2 (hfo z hz)) hcl
  · intro h
    exact shifts.2.2.2.2 (h _ shifts.1 shifts.2.1)

/-! ### Subgroups 18 -/

lemma cyclic_sub_eq {G : Type*} [Group G] [Finite G] [IsCyclic G] (H K : Subgroup G)
    (h : Nat.card H = Nat.card K) : H = K := by
  classical
  have := Fintype.ofFinite G
  have key : ∀ L : Subgroup G, (L : Set G) = {x | x ^ Nat.card L = 1} := by
    intro L
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · intro x hx
      exact orderOf_dvd_iff_pow_eq_one.1 (L.orderOf_dvd_natCard hx)
    · have hp : 0 < Nat.card L := Nat.card_pos
      have := IsCyclic.card_pow_eq_one_le (α := G) hp
      have e1 : (L : Set G).ncard = Nat.card L := (Nat.card_coe_set_eq (L : Set G)).symm
      rw [e1, Set.ncard_eq_toFinset_card']
      convert this using 2
      ext x; simp
  apply SetLike.coe_injective
  rw [key H, key K, h]

lemma cyclic_count (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Nat.card (Subgroup G) = (Nat.card G).divisors.card := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hn : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  have h0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have mem : ∀ H : Subgroup G, Nat.card H ∈ (Nat.card G).divisors := fun H =>
    Nat.mem_divisors.2 ⟨H.card_subgroup_dvd_card, h0⟩
  let f : Subgroup G → (Nat.card G).divisors := fun H => ⟨Nat.card H, mem H⟩
  have bij : Function.Bijective f := by
    constructor
    · intro H K h
      exact cyclic_sub_eq H K (congrArg Subtype.val h)
    · rintro ⟨d, hd⟩
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.1 hd
      refine ⟨Subgroup.zpowers (g ^ (Nat.card G / d)), Subtype.ext ?_⟩
      show Nat.card (Subgroup.zpowers (g ^ (Nat.card G / d))) = d
      rw [Nat.card_zpowers, orderOf_pow_of_dvd, hn, Nat.div_div_self hdvd h0]
      · have := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero h0)
        exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd) this).ne'
      · rw [hn]; exact Nat.div_dvd_of_dvd hdvd
  rw [Nat.card_eq_of_bijective f bij, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- x.grp.foundations.subgroups.18.solution, part (a): the counts for `n = 1, ..., 12`, and the
conjecture, proved. -/
theorem subgroups18_a :
    ((List.range' 1 12).map (fun n => n.divisors.card) = [1, 2, 2, 3, 2, 4, 2, 4, 3, 4, 2, 6]) ∧
    (∀ n : ℕ, n ≠ 0 → Nat.card (AddSubgroup (ZMod n)) = n.divisors.card) ∧
    (∀ n d : ℕ, n ≠ 0 → d ∣ n →
      Nat.card (AddSubgroup.zmultiples (d : ZMod n)) = n / d ∧
      (∀ x : ZMod n, x ∈ AddSubgroup.zmultiples (d : ZMod n) ↔ ∃ k : ℤ, x = ((k * d : ℤ) : ZMod n)) ∧
      ∀ H : AddSubgroup (ZMod n), Nat.card H = n / d → H = AddSubgroup.zmultiples (d : ZMod n)) ∧
    (∀ n : ℕ, n ≠ 0 → ∀ H : AddSubgroup (ZMod n),
      ∃ d, d ∣ n ∧ H = AddSubgroup.zmultiples (d : ZMod n)) := by
  have eqv : ∀ n : ℕ, AddSubgroup (ZMod n) ≃ Subgroup (Multiplicative (ZMod n)) := fun n =>
    AddSubgroup.toSubgroup.toEquiv
  have uniq : ∀ n : ℕ, n ≠ 0 → ∀ H K : AddSubgroup (ZMod n), Nat.card H = Nat.card K → H = K := by
    intro n hn H K h
    have : NeZero n := ⟨hn⟩
    have h' := cyclic_sub_eq (G := Multiplicative (ZMod n)) (AddSubgroup.toSubgroup H)
      (AddSubgroup.toSubgroup K) h
    exact AddSubgroup.toSubgroup.injective h'
  have card : ∀ n d : ℕ, n ≠ 0 → d ∣ n →
      Nat.card (AddSubgroup.zmultiples (d : ZMod n)) = n / d := by
    intro n d hn hd
    have : NeZero n := ⟨hn⟩
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe d hn, Nat.gcd_eq_right hd]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro n hn
    have : NeZero n := ⟨hn⟩
    rw [Nat.card_congr (eqv n), cyclic_count]
    congr 2
    exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)
  · intro n d hn hd
    refine ⟨card n d hn hd, ?_, fun H hH => uniq n hn _ _ (hH.trans (card n d hn hd).symm)⟩
    intro x
    rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩
  · intro n hn H
    have : NeZero n := ⟨hn⟩
    have h1 : Nat.card H ∣ n := by
      have := H.card_addSubgroup_dvd_card
      rwa [Nat.card_zmod] at this
    refine ⟨n / Nat.card H, Nat.div_dvd_of_dvd h1, uniq n hn _ _ ?_⟩
    rw [card n _ hn (Nat.div_dvd_of_dvd h1), Nat.div_div_self h1 hn]

/-- x.grp.foundations.subgroups.18.solution, part (b). -/
theorem subgroups18_b (G : Type u) [Group G] [Infinite G] : Infinite (Subgroup G) := by
  rw [← not_finite_iff_infinite]
  intro hfin
  have : Finite G := by
    by_cases h : ∀ g : G, IsOfFinOrder g
    · have cover : (Set.univ : Set G)
          ⊆ ⋃ H ∈ {H : Subgroup G | (H : Set G).Finite}, (H : Set G) := by
        intro g _
        rw [Set.mem_iUnion₂]
        exact ⟨Subgroup.zpowers g, (h g).finite_zpowers, Subgroup.mem_zpowers g⟩
      have f : (⋃ H ∈ {H : Subgroup G | (H : Set G).Finite}, (H : Set G)).Finite :=
        Set.Finite.biUnion (Set.toFinite _) (fun H hH => hH)
      exact Set.finite_univ_iff.1 (f.subset cover)
    · push Not at h
      obtain ⟨g, hg⟩ := h
      have inj : Function.Injective (fun m : ℕ => Subgroup.zpowers (g ^ (m + 1))) := by
        have le : ∀ a b : ℕ, Subgroup.zpowers (g ^ (a + 1)) = Subgroup.zpowers (g ^ (b + 1)) →
            b + 1 ∣ a + 1 := by
          intro a b hab
          have : g ^ (a + 1) ∈ Subgroup.zpowers (g ^ (b + 1)) := by
            rw [← hab]; exact Subgroup.mem_zpowers _
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 this
          rw [← zpow_natCast g (b + 1), ← zpow_mul, ← zpow_natCast g (a + 1)] at hk
          have := injective_zpow_iff_not_isOfFinOrder.2 hg hk
          exact Int.natCast_dvd_natCast.1 ⟨k, this.symm⟩
        intro a b hab
        have := Nat.dvd_antisymm (le b a hab.symm) (le a b hab)
        omega
      have := Finite.of_injective _ inj
      exact (not_finite ℕ).elim
  exact not_finite G

/-- x.grp.foundations.subgroups.18.solution, part (c). -/
theorem subgroups18_c (G : Type u) [Group G] [Nontrivial G]
    (h : ∀ g : G, Subgroup.zpowers g ≠ ⊤) :
    ∀ x : G, ∃ H : Subgroup G, H ≠ ⊥ ∧ H ≠ ⊤ ∧ x ∈ H := by
  have nb : ∀ g : G, g ≠ 1 → Subgroup.zpowers g ≠ ⊥ := fun g hg h' =>
    hg (Subgroup.zpowers_eq_bot.1 h')
  intro x
  by_cases hx : x = 1
  · obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact ⟨_, nb g hg, h g, hx ▸ one_mem _⟩
  · exact ⟨_, nb x hx, h x, Subgroup.mem_zpowers x⟩

lemma finite_of_count (G : Type*) [Group G] (h : Nat.card (Subgroup G) ≠ 0) : Finite G := by
  by_contra hf
  have : Infinite G := not_finite_iff_infinite.1 hf
  have := subgroups18_b G
  exact h Nat.card_eq_zero_of_infinite

lemma card_divisors_prod (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
  Nat.card_divisors hn

lemma card_divisors_pow (p k : ℕ) (hp : p.Prime) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

lemma card_divisors_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    (p * q).divisors.card = 4 := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 h
  rw [Nat.Coprime.card_divisors_mul hc]
  have a := card_divisors_pow p 1 hp
  have b := card_divisors_pow q 1 hq
  rw [pow_one] at a b
  rw [a, b]

lemma eq_prod_pow (n : ℕ) (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rfl

lemma divisors_shape (n : ℕ) (hn : n ≠ 0) (hc : 2 ≤ n.divisors.card) :
    (∃ p k, p.Prime ∧ n = p ^ k ∧ n.divisors.card = k + 1) ∨
    (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q ∧ n.divisors.card = 4) ∨
    6 ≤ n.divisors.card := by
  have hprod := card_divisors_prod n hn
  have hpos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := by
    intro p hp
    have := Nat.mem_primeFactors.1 hp
    exact this.1.factorization_pos_of_dvd hn this.2.1
  have hne : n.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.prod_empty] at hprod
    omega
  have hself := eq_prod_pow n hn
  rcases Nat.lt_or_ge n.primeFactors.card 2 with h1 | h1
  · have : n.primeFactors.card = 1 := by
      have := hne.card_pos; omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 this
    have pp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
    refine Or.inl ⟨p, n.factorization p, pp, ?_, ?_⟩
    · rwa [hp, Finset.prod_singleton] at hself
    · rwa [hp, Finset.prod_singleton] at hprod
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h1
    have pp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have qq : q.Prime := Nat.prime_of_mem_primeFactors hq
    have ha := hpos p hp
    have hb := hpos q hq
    rcases Nat.lt_or_ge n.primeFactors.card 3 with h2 | h2
    · have e : n.primeFactors = {p, q} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hpq]; omega
      rw [e, Finset.prod_pair hpq] at hprod hself
      by_cases h : n.factorization p = 1 ∧ n.factorization q = 1
      · refine Or.inr (Or.inl ⟨p, q, pp, qq, hpq, ?_, ?_⟩)
        · rwa [h.1, h.2, pow_one, pow_one] at hself
        · rw [hprod, h.1, h.2]
          <;> rfl
      · refine Or.inr (Or.inr ?_)
        rw [hprod]
        have : 2 ≤ n.factorization p ∨ 2 ≤ n.factorization q := by omega
        rcases this with h | h
        · exact Nat.mul_le_mul (show 3 ≤ n.factorization p + 1 by omega)
            (show 2 ≤ n.factorization q + 1 by omega)
        · exact Nat.mul_le_mul (show 2 ≤ n.factorization p + 1 by omega)
            (show 3 ≤ n.factorization q + 1 by omega)
    · refine Or.inr (Or.inr ?_)
      have h8 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod' (fun p hp => by have := hpos p hp; omega)
      have : 2 ^ 3 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by omega) h2
      omega

abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

lemma v4_sets : (Finset.univ.filter fun s : Finset V4 => 1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s).card = 5 := by decide

lemma q8_sets : (Finset.univ.filter fun s : Finset (QuaternionGroup 2) => 1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s).card = 6 := by
  decide +kernel

lemma q8_list : ∀ s : Finset (QuaternionGroup 2), (1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) →
    s = {1} ∨ s = {1, .a 2} ∨ s = {1, .a 1, .a 2, .a 3} ∨ s = {1, .a 2, .xa 0, .xa 2} ∨
      s = {1, .a 2, .xa 1, .xa 3} ∨ s = Finset.univ := by
  decide +kernel

lemma v4_count : Nat.card (Subgroup V4) = 5 := by
  classical
  have sq : ∀ x : V4, x * x = 1 := by decide
  -- subgroups are the finite sets containing `1` and closed under multiplication
  let P : Finset V4 → Prop := fun s => 1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s
  have : DecidablePred P := fun s => by unfold P; infer_instance
  have e : Subgroup V4 ≃ {s : Finset V4 // P s} :=
    { toFun := fun H => ⟨Finset.univ.filter (· ∈ H), by simp [P], by
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
        exact mul_mem ha hb⟩
      invFun := fun s =>
        { carrier := (s.1 : Set V4)
          one_mem' := s.2.1
          mul_mem' := fun {a b} ha hb => s.2.2 a ha b hb
          inv_mem' := fun {a} ha => by
            have : a⁻¹ = a := inv_eq_of_mul_eq_one_right (sq a)
            rw [this]; exact ha }
      left_inv := fun H => by ext x; simp
      right_inv := fun s => by
        apply Subtype.ext
        ext x
        simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert v4_sets

lemma v4_not_cyclic : ¬ IsCyclic V4 := by
  intro h
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := V4)
  have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
  have h2 : orderOf g ∣ 2 := by
    exact orderOf_dvd_of_pow_eq_one ((by decide : ∀ x : V4, x ^ 2 = 1) g)
  have h4 : Nat.card V4 = 4 := by rw [Nat.card_eq_fintype_card]; rfl
  rw [h1, h4] at h2
  omega

lemma noncyclic_count (G : Type*) [Group G] [Finite G] (hc : ¬ IsCyclic G) :
    5 ≤ Nat.card (Subgroup G) ∧ (Nat.card (Subgroup G) = 5 → Nonempty (G ≃* V4)) := by
  classical
  have := Fintype.ofFinite G
  have : Finite (Subgroup G) := Finite.of_injective (fun H => (H : Set G)) SetLike.coe_injective
  have := Fintype.ofFinite (Subgroup G)
  have nt : Nontrivial G := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h; exact hc inferInstance
  have nz : ∀ g : G, Subgroup.zpowers g ≠ ⊤ := by
    intro g h
    exact hc ⟨g, fun x => Subgroup.mem_zpowers_iff.1 (h ▸ Subgroup.mem_top x)⟩
  let M : Finset (Subgroup G) := Finset.univ \ {⊥, ⊤}
  have mem : ∀ H, H ∈ M ↔ H ≠ ⊥ ∧ H ≠ ⊤ := by
    intro H; simp [M]
  have cover : ∀ x : G, ∃ H ∈ M, x ∈ H := by
    intro x
    obtain ⟨H, h1, h2, h3⟩ := subgroups18_c G nz x
    exact ⟨H, (mem H).2 ⟨h1, h2⟩, h3⟩
  have hbt : (⊥ : Subgroup G) ≠ ⊤ := bot_ne_top
  have hM : M.card + 2 = Nat.card (Subgroup G) := by
    have h2 : ({⊥, ⊤} : Finset (Subgroup G)).card = 2 := Finset.card_pair hbt
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({⊥, ⊤} : Finset (Subgroup G)))
    rw [h2] at this
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact this
  have three : 3 ≤ M.card := by
    by_contra h
    have : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 := by omega
    rcases this with h | h | h
    · rw [Finset.card_eq_zero] at h
      obtain ⟨H, hH, _⟩ := cover 1
      rw [h] at hH
      exact absurd hH (by simp)
    · obtain ⟨A, hA⟩ := Finset.card_eq_one.1 h
      have hAm : A ∈ M := by rw [hA]; simp
      apply ((mem A).1 hAm).2
      rw [Subgroup.eq_top_iff']
      intro x
      obtain ⟨H, hH, hx⟩ := cover x
      rw [hA, Finset.mem_singleton] at hH
      exact hH ▸ hx
    · obtain ⟨A, B, _, hAB⟩ := Finset.card_eq_two.1 h
      have hAm : A ∈ M := by rw [hAB]; simp
      have hBm : B ∈ M := by rw [hAB]; simp
      apply not_union_two A B ((mem A).1 hAm).2 ((mem B).1 hBm).2
      intro x
      obtain ⟨H, hH, hx⟩ := cover x
      rw [hAB, Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl
      exacts [Or.inl hx, Or.inr hx]
  refine ⟨by omega, fun h5 => ?_⟩
  obtain ⟨H, K, L, hHK, hHL, hKL, hM3⟩ := Finset.card_eq_three.1 (show M.card = 3 by omega)
  have hH := (mem H).1 (by rw [hM3]; simp)
  have hK := (mem K).1 (by rw [hM3]; simp)
  have hL := (mem L).1 (by rw [hM3]; simp)
  have union : ∀ x : G, x ∈ H ∨ x ∈ K ∨ x ∈ L := by
    intro x
    obtain ⟨X, hX, hx⟩ := cover x
    rw [hM3] at hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    exacts [Or.inl hx, Or.inr (Or.inl hx), Or.inr (Or.inr hx)]
  obtain ⟨_, ⟨_, i1, i2⟩, iH, _, _⟩ := subgroups15 G H K L hH.2 hK.2 hL.2 union
  have notle : ∀ X Y Z : Subgroup G, Y ≠ ⊤ → Z ≠ ⊤ → (∀ x : G, x ∈ X ∨ x ∈ Y ∨ x ∈ Z) →
      ¬ X ≤ Y := by
    intro X Y Z hY hZ h hle
    obtain ⟨a, ha, ha1, _⟩ := three_nonempty X Y Z hY hZ h
    exact ha1 (hle ha)
  have D : H ⊓ K = ⊥ := by
    by_contra hD
    have hDm : H ⊓ K ∈ M := (mem _).2 ⟨hD, fun h => hH.2 (top_le_iff.1 (h ▸ inf_le_left))⟩
    rw [hM3] at hDm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hDm
    rcases hDm with e | e | e
    · exact notle H K L hK.2 hL.2 union (e ▸ inf_le_right)
    · exact notle K H L hH.2 hL.2 (fun x => by rcases union x with h | h | h <;> tauto)
        (e ▸ inf_le_left)
    · have : L ≤ H := by rw [← e]; exact inf_le_left
      exact notle L H K hH.2 hK.2 (fun x => by rcases union x with h | h | h <;> tauto) this
  have D2 : K ⊓ L = ⊥ := by rw [← i1, D]
  have D3 : L ⊓ H = ⊥ := by rw [← i2, D2]
  obtain ⟨_, ⟨_, _, _⟩, _, iK, _⟩ := subgroups15 G H K L hH.2 hK.2 hL.2 union
  -- `H` embeds in the two left cosets of `K`
  have hcard2 : Nat.card H = 2 := by
    have inj : Function.Injective (fun h : H => (QuotientGroup.mk (h : G) : G ⧸ K)) := by
      intro a b hab
      have h1 : (a : G)⁻¹ * b ∈ K := QuotientGroup.eq.1 hab
      have h2 : (a : G)⁻¹ * b ∈ H ⊓ K := Subgroup.mem_inf.2 ⟨H.mul_mem (H.inv_mem a.2) b.2, h1⟩
      rw [D, Subgroup.mem_bot, inv_mul_eq_one] at h2
      exact Subtype.ext h2
    have le := Nat.card_le_card_of_injective _ inj
    have : Nat.card (G ⧸ K) = 2 := iK
    have gt := (Subgroup.one_lt_card_iff_ne_bot H).2 hH.1
    omega
  have h4 : Nat.card G = 4 := by
    rw [← H.card_mul_index, hcard2, iH]
  have sq : ∀ g : G, g ^ 2 = 1 := by
    intro g
    have h1 : orderOf g ∣ 2 ^ 2 := by
      have := orderOf_dvd_natCard g
      rwa [h4] at this
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
    have : k ≠ 2 := by
      intro h
      rw [h] at e
      have : IsCyclic G := isCyclic_of_orderOf_eq_card g (by rw [e, h4]; rfl)
      exact hc this
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [e]
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> norm_num
  have v4c : Nat.card V4 = 4 := by rw [Nat.card_eq_fintype_card]; rfl
  have e2 : Monoid.exponent G = 2 := by
    have h1 : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one sq
    rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h | h
    · exact absurd (Monoid.exp_eq_one_iff.1 h) (not_subsingleton G)
    · exact h
  have : IsKleinFour G := ⟨h4, e2⟩
  have : IsKleinFour V4 := by
    refine ⟨v4c, ?_⟩
    have h1 : Monoid.exponent V4 ∣ 2 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
    rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h | h
    · exact absurd (Monoid.exp_eq_one_iff.1 h) (not_subsingleton V4)
    · exact h
  exact IsKleinFour.nonempty_mulEquiv

/-- x.grp.foundations.subgroups.18.solution, parts (d) and (e). -/
theorem subgroups18_de (G : Type u) [Group G] :
    (Nat.card (Subgroup G) = 1 ↔ Subsingleton G) ∧
    (Nat.card (Subgroup G) = 2 ↔ IsCyclic G ∧ (Nat.card G).Prime) ∧
    (Nat.card (Subgroup G) = 3 ↔ IsCyclic G ∧ ∃ p, p.Prime ∧ Nat.card G = p ^ 2) ∧
    (Nat.card (Subgroup G) = 4 ↔ IsCyclic G ∧ ((∃ p, p.Prime ∧ Nat.card G = p ^ 3) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p * q))) ∧
    (Nat.card (Subgroup G) = 5 ↔ (IsCyclic G ∧ ∃ p, p.Prime ∧ Nat.card G = p ^ 4) ∨
      Nonempty (G ≃* V4)) := by
  have one : Nat.card (Subgroup G) = 1 ↔ Subsingleton G := by
    rw [Nat.card_eq_one_iff_unique]
    constructor
    · rintro ⟨h, _⟩
      exact Subgroup.subsingleton_iff.1 h
    · intro h
      exact ⟨Subgroup.subsingleton_iff.2 h, ⟨⊥⟩⟩
  -- a finite cyclic group
  have cyc : ∀ k, k ≠ 0 → IsCyclic G → Nat.card G ≠ 0 →
      (Nat.card (Subgroup G) = k ↔ (Nat.card G).divisors.card = k) := by
    intro k _ hc h0
    have : Finite G := Nat.finite_of_card_ne_zero h0
    rw [cyclic_count]
  have split : ∀ k, 2 ≤ k → k ≤ 4 → Nat.card (Subgroup G) = k →
      IsCyclic G ∧ Nat.card G ≠ 0 ∧ (Nat.card G).divisors.card = k := by
    intro k k2 k4 h
    have : Finite G := finite_of_count G (by omega)
    have hc : IsCyclic G := by
      by_contra hc
      have := (noncyclic_count G hc).1
      omega
    have h0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
    exact ⟨hc, h0, (cyc k (by omega) hc h0).1 h⟩
  have back : ∀ n k : ℕ, Nat.card G = n → n ≠ 0 → k ≠ 0 → IsCyclic G →
      n.divisors.card = k → Nat.card (Subgroup G) = k := by
    intro n k hn h0 hk hc h
    exact (cyc k hk hc (hn ▸ h0)).2 (hn ▸ h)
  refine ⟨one, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨hc, h0, hd⟩ := split 2 le_rfl (by omega) h
      refine ⟨hc, ?_⟩
      rcases divisors_shape _ h0 (by omega) with ⟨p, k, pp, e, c⟩ | ⟨p, q, _, _, _, _, c⟩ | c
      · have : k = 1 := by omega
        rw [e, this, pow_one]; exact pp
      · omega
      · omega
    · rintro ⟨hc, hp⟩
      exact back _ 2 rfl hp.ne_zero (by omega) hc (by
        have := card_divisors_pow _ 1 hp
        rwa [pow_one] at this)
  · constructor
    · intro h
      obtain ⟨hc, h0, hd⟩ := split 3 (by omega) (by omega) h
      refine ⟨hc, ?_⟩
      rcases divisors_shape _ h0 (by omega) with ⟨p, k, pp, e, c⟩ | ⟨p, q, _, _, _, _, c⟩ | c
      · have : k = 2 := by omega
        exact ⟨p, pp, by rw [e, this]⟩
      · omega
      · omega
    · rintro ⟨hc, p, pp, e⟩
      exact back _ 3 e (pow_ne_zero _ pp.ne_zero) (by omega) hc (card_divisors_pow p 2 pp)
  · constructor
    · intro h
      obtain ⟨hc, h0, hd⟩ := split 4 (by omega) le_rfl h
      refine ⟨hc, ?_⟩
      rcases divisors_shape _ h0 (by omega) with ⟨p, k, pp, e, c⟩ | ⟨p, q, pp, qq, ne, e, c⟩ | c
      · have : k = 3 := by omega
        exact Or.inl ⟨p, pp, by rw [e, this]⟩
      · exact Or.inr ⟨p, q, pp, qq, ne, e⟩
      · omega
    · rintro ⟨hc, ⟨p, pp, e⟩ | ⟨p, q, pp, qq, ne, e⟩⟩
      · exact back _ 4 e (pow_ne_zero _ pp.ne_zero) (by omega) hc (card_divisors_pow p 3 pp)
      · exact back _ 4 e (mul_ne_zero pp.ne_zero qq.ne_zero) (by omega) hc
          (card_divisors_pq p q pp qq ne)
  · constructor
    · intro h
      have : Finite G := finite_of_count G (by omega)
      by_cases hc : IsCyclic G
      · refine Or.inl ⟨hc, ?_⟩
        have h0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
        have hd := (cyc 5 (by omega) hc h0).1 h
        rcases divisors_shape _ h0 (by omega) with ⟨p, k, pp, e, c⟩ | ⟨p, q, _, _, _, _, c⟩ | c
        · have : k = 4 := by omega
          exact ⟨p, pp, by rw [e, this]⟩
        · omega
        · omega
      · exact Or.inr ((noncyclic_count G hc).2 h)
    · rintro (⟨hc, p, pp, e⟩ | ⟨⟨f⟩⟩)
      · exact back _ 5 e (pow_ne_zero _ pp.ne_zero) (by omega) hc (card_divisors_pow p 4 pp)
      · rw [Nat.card_congr f.mapSubgroup.toEquiv, v4_count]

/-- x.grp.foundations.subgroups.18.solution, all parts together. -/
theorem subgroups18_all :
    (      ((List.range' 1 12).map (fun n => n.divisors.card) = [1, 2, 2, 3, 2, 4, 2, 4, 3, 4, 2, 6]) ∧
      (∀ n : ℕ, n ≠ 0 → Nat.card (AddSubgroup (ZMod n)) = n.divisors.card) ∧
      (∀ n d : ℕ, n ≠ 0 → d ∣ n →
      Nat.card (AddSubgroup.zmultiples (d : ZMod n)) = n / d ∧
      (∀ x : ZMod n, x ∈ AddSubgroup.zmultiples (d : ZMod n) ↔ ∃ k : ℤ, x = ((k * d : ℤ) : ZMod n)) ∧
      ∀ H : AddSubgroup (ZMod n), Nat.card H = n / d → H = AddSubgroup.zmultiples (d : ZMod n)) ∧
      (∀ n : ℕ, n ≠ 0 → ∀ H : AddSubgroup (ZMod n),
      ∃ d, d ∣ n ∧ H = AddSubgroup.zmultiples (d : ZMod n))) ∧
    (∀ (G : Type u) [Group G] [Infinite G],
      Infinite (Subgroup G)) ∧
    (∀ (G : Type u) [Group G] [Nontrivial G]
    (h : ∀ g : G, Subgroup.zpowers g ≠ ⊤),
      ∀ x : G, ∃ H : Subgroup G, H ≠ ⊥ ∧ H ≠ ⊤ ∧ x ∈ H) ∧
    (∀ (G : Type u) [Group G],
      (Nat.card (Subgroup G) = 1 ↔ Subsingleton G) ∧
      (Nat.card (Subgroup G) = 2 ↔ IsCyclic G ∧ (Nat.card G).Prime) ∧
      (Nat.card (Subgroup G) = 3 ↔ IsCyclic G ∧ ∃ p, p.Prime ∧ Nat.card G = p ^ 2) ∧
      (Nat.card (Subgroup G) = 4 ↔ IsCyclic G ∧ ((∃ p, p.Prime ∧ Nat.card G = p ^ 3) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p * q))) ∧
      (Nat.card (Subgroup G) = 5 ↔ (IsCyclic G ∧ ∃ p, p.Prime ∧ Nat.card G = p ^ 4) ∨
      Nonempty (G ≃* V4))) :=
  ⟨@subgroups18_a, @subgroups18_b, @subgroups18_c, @subgroups18_de⟩

/-! ### Witnesses -/

lemma comm_of_card_lt_six (G : Type*) [Group G] [Finite G] (h : Nat.card G < 6) :
    ∀ a b : G, a * b = b * a := by
  have h0 : 0 < Nat.card G := Nat.card_pos
  have prime : ∀ p, p.Prime → Nat.card G = p → ∀ a b : G, a * b = b * a := by
    intro p pp hp a b
    have : Fact p.Prime := ⟨pp⟩
    have : IsCyclic G := isCyclic_of_prime_card hp
    letI := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 := by
    omega
  rcases this with h | h | h | h | h
  · have := (Nat.card_eq_one_iff_unique.1 h).1
    intro a b; exact Subsingleton.elim _ _
  · exact prime 2 Nat.prime_two h
  · exact prime 3 Nat.prime_three h
  · have h4 : Nat.card G = 2 ^ 2 := by rw [h]; norm_num
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h4
    intro a b
    exact this.is_comm.comm a b
  · exact prime 5 Nat.prime_five h

/-- grp.cosets.false-abelian-by-abelian.witness -/
theorem abelianByAbelian :
    let N := alternatingGroup (Fin 3);
    (∀ x : Equiv.Perm (Fin 3), x ∈ N ↔ x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      x = Equiv.swap 0 2 * Equiv.swap 1 2) ∧
    N.Normal ∧ N.index = 2 ∧ Nat.card N = 3 ∧ IsCyclic N ∧
    Nat.card (Equiv.Perm (Fin 3) ⧸ N) = 2 ∧ (∀ a b : N, a * b = b * a) ∧
    (∀ a b : Equiv.Perm (Fin 3) ⧸ N, a * b = b * a) ∧
    (¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G < 6 → ∀ a b : G, a * b = b * a) ∧
    ¬ (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], (∀ a b : N, a * b = b * a) →
      (∀ a b : G ⧸ N, a * b = b * a) → ∀ a b : G, a * b = b * a) := by
  intro N
  have hmem : ∀ x : Equiv.Perm (Fin 3), x ∈ N ↔ x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      x = Equiv.swap 0 2 * Equiv.swap 1 2 := by
    intro x
    rw [Equiv.Perm.mem_alternatingGroup]
    revert x; decide
  have hi : N.index = 2 := alternatingGroup.index_eq_two
  have hn : N.Normal := inferInstance
  have c6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have c3 : Nat.card N = 3 := by
    have := N.card_mul_index
    rw [hi, c6] at this; omega
  have cyc : IsCyclic N := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact isCyclic_of_prime_card c3
  have q2 : Nat.card (Equiv.Perm (Fin 3) ⧸ N) = 2 := hi
  have cN : ∀ a b : N, a * b = b * a := by
    intro a b
    letI := IsCyclic.commGroup (α := N)
    exact mul_comm a b
  have cQ : ∀ a b : Equiv.Perm (Fin 3) ⧸ N, a * b = b * a :=
    comm_of_card_lt_six _ (by omega)
  have nc : ¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by
    intro h
    exact absurd (h (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)
  exact ⟨hmem, hn, hi, c3, cyc, q2, cN, cQ, nc, fun G _ _ h => comm_of_card_lt_six G h,
    fun h => nc (h _ N cN cQ)⟩

/-- A non-abelian finite group whose quotient by the centre is abelian has order at least 8. -/
lemma eight_le (G : Type*) [Group G] [Finite G] (hn : ¬ ∀ a b : G, a * b = b * a)
    (hq : ∀ a b : G ⧸ Subgroup.center G, a * b = b * a) : 8 ≤ Nat.card G := by
  have notcyc : ¬ IsCyclic (G ⧸ Subgroup.center G) := by
    intro h
    apply hn
    exact fun a b => (commGroupOfCyclicCenterQuotient
      (QuotientGroup.mk' (Subgroup.center G)) (by rw [QuotientGroup.ker_mk'])).mul_comm a b
  have c4 : 4 ≤ Nat.card (G ⧸ Subgroup.center G) := by
    by_contra h
    have h0 : 0 < Nat.card (G ⧸ Subgroup.center G) := Nat.card_pos
    have : Nat.card (G ⧸ Subgroup.center G) = 1 ∨ Nat.card (G ⧸ Subgroup.center G) = 2 ∨
        Nat.card (G ⧸ Subgroup.center G) = 3 := by omega
    rcases this with h | h | h
    · have := (Nat.card_eq_one_iff_unique.1 h).1
      exact notcyc inferInstance
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact notcyc (isCyclic_of_prime_card h)
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact notcyc (isCyclic_of_prime_card h)
  have z2 : 2 ≤ Nat.card (Subgroup.center G) := by
    apply (Subgroup.one_lt_card_iff_ne_bot _).2
    intro h
    apply hn
    intro a b
    have h1 : (QuotientGroup.mk (a * b) : G ⧸ Subgroup.center G) = QuotientGroup.mk (b * a) := by
      simpa using hq (a : G ⧸ Subgroup.center G) (b : G ⧸ Subgroup.center G)
    have h2 := QuotientGroup.eq.1 h1
    have h3 := h.le h2
    exact inv_mul_eq_one.1 (Subgroup.mem_bot.1 h3)
  rw [(Subgroup.center G).card_eq_card_quotient_mul_card_subgroup]
  exact Nat.mul_le_mul c4 z2

lemma fourGroup (G : Type*) [Group G] [Finite G] (hn : ¬ ∀ a b : G, a * b = b * a)
    (h8 : Nat.card G = 8) (h2 : Nat.card (Subgroup.center G) = 2)
    (hsq : ∀ g : G, g ^ 2 ∈ Subgroup.center G) :
    Nat.card (G ⧸ Subgroup.center G) = 4 ∧ IsKleinFour (G ⧸ Subgroup.center G) ∧
      ∀ a b : G ⧸ Subgroup.center G, a * b = b * a := by
  have q4 : Nat.card (G ⧸ Subgroup.center G) = 4 := by
    have := (Subgroup.center G).card_eq_card_quotient_mul_card_subgroup
    rw [h8, h2] at this; omega
  have sq : ∀ a : G ⧸ Subgroup.center G, a ^ 2 = 1 := by
    intro a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hsq g
  have nt : ¬ Subsingleton (G ⧸ Subgroup.center G) := by
    intro h
    have := Nat.card_of_subsingleton (1 : G ⧸ Subgroup.center G)
    omega
  have e : Monoid.exponent (G ⧸ Subgroup.center G) = 2 := by
    have h1 : Monoid.exponent (G ⧸ Subgroup.center G) ∣ 2 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one sq
    rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h | h
    · exact absurd (Monoid.exp_eq_one_iff.1 h) nt
    · exact h
  refine ⟨q4, ⟨q4, e⟩, ?_⟩
  have h4 : Nat.card (G ⧸ Subgroup.center G) = 2 ^ 2 := by rw [q4]; norm_num
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h4
  exact fun a b => this.is_comm.comm a b

lemma d4_data :
    (¬ ∀ a b : DihedralGroup 4, a * b = b * a) ∧ Nat.card (DihedralGroup 4) = 8 ∧
    (∀ x : DihedralGroup 4, x ∈ Subgroup.center (DihedralGroup 4) ↔
      x = 1 ∨ x = DihedralGroup.r 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact absurd (h (.r 1) (.sr 0)) (by decide)
  · rw [Nat.card_eq_fintype_card]; rfl
  · intro x
    rw [Subgroup.mem_center_iff]
    revert x; decide

lemma q8_data :
    (¬ ∀ a b : QuaternionGroup 2, a * b = b * a) ∧ Nat.card (QuaternionGroup 2) = 8 ∧
    (∀ x : QuaternionGroup 2, x ∈ Subgroup.center (QuaternionGroup 2) ↔
      x = 1 ∨ x = QuaternionGroup.a 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact absurd (h (.a 1) (.xa 0)) (by decide)
  · rw [Nat.card_eq_fintype_card]; rfl
  · intro x
    rw [Subgroup.mem_center_iff]
    revert x; decide

lemma card_two_of {G : Type*} [Group G] (H : Subgroup G) (z : G) (hz : z ≠ 1)
    (h : ∀ x, x ∈ H ↔ x = 1 ∨ x = z) : Nat.card H = 2 := by
  have : (H : Set G) = {1, z} := by
    ext x; simp [h]
  have e : Nat.card H = (H : Set G).ncard := Nat.card_coe_set_eq _
  rw [e, this, Set.ncard_pair hz.symm]

lemma d4_quot :
    Nat.card (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) = 4 ∧
    IsKleinFour (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) ∧
    ∀ a b : DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4), a * b = b * a := by
  obtain ⟨n, c, z⟩ := d4_data
  refine fourGroup _ n c (card_two_of _ (.r 2) (by decide) z) (fun g => ?_)
  rw [z]; revert g; decide

lemma q8_quot :
    Nat.card (QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) = 4 ∧
    IsKleinFour (QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) ∧
    ∀ a b : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2), a * b = b * a := by
  obtain ⟨n, c, z⟩ := q8_data
  refine fourGroup _ n c (card_two_of _ (.a 2) (by decide) z) (fun g => ?_)
  rw [z]; revert g; decide

/-- grp.cosets.false-abelian-central-quotient.witness -/
theorem abelianCentralQuotient :
    (¬ ∀ a b : DihedralGroup 4, a * b = b * a) ∧
    (¬ ∀ a b : QuaternionGroup 2, a * b = b * a) ∧
    IsKleinFour (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) ∧
    IsKleinFour (QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) ∧
    (∀ a b : DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4), a * b = b * a) ∧
    (∀ a b : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2), a * b = b * a) ∧
    (⁅(DihedralGroup.r 1 : DihedralGroup 4), (DihedralGroup.sr 0 : DihedralGroup 4)⁆ = DihedralGroup.r 2 ∧
      DihedralGroup.r 2 ∈ Subgroup.center (DihedralGroup 4) ∧
      (DihedralGroup.r 2 : DihedralGroup 4) ≠ 1) ∧
    (⁅(QuaternionGroup.a 1 : QuaternionGroup 2), (QuaternionGroup.xa 0 : QuaternionGroup 2)⁆ = QuaternionGroup.a 2 ∧
      QuaternionGroup.a 2 ∈ Subgroup.center (QuaternionGroup 2) ∧
      (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1) ∧
    (∀ (G : Type u) [Group G] [Finite G], (¬ ∀ a b : G, a * b = b * a) →
      (∀ a b : G ⧸ Subgroup.center G, a * b = b * a) → 8 ≤ Nat.card G) ∧
    ¬ (∀ (G : Type) [Group G], (∀ a b : G ⧸ Subgroup.center G, a * b = b * a) →
      ∀ a b : G, a * b = b * a) := by
  refine ⟨d4_data.1, q8_data.1, d4_quot.2.1, q8_quot.2.1, d4_quot.2.2, q8_quot.2.2,
    ⟨by decide, (d4_data.2.2 _).2 (Or.inr rfl), by decide⟩,
    ⟨by decide, (q8_data.2.2 _).2 (Or.inr rfl), by decide⟩,
    fun G _ _ h1 h2 => eight_le G h1 h2, fun h => d4_data.1 (h _ d4_quot.2.2)⟩

lemma normal_all_small (G : Type*) [Group G] [Finite G] (h8 : Nat.card G < 8)
    (hn : ∀ H : Subgroup G, H.Normal) : ∀ a b : G, a * b = b * a := by
  classical
  have h0 : 0 < Nat.card G := Nat.card_pos
  rcases Nat.lt_or_ge (Nat.card G) 6 with h | h
  · exact comm_of_card_lt_six G h
  have : Nat.card G = 6 ∨ Nat.card G = 7 := by omega
  rcases this with h | h
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [h]; norm_num)
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [h]; norm_num)
    have hxy : Commute x y := by
      have nm := (hn (Subgroup.zpowers x)).conj_mem x (Subgroup.mem_zpowers x) y
      have fin : IsOfFinOrder x := isOfFinOrder_of_finite x
      rw [← fin.mem_powers_iff_mem_zpowers, fin.mem_powers_iff_mem_range_orderOf, hx] at nm
      simp [Finset.range_add_one] at nm
      rcases nm with e | e
      swap
      · have x1 : x ≠ 1 := by
          intro h1; rw [h1, orderOf_one] at hx; omega
        exact (x1 e).elim
      · have : y * x = x * y := by
          have := congrArg (· * y) e
          simpa [mul_assoc] using this
        exact this.symm
    have o6 : orderOf (x * y) = 6 := by
      rw [hxy.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; decide), hx, hy]
    have : IsCyclic G := isCyclic_of_orderOf_eq_card (x * y) (by rw [o6, h])
    letI := IsCyclic.commGroup (α := G)
    exact fun a b => mul_comm a b
  · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have : IsCyclic G := isCyclic_of_prime_card h
    letI := IsCyclic.commGroup (α := G)
    exact fun a b => mul_comm a b

/-- grp.cosets.false-all-subgroups-normal-implies-abelian.witness -/
theorem allSubgroupsNormal :
    (∀ H : Subgroup (QuaternionGroup 2), H.Normal) ∧
    Nat.card (Subgroup (QuaternionGroup 2)) = 6 ∧
    (∀ H : Subgroup (QuaternionGroup 2), (H : Set (QuaternionGroup 2)) = {1} ∨
      (H : Set (QuaternionGroup 2)) = {1, .a 2} ∨
      (H : Set (QuaternionGroup 2)) = {1, .a 1, .a 2, .a 3} ∨
      (H : Set (QuaternionGroup 2)) = {1, .a 2, .xa 0, .xa 2} ∨
      (H : Set (QuaternionGroup 2)) = {1, .a 2, .xa 1, .xa 3} ∨
      (H : Set (QuaternionGroup 2)) = Set.univ) ∧
    (∀ x y : QuaternionGroup 2, IsConj x y ↔ y = x ∨
      (x ≠ 1 ∧ x ≠ QuaternionGroup.a 2 ∧ y = x⁻¹)) ∧
    ((QuaternionGroup.a 1 : QuaternionGroup 2) * .xa 0 = .xa 3 ∧
      (QuaternionGroup.xa 0 : QuaternionGroup 2) * .a 1 = .xa 1 ∧
      (QuaternionGroup.xa 1 : QuaternionGroup 2) = .a 2 * .xa 3) ∧
    (QuaternionGroup.xa 0 : QuaternionGroup 2) * .a 1 * (.xa 0)⁻¹ = (.a 1) ^ 3 ∧
    (¬ ∀ a b : QuaternionGroup 2, a * b = b * a) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G < 8 → (∀ H : Subgroup G, H.Normal) →
      ∀ a b : G, a * b = b * a) ∧
    ¬ (Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 4)).Normal ∧
    ¬ (∀ (G : Type) [Group G], (∀ H : Subgroup G, H.Normal) → ∀ a b : G, a * b = b * a) := by
  classical
  have conj : ∀ x y : QuaternionGroup 2, y * x * y⁻¹ = x ∨ y * x * y⁻¹ = x ^ 3 := by
    intro x y; revert x y; decide
  have normal : ∀ H : Subgroup (QuaternionGroup 2), H.Normal := by
    intro H
    refine ⟨fun n hn g => ?_⟩
    rcases conj n g with h | h <;> rw [h]
    exacts [hn, pow_mem hn 3]
  have count : Nat.card (Subgroup (QuaternionGroup 2)) = 6 := by
    let P : Finset (QuaternionGroup 2) → Prop := fun s => 1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s
    have : DecidablePred P := fun s => by unfold P; infer_instance
    have e : Subgroup (QuaternionGroup 2) ≃ {s : Finset (QuaternionGroup 2) // P s} :=
      { toFun := fun H => ⟨Finset.univ.filter (· ∈ H), by simp [P], by
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
          exact mul_mem ha hb⟩
        invFun := fun s =>
          { carrier := (s.1 : Set (QuaternionGroup 2))
            one_mem' := s.2.1
            mul_mem' := fun {a b} ha hb => s.2.2 a ha b hb
            inv_mem' := fun {a} ha => by
              have h3 : a⁻¹ = a * a * a :=
                (by decide : ∀ b : QuaternionGroup 2, b⁻¹ = b * b * b) a
              rw [h3]
              exact s.2.2 _ (s.2.2 a ha a ha) a ha }
        left_inv := fun H => by ext x; simp
        right_inv := fun s => by
          apply Subtype.ext
          ext x
          simp }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    convert q8_sets
  have list : ∀ H : Subgroup (QuaternionGroup 2), (H : Set (QuaternionGroup 2)) = {1} ∨
      (H : Set (QuaternionGroup 2)) = {1, .a 2} ∨
      (H : Set (QuaternionGroup 2)) = {1, .a 1, .a 2, .a 3} ∨
      (H : Set (QuaternionGroup 2)) = {1, .a 2, .xa 0, .xa 2} ∨
      (H : Set (QuaternionGroup 2)) = {1, .a 2, .xa 1, .xa 3} ∨
      (H : Set (QuaternionGroup 2)) = Set.univ := by
    intro H
    have h := q8_list (Finset.univ.filter (· ∈ H)) ⟨by simp, fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
      exact mul_mem ha hb⟩
    have e : (H : Set (QuaternionGroup 2)) = ((Finset.univ.filter (· ∈ H) : Finset _) : Set _) := by
      ext x; simp
    rw [e]
    rcases h with h | h | h | h | h | h <;> rw [h] <;> simp
  refine ⟨normal, count, list, ?_, by decide, by decide, q8_data.1,
    fun G _ _ h hn => normal_all_small G h hn, ?_, fun h => q8_data.1 (h _ normal)⟩
  · intro x y
    rw [isConj_iff]
    revert x y; decide
  · intro h
    have m := h.conj_mem _ (Subgroup.mem_zpowers _) (DihedralGroup.r 1)
    have fin : IsOfFinOrder (DihedralGroup.sr 0 : DihedralGroup 4) := isOfFinOrder_of_finite _
    rw [← fin.mem_powers_iff_mem_zpowers, fin.mem_powers_iff_mem_range_orderOf,
      DihedralGroup.orderOf_sr] at m
    revert m; decide

/-- grp.cosets.false-cancellation-without-containment.witness -/
theorem cancellationWithoutContainment :
    let a : V4 := Multiplicative.ofAdd (1, 0);
    let b : V4 := Multiplicative.ofAdd (0, 1);
    let c : V4 := a * b;
    let H := Subgroup.zpowers a;
    let L := Subgroup.zpowers b;
    let K := Subgroup.zpowers c;
    (orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf c = 2) ∧
    (H ⊓ K = ⊥ ∧ L ⊓ K = ⊥ ∧ (H : Set V4) * (K : Set V4) = Set.univ ∧
      (L : Set V4) * (K : Set V4) = Set.univ ∧ H ≠ L ∧ ¬ H ≤ L) ∧
    ((⊥ : Subgroup V4) ≤ H ∧ ((⊥ : Subgroup V4) : Set V4) * (H : Set V4) = (H : Set V4) * H ∧
      (⊥ : Subgroup V4) ⊓ H ≠ H ⊓ H) ∧
    ((⊥ : Subgroup V4) ⊓ ⊥ = H ⊓ ⊥ ∧
      ((⊥ : Subgroup V4) : Set V4) * ((⊥ : Subgroup V4) : Set V4)
        ≠ (H : Set V4) * ((⊥ : Subgroup V4) : Set V4)) ∧
    ¬ (∀ (G : Type) [Group G] (H K L : Subgroup G), H ⊓ K = L ⊓ K →
      (H : Set G) * (K : Set G) = (L : Set G) * (K : Set G) → H = L) := by
  intro a b c H L K
  have mem : ∀ g : V4, g * g = 1 → ∀ x, x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
    intro g hg x
    constructor
    · rintro ⟨k, rfl⟩
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        show g ^ (m + m) = 1
        rw [← two_mul, zpow_mul, zpow_two, hg, one_zpow]
      · right
        show g ^ (2 * m + 1) = g
        rw [zpow_add_one, zpow_mul, zpow_two, hg, one_zpow, one_mul]
    · rintro (rfl | rfl)
      exacts [one_mem _, Subgroup.mem_zpowers _]
  have ha : ∀ x, x ∈ H ↔ x = 1 ∨ x = a := mem a (by decide)
  have hb : ∀ x, x ∈ L ↔ x = 1 ∨ x = b := mem b (by decide)
  have hc : ∀ x, x ∈ K ↔ x = 1 ∨ x = c := mem c (by decide)
  have ord : ∀ g : V4, g ^ 2 = 1 → g ≠ 1 → orderOf g = 2 := fun g h1 h2 => orderOf_eq_prime h1 h2
  have meet : ∀ X : Subgroup V4, ∀ g : V4, (∀ x, x ∈ X ↔ x = 1 ∨ x = g) → g ≠ c → X ⊓ K = ⊥ := by
    intro X g hX hg
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hx
    rcases (hX x).1 h1 with h | h
    · exact h
    rcases (hc x).1 h2 with h' | h'
    · exact h'
    exact absurd (h.symm.trans h') hg
  have prod : ∀ X : Subgroup V4, ∀ g : V4, (∀ x, x ∈ X ↔ x = 1 ∨ x = g) →
      (∀ y : V4, y = 1 * 1 ∨ y = 1 * c ∨ y = g * 1 ∨ y = g * c) →
      (X : Set V4) * (K : Set V4) = Set.univ := by
    intro X g hX hall
    rw [Set.eq_univ_iff_forall]
    intro y
    have x1 : (1 : V4) ∈ X := one_mem _
    have xg : g ∈ X := (hX g).2 (Or.inr rfl)
    have k1 : (1 : V4) ∈ K := one_mem _
    have kc : c ∈ K := (hc c).2 (Or.inr rfl)
    rcases hall y with h | h | h | h <;> rw [h]
    exacts [Set.mul_mem_mul x1 k1, Set.mul_mem_mul x1 kc, Set.mul_mem_mul xg k1,
      Set.mul_mem_mul xg kc]
  have hHK := meet H a ha (by decide)
  have hLK := meet L b hb (by decide)
  have pHK := prod H a ha (by decide)
  have pLK := prod L b hb (by decide)
  have nle : ¬ H ≤ L := by
    intro h
    rcases (hb a).1 (h (Subgroup.mem_zpowers a)) with h | h
    exacts [(by decide : a ≠ 1) h, (by decide : a ≠ b) h]
  have ne : H ≠ L := fun h => nle h.le
  have Hne : H ≠ ⊥ := by
    intro h
    exact (by decide : a ≠ 1) (Subgroup.zpowers_eq_bot.1 h)
  have botmul : ∀ S : Set V4, ((⊥ : Subgroup V4) : Set V4) * S = S := by
    intro S; simp
  refine ⟨⟨ord a (by decide) (by decide), ord b (by decide) (by decide),
    ord c (by decide) (by decide)⟩, ⟨hHK, hLK, pHK, pLK, ne, nle⟩,
    ⟨bot_le, ?_, ?_⟩, ⟨by simp, ?_⟩, ?_⟩
  · rw [botmul, coe_mul_coe]
  · rw [bot_inf_eq, inf_idem]; exact Hne.symm
  · rw [botmul, Subgroup.coe_bot, Set.singleton_one, mul_one]
    intro h
    apply Hne
    apply SetLike.coe_injective
    rw [Subgroup.coe_bot, Set.singleton_one]; exact h.symm
  · intro h
    exact ne (h V4 H K L (hHK.trans hLK.symm) (pHK.trans pLK.symm))

/-- The unitriangular `3 x 3` matrices over `F_p`, written `(a, b, c)`. -/
@[ext] structure UT (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p

instance (p : ℕ) : Mul (UT p) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b + x.a * y.c, x.c + y.c⟩⟩
instance (p : ℕ) : Inv (UT p) := ⟨fun x => ⟨-x.a, x.a * x.c - x.b, -x.c⟩⟩
instance (p : ℕ) : One (UT p) := ⟨⟨0, 0, 0⟩⟩

instance (p : ℕ) : Group (UT p) :=
  Group.ofLeftAxioms
    (fun x y z => by
      apply UT.ext
      · show x.a + y.a + z.a = x.a + (y.a + z.a); ring
      · show x.b + y.b + x.a * y.c + z.b + (x.a + y.a) * z.c
          = x.b + (y.b + z.b + y.a * z.c) + x.a * (y.c + z.c)
        ring
      · show x.c + y.c + z.c = x.c + (y.c + z.c); ring)
    (fun x => by
      apply UT.ext
      · show 0 + x.a = x.a; ring
      · show 0 + x.b + 0 * x.c = x.b; ring
      · show 0 + x.c = x.c; ring)
    (fun x => by
      apply UT.ext
      · show -x.a + x.a = 0; ring
      · show x.a * x.c - x.b + x.b + -x.a * x.c = 0; ring
      · show -x.c + x.c = 0; ring)

/-- The matrix that `(a, b, c)` stands for; multiplication in `UT p` is matrix multiplication. -/
def UT.toMatrix {p : ℕ} (x : UT p) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  !![1, x.a, x.b; 0, 1, x.c; 0, 0, 1]

lemma UT.toMatrix_mul {p : ℕ} (x y : UT p) :
    (x * y).toMatrix = x.toMatrix * y.toMatrix := by
  have h : x * y = ⟨x.a + y.a, x.b + y.b + x.a * y.c, x.c + y.c⟩ := rfl
  rw [h]
  unfold UT.toMatrix
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma ut_center (p : ℕ) (x : UT p) : x ∈ Subgroup.center (UT p) ↔ x.a = 0 ∧ x.c = 0 := by
  have h : ∀ x y : UT p, x * y = ⟨x.a + y.a, x.b + y.b + x.a * y.c, x.c + y.c⟩ := fun _ _ => rfl
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx
    have h1 := congrArg UT.b (hx ⟨0, 0, 1⟩)
    have h2 := congrArg UT.b (hx ⟨1, 0, 0⟩)
    simp [h] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨ha, hc⟩ g
    rw [h, h]
    apply UT.ext <;> simp [ha, hc, add_comm]

lemma ut_quot (p : ℕ) (hp : p.Prime) :
    Nat.card (Subgroup.center (UT p)) = p ∧
    Nat.card (UT p ⧸ Subgroup.center (UT p)) = p ^ 2 ∧
    ∀ a b : UT p ⧸ Subgroup.center (UT p), a * b = b * a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have zc : Nat.card (Subgroup.center (UT p)) = p := by
    have e : Subgroup.center (UT p) ≃ ZMod p :=
      { toFun := fun x => x.1.b
        invFun := fun b => ⟨⟨0, b, 0⟩, (ut_center p _).2 ⟨rfl, rfl⟩⟩
        left_inv := fun x => by
          obtain ⟨h1, h2⟩ := (ut_center p _).1 x.2
          apply Subtype.ext
          apply UT.ext <;> simp [h1, h2]
        right_inv := fun b => rfl }
    rw [Nat.card_congr e, Nat.card_zmod]
  have total : Nat.card (UT p) = p ^ 3 := by
    have e : UT p ≃ ZMod p × ZMod p × ZMod p :=
      { toFun := fun x => (x.a, x.b, x.c)
        invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring
  refine ⟨zc, ?_, ?_⟩
  · have := (Subgroup.center (UT p)).card_eq_card_quotient_mul_card_subgroup
    rw [total, zc, show p ^ 3 = p ^ 2 * p by ring] at this
    exact (Nat.eq_of_mul_eq_mul_right hp.pos this).symm
  · intro x y
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
    have h : ∀ x y : UT p, x * y = ⟨x.a + y.a, x.b + y.b + x.a * y.c, x.c + y.c⟩ := fun _ _ => rfl
    have key : v * u = (u * v) * ⟨0, v.a * u.c - u.a * v.c, 0⟩ := by
      rw [h v u, h u v, h]
      apply UT.ext
      · show v.a + u.a = u.a + v.a + 0; ring
      · show v.b + u.b + v.a * u.c
          = u.b + v.b + u.a * v.c + (v.a * u.c - u.a * v.c) + (u.a + v.a) * 0
        ring
      · show v.c + u.c = u.c + v.c + 0; ring
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    rw [key, inv_mul_cancel_left]
    exact (ut_center p _).2 ⟨rfl, rfl⟩

lemma center_top_of_comm {Q : Type*} [Group Q] (h : ∀ a b : Q, a * b = b * a) :
    Subgroup.center Q = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  rw [Subgroup.mem_center_iff]
  exact fun g => h g x

lemma small_center (G : Type*) [Group G] [Finite G] (h : Nat.card G < 8) :
    Subgroup.center (G ⧸ Subgroup.center G) = ⊥ := by
  by_cases hc : ∀ a b : G, a * b = b * a
  · have : Subsingleton (G ⧸ Subgroup.center G) := by
      rw [center_top_of_comm hc]
      exact QuotientGroup.subsingleton_quotient_top
    exact Subsingleton.elim _ _
  · have h6 : Nat.card G = 6 := by
      have h0 : 0 < Nat.card G := Nat.card_pos
      rcases Nat.lt_or_ge (Nat.card G) 6 with h' | h'
      · exact absurd (comm_of_card_lt_six G h') hc
      have : Nat.card G = 6 ∨ Nat.card G = 7 := by omega
      rcases this with h' | h'
      · exact h'
      have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      have : IsCyclic G := isCyclic_of_prime_card h'
      letI := IsCyclic.commGroup (α := G)
      exact absurd (fun a b : G => mul_comm a b) hc
    have notcyc : ¬ IsCyclic (G ⧸ Subgroup.center G) := by
      intro h
      apply hc
      exact fun a b => (commGroupOfCyclicCenterQuotient
        (QuotientGroup.mk' (Subgroup.center G)) (by rw [QuotientGroup.ker_mk'])).mul_comm a b
    have zbot : Subgroup.center G = ⊥ := by
      have mul := (Subgroup.center G).card_eq_card_quotient_mul_card_subgroup
      rw [h6] at mul
      have d : Nat.card (Subgroup.center G) ∣ 6 := ⟨_, by rw [mul, mul_comm]⟩
      have le := Nat.le_of_dvd (by norm_num) d
      have : Nat.card (Subgroup.center G) = 1 := by
        have h' : Nat.card (Subgroup.center G) = 1 ∨ Nat.card (Subgroup.center G) = 2 ∨
            Nat.card (Subgroup.center G) = 3 ∨ Nat.card (Subgroup.center G) = 6 := by
          have h0 : 0 < Nat.card (Subgroup.center G) := Nat.card_pos
          have : Nat.card (Subgroup.center G) ≠ 4 := fun e => by rw [e] at d; omega
          have : Nat.card (Subgroup.center G) ≠ 5 := fun e => by rw [e] at d; omega
          omega
        rcases h' with e | e | e | e
        · exact e
        · rw [e] at mul
          have q : Nat.card (G ⧸ Subgroup.center G) = 3 := by omega
          have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
          exact absurd (isCyclic_of_prime_card q) notcyc
        · rw [e] at mul
          have q : Nat.card (G ⧸ Subgroup.center G) = 2 := by omega
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          exact absurd (isCyclic_of_prime_card q) notcyc
        · rw [e] at mul
          have q : Nat.card (G ⧸ Subgroup.center G) = 1 := by omega
          have := (Nat.card_eq_one_iff_unique.1 q).1
          exact absurd (inferInstance : IsCyclic (G ⧸ Subgroup.center G)) notcyc
      exact Subgroup.card_eq_one.1 this
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    intro g
    rw [Subgroup.mem_center_iff] at hx
    have h1 := hx (QuotientGroup.mk g)
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at h1
    have h2 := zbot.le h1
    exact inv_mul_eq_one.1 (Subgroup.mem_bot.1 h2)

/-- grp.cosets.false-central-quotient-has-trivial-centre.witness -/
theorem centralQuotientTrivialCentre :
    (Nat.card (Subgroup.center (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4))) = 4 ∧
      IsKleinFour (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4))) ∧
    (Nat.card (Subgroup.center (QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2))) = 4 ∧
      IsKleinFour (QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2))) ∧
    (∀ p : ℕ, p.Prime →
      (∀ x y : UT p, (x * y).toMatrix = x.toMatrix * y.toMatrix) ∧
      Function.Injective (UT.toMatrix (p := p)) ∧
      Nat.card (UT p ⧸ Subgroup.center (UT p)) = p ^ 2 ∧
      (∀ a b : UT p ⧸ Subgroup.center (UT p), a * b = b * a) ∧
      Subgroup.center (UT p ⧸ Subgroup.center (UT p)) ≠ ⊥) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G < 8 →
      Subgroup.center (G ⧸ Subgroup.center G) = ⊥) ∧
    (Nat.card (Equiv.Perm (Fin 3)) = 6 ∧ Subgroup.center (Equiv.Perm (Fin 3)) = ⊥) ∧
    ((∀ g : DihedralGroup 4, ⁅(DihedralGroup.r 1 : DihedralGroup 4), g⁆ = 1 ∨
        ⁅(DihedralGroup.r 1 : DihedralGroup 4), g⁆ = DihedralGroup.r 2) ∧
      (QuotientGroup.mk (DihedralGroup.r 1) : DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4))
        ∈ Subgroup.center (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) ∧
      (DihedralGroup.r 1 : DihedralGroup 4) ∉ Subgroup.center (DihedralGroup 4)) ∧
    (∀ (G : Type u) [Group G], IsCyclic (G ⧸ Subgroup.center G) →
      Subsingleton (G ⧸ Subgroup.center G)) ∧
    ¬ (∀ (G : Type) [Group G], Subgroup.center (G ⧸ Subgroup.center G) = ⊥) := by
  have four : ∀ (Q : Type) [Group Q] [Finite Q], Nat.card Q = 4 → (∀ a b : Q, a * b = b * a) →
      Nat.card (Subgroup.center Q) = 4 := by
    intro Q _ _ h c
    rw [center_top_of_comm c, Subgroup.card_top, h]
  have d4c := four _ d4_quot.1 d4_quot.2.2
  have q8c := four _ q8_quot.1 q8_quot.2.2
  refine ⟨⟨d4c, d4_quot.2.1⟩, ⟨q8c, q8_quot.2.1⟩, ?_, fun G _ _ h => small_center G h, ?_,
    ⟨by decide, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, q, c⟩ := ut_quot p hp
    refine ⟨UT.toMatrix_mul, ?_, q, c, ?_⟩
    · intro x y h
      apply UT.ext
      · simpa [UT.toMatrix] using congrFun (congrFun h 0) 1
      · simpa [UT.toMatrix] using congrFun (congrFun h 0) 2
      · simpa [UT.toMatrix] using congrFun (congrFun h 1) 2
    · rw [center_top_of_comm c]
      intro h
      have : Subsingleton (UT p ⧸ Subgroup.center (UT p)) := by
        have h1 := congrArg (fun H : Subgroup (UT p ⧸ Subgroup.center (UT p)) => Nat.card H) h
        simp only [Subgroup.card_top, Subgroup.card_bot] at h1
        exact (Nat.card_eq_one_iff_unique.1 h1).1
      have h1 := Nat.card_of_subsingleton (1 : UT p ⧸ Subgroup.center (UT p))
      rw [q] at h1
      have h2 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
      omega
  · refine ⟨by rw [Nat.card_eq_fintype_card]; decide, ?_⟩
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    rw [Subgroup.mem_center_iff] at hx
    revert hx; revert x; decide
  · rw [center_top_of_comm d4_quot.2.2]; trivial
  · rw [d4_data.2.2]; decide
  · intro G _ h
    have c : ∀ a b : G, a * b = b * a := fun a b => (commGroupOfCyclicCenterQuotient
      (QuotientGroup.mk' (Subgroup.center G)) (by rw [QuotientGroup.ker_mk'])).mul_comm a b
    rw [center_top_of_comm c]
    exact QuotientGroup.subsingleton_quotient_top
  · intro h
    rw [h (DihedralGroup 4), Subgroup.card_bot] at d4c
    omega

/-- grp.cosets.false-centraliser-is-abelian.witness. Permutations of `{0, 1, 2, 3}` stand for
those of `{1, 2, 3, 4}`. -/
theorem centraliserIsAbelian :
    let s : Equiv.Perm (Fin 4) := Equiv.swap 0 1;
    let x : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3;
    let y : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3;
    let z : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2;
    let f : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3;
    let C := Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 4)));
    (f 0 = 2 ∧ f 2 = 1 ∧ f 1 = 3 ∧ f 3 = 0) ∧
    (∀ g, IsConj x g ↔ g = x ∨ g = y ∨ g = z) ∧
    Nat.card C = 8 ∧
    (∀ g, g ∈ C ↔ g ∈ ([1, s, Equiv.swap 2 3, x, y, z, f, f⁻¹] :
      List (Equiv.Perm (Fin 4)))) ∧
    ([1, s, Equiv.swap 2 3, x, y, z, f, f⁻¹] : List (Equiv.Perm (Fin 4))).Nodup ∧
    f ^ 2 = x ∧ x ∉ Subgroup.center (Equiv.Perm (Fin 4)) ∧
    (s ∈ C ∧ y ∈ C ∧ s * y = f ∧ y * s = f⁻¹ ∧ s * y ≠ y * s) ∧
    Nonempty (C ≃* DihedralGroup 4) ∧
    (∀ g ∈ C, g * x = x * g) ∧
    (∀ (G : Type u) [Group G] (w : G), ∀ hw : w ∈ Subgroup.centralizer ({w} : Set G),
      Subgroup.zpowers (⟨w, hw⟩ : Subgroup.centralizer ({w} : Set G)) ≤
        Subgroup.center (Subgroup.centralizer ({w} : Set G))) ∧
    ¬ (∀ (G : Type) [Group G] (x : G), x ∉ Subgroup.center G →
      ∀ a ∈ Subgroup.centralizer ({x} : Set G), ∀ b ∈ Subgroup.centralizer ({x} : Set G),
        a * b = b * a) := by
  intro s x y z f C
  have memC : ∀ g, g ∈ C ↔ x * g = g * x := by
    intro g
    simp [C, Subgroup.mem_centralizer_iff]
  have list : ∀ g, g ∈ C ↔ g ∈ ([1, s, Equiv.swap 2 3, x, y, z, f, f⁻¹] :
      List (Equiv.Perm (Fin 4))) := by
    intro g
    rw [memC]
    revert g; decide +kernel
  have nd : ([1, s, Equiv.swap 2 3, x, y, z, f, f⁻¹] : List (Equiv.Perm (Fin 4))).Nodup := by
    decide
  have c8 : Nat.card C = 8 := by
    have e : Nat.card C = Nat.card {g // g ∈ ([1, s, Equiv.swap 2 3, x, y, z, f, f⁻¹] :
        List (Equiv.Perm (Fin 4)))} := Nat.card_congr (Equiv.subtypeEquivRight list)
    rw [e, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype ([1, s, Equiv.swap 2 3, x, y, z, f, f⁻¹] :
        List (Equiv.Perm (Fin 4))).toFinset (fun g => List.mem_toFinset),
      List.toFinset_card_of_nodup nd]
    rfl
  have notc : x ∉ Subgroup.center (Equiv.Perm (Fin 4)) := by
    intro h
    rw [Subgroup.mem_center_iff] at h
    exact absurd (h (Equiv.swap 0 2)) (by decide)
  have sC : s ∈ C := (memC s).2 (by decide)
  have yC : y ∈ C := (memC y).2 (by decide)
  have noncomm : s * y ≠ y * s := by decide
  have iso : Nonempty (C ≃* DihedralGroup 4) := by
    let φ : DihedralGroup 4 → Equiv.Perm (Fin 4) := fun d =>
      match d with
      | .r i => f ^ i.val
      | .sr i => s * f ^ i.val
    have hom : ∀ a b, φ (a * b) = φ a * φ b := by decide +kernel
    have mem : ∀ d, φ d ∈ C := by
      intro d
      rw [memC]
      revert d; decide +kernel
    have inj : Function.Injective φ := by
      intro a b
      revert a b; decide +kernel
    let ψ : DihedralGroup 4 →* C := MonoidHom.mk' (fun d => ⟨φ d, mem d⟩)
      (fun a b => Subtype.ext (hom a b))
    have ψinj : Function.Injective ψ := fun a b h => inj (congrArg Subtype.val h)
    have c : Nat.card (DihedralGroup 4) = Nat.card C := by
      rw [c8]; exact d4_data.2.1
    exact ⟨(MulEquiv.ofBijective ψ (ψinj.bijective_of_nat_card_le c.ge)).symm⟩
  refine ⟨by decide, ?_, c8, list, nd, by decide, notc,
    ⟨sC, yC, by decide, by decide, noncomm⟩, iso, fun g hg => ((memC g).1 hg).symm, ?_, ?_⟩
  · intro g
    rw [isConj_iff]
    revert g; decide +kernel
  · intro G _ w hw
    rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
    intro g
    exact Subtype.ext (Subgroup.mem_centralizer_iff.1 g.2 w (Set.mem_singleton w)).symm
  · intro h
    exact noncomm (h _ x notc s sC y yC)

/-- grp.cosets.false-centraliser-is-normal.witness. Permutations of `{0, 1, 2}` stand for those
of `{1, 2, 3}`. -/
theorem centraliserIsNormal :
    let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
    let g : Equiv.Perm (Fin 3) := Equiv.swap 0 2;
    let y : Equiv.Perm (Fin 3) := Equiv.swap 1 2;
    let C := Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 3)));
    (∀ t, t ∈ C ↔ t = 1 ∨ t = x) ∧ g * x * g⁻¹ = y ∧ y ∉ C ∧ ¬ C.Normal ∧
    (∀ t, t ∈ Subgroup.centralizer ({y} : Set (Equiv.Perm (Fin 3))) ↔ t = 1 ∨ t = y) ∧
    (∀ t, (∃ c ∈ C, g * c * g⁻¹ = t) ↔
      t ∈ Subgroup.centralizer ({y} : Set (Equiv.Perm (Fin 3)))) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G < 6 → (∀ a b : G, a * b = b * a) ∧
      ∀ a : G, Subgroup.centralizer ({a} : Set G) = ⊤) ∧
    ¬ (∀ (G : Type) [Group G] (x : G), (Subgroup.centralizer ({x} : Set G)).Normal) := by
  intro x g y C
  have mem : ∀ a t : Equiv.Perm (Fin 3),
      t ∈ Subgroup.centralizer ({a} : Set (Equiv.Perm (Fin 3))) ↔ a * t = t * a := by
    intro a t
    simp [Subgroup.mem_centralizer_iff]
  have mx : ∀ t, t ∈ C ↔ t = 1 ∨ t = x := by
    intro t
    rw [mem]
    revert t; decide
  have my : ∀ t, t ∈ Subgroup.centralizer ({y} : Set (Equiv.Perm (Fin 3))) ↔ t = 1 ∨ t = y := by
    intro t
    rw [mem]
    revert t; decide
  have conj : g * x * g⁻¹ = y := by decide
  have yC : y ∉ C := by
    rw [mx]; decide
  have nn : ¬ C.Normal := by
    intro h
    exact yC (conj ▸ h.conj_mem x ((mx x).2 (Or.inr rfl)) g)
  refine ⟨mx, conj, yC, nn, my, ?_, ?_, fun h => nn (h _ x)⟩
  · intro t
    rw [my]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rcases (mx c).1 hc with rfl | rfl
      · exact Or.inl (by group)
      · exact Or.inr conj
    · rintro (rfl | rfl)
      · exact ⟨1, one_mem _, by group⟩
      · exact ⟨x, (mx x).2 (Or.inr rfl), conj⟩
  · intro G _ _ h
    have c := comm_of_card_lt_six G h
    refine ⟨c, fun a => ?_⟩
    rw [Subgroup.eq_top_iff']
    intro t
    rw [Subgroup.mem_centralizer_iff]
    intro b _
    exact c b t

end Arche.Lessons.Sol.L1.B29
