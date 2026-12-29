import Mathlib

/-!
Certificates for the solutions of the exercises `x.grp.order.chains-and-antichains.02` to `09`.
-/

namespace Arche.Lessons.Sol.L2.B11

section Posets

variable {P : Type*} [PartialOrder P]

/-- A chain from `a` to `b`. -/
def ChainFrom (a b : P) (C : Set P) : Prop :=
  IsChain (· ≤ ·) C ∧ IsLeast C a ∧ IsGreatest C b

/-- A chain maximal among the chains from `a` to `b`. -/
def MaxChainFrom (a b : P) (C : Set P) : Prop :=
  ChainFrom a b C ∧ ∀ E, ChainFrom a b E → C ⊆ E → E = C

lemma maxChain_iff (C : Set P) :
    IsMaxChain (· ≤ ·) C ↔ IsChain (· ≤ ·) C ∧ ∀ E, IsChain (· ≤ ·) E → C ⊆ E → E = C :=
  ⟨fun h => ⟨h.1, fun _ hE hs => (h.2 hE hs).symm⟩,
    fun h => ⟨h.1, fun _ hE hs => (h.2 _ hE hs).symm⟩⟩

/-- A maximal chain contains every element comparable with all its elements. -/
lemma mem_of_comparable {C : Set P} (h : IsMaxChain (· ≤ ·) C) {x : P}
    (hx : ∀ y ∈ C, x ≤ y ∨ y ≤ x) : x ∈ C := by
  have h1 : IsChain (· ≤ ·) (insert x C) := h.1.insert fun y hy _ => hx y hy
  have := h.2 h1 (Set.subset_insert _ _)
  rw [this]; exact Set.mem_insert _ _

/-- `x.grp.order.chains-and-antichains.03.solution` -/
theorem union_of_chains {a b c : P} {C D : Set P} (hC : ChainFrom a b C) (hD : ChainFrom b c D) :
    ChainFrom a c (C ∪ D) ∧ C ∩ D = {b} := by
  obtain ⟨hC, haC, hbC⟩ := hC
  obtain ⟨hD, hbD, hcD⟩ := hD
  have hab : a ≤ b := haC.2 hbC.1
  have hbc : b ≤ c := hbD.2 hcD.1
  refine ⟨⟨?_, ⟨Or.inl haC.1, ?_⟩, ⟨Or.inr hcD.1, ?_⟩⟩, ?_⟩
  · rintro x (hx | hx) y (hy | hy) hne
    · exact hC hx hy hne
    · exact Or.inl ((hbC.2 hx).trans (hbD.2 hy))
    · exact Or.inr ((hbC.2 hy).trans (hbD.2 hx))
    · exact hD hx hy hne
  · rintro x (hx | hx)
    · exact haC.2 hx
    · exact hab.trans (hbD.2 hx)
  · rintro x (hx | hx)
    · exact (hbC.2 hx).trans hbc
    · exact hcD.2 hx
  · ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact le_antisymm (hbC.2 h1) (hbD.2 h2)
    · rintro rfl
      exact ⟨hbC.1, hbD.1⟩

lemma part_a {a b c : P} {C D : Set P} (hC : MaxChainFrom a b C) (hD : MaxChainFrom b c D) :
    MaxChainFrom a c (C ∪ D) := by
  refine ⟨(union_of_chains hC.1 hD.1).1, fun E hE hsub => ?_⟩
  refine Set.Subset.antisymm (fun x hx => ?_) hsub
  have hbE : b ∈ E := hsub (Or.inl hC.1.2.2.1)
  have hcomp : x ≤ b ∨ b ≤ x := by
    rcases eq_or_ne x b with rfl | hne
    · exact Or.inl le_rfl
    · exact hE.1 hx hbE hne
  rcases hcomp with h | h
  · have hsubE : insert x C ⊆ E :=
      Set.insert_subset hx (Set.subset_union_left.trans hsub)
    have : ChainFrom a b (insert x C) := by
      refine ⟨hE.1.mono hsubE, ⟨Or.inr hC.1.2.1.1, ?_⟩, ⟨Or.inr hC.1.2.2.1, ?_⟩⟩
      · rintro y (rfl | hy)
        · exact hE.2.1.2 hx
        · exact hC.1.2.1.2 hy
      · rintro y (rfl | hy)
        · exact h
        · exact hC.1.2.2.2 hy
    have := hC.2 _ this (Set.subset_insert _ _)
    exact Or.inl (this ▸ Set.mem_insert _ _)
  · have hsubE : insert x D ⊆ E :=
      Set.insert_subset hx (Set.subset_union_right.trans hsub)
    have : ChainFrom b c (insert x D) := by
      refine ⟨hE.1.mono hsubE, ⟨Or.inr hD.1.2.1.1, ?_⟩, ⟨Or.inr hD.1.2.2.1, ?_⟩⟩
      · rintro y (rfl | hy)
        · exact h
        · exact hD.1.2.1.2 hy
      · rintro y (rfl | hy)
        · exact hE.2.2.2 hx
        · exact hD.1.2.2.2 hy
    have := hD.2 _ this (Set.subset_insert _ _)
    exact Or.inr (this ▸ Set.mem_insert _ _)

lemma chainFrom_iff_interval {a b : P} (hab : a ≤ b) (E : Set P) :
    MaxChainFrom a b E ↔ E ⊆ Set.Icc a b ∧ IsChain (· ≤ ·) E ∧
      ∀ F, F ⊆ Set.Icc a b → IsChain (· ≤ ·) F → E ⊆ F → F = E := by
  have key : ∀ F : Set P, F ⊆ Set.Icc a b → IsChain (· ≤ ·) F → a ∈ F → b ∈ F →
      ChainFrom a b F := fun F hF hc ha hb =>
    ⟨hc, ⟨ha, fun y hy => (hF hy).1⟩, ⟨hb, fun y hy => (hF hy).2⟩⟩
  have sub : ∀ F : Set P, ChainFrom a b F → F ⊆ Set.Icc a b :=
    fun F hF x hx => ⟨hF.2.1.2 hx, hF.2.2.2 hx⟩
  constructor
  · intro h
    refine ⟨sub _ h.1, h.1.1, fun F hF hc hs => ?_⟩
    exact h.2 F (key F hF hc (hs h.1.2.1.1) (hs h.1.2.2.1)) hs
  · rintro ⟨hsub, hc, hmax⟩
    have h2 : IsChain (· ≤ ·) (insert a (insert b E)) := by
      refine (hc.insert fun y hy _ => Or.inr (hsub hy).2).insert fun y hy _ => Or.inl ?_
      rcases hy with rfl | hy
      · exact hab
      · exact (hsub hy).1
    have h3 : insert a (insert b E) ⊆ Set.Icc a b :=
      Set.insert_subset ⟨le_rfl, hab⟩ (Set.insert_subset ⟨hab, le_rfl⟩ hsub)
    have h4 := hmax _ h3 h2 ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
    have ha : a ∈ E := h4 ▸ Set.mem_insert _ _
    have hb : b ∈ E := h4 ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    exact ⟨key E hsub hc ha hb, fun F hF hs => hmax F (sub F hF) hF.1 hs⟩

lemma part_b {a b c : P} {C D : Set P} (hC : ChainFrom a b C) (hD : ChainFrom b c D)
    (mC : IsMaxChain (· ≤ ·) C) (mD : IsMaxChain (· ≤ ·) D) :
    a = b ∧ b = c ∧ C = {b} ∧ D = {b} ∧ IsMaxChain (· ≤ ·) (C ∪ D) := by
  have hbc : b ≤ c := hD.2.1.2 hD.2.2.1
  have hab : a ≤ b := hC.2.1.2 hC.2.2.1
  have hD' : ∀ d ∈ D, d = b := by
    intro d hd
    have hdC : d ∈ C := mem_of_comparable mC fun y hy =>
      Or.inr ((hC.2.2.2 hy).trans (hD.2.1.2 hd))
    exact le_antisymm (hC.2.2.2 hdC) (hD.2.1.2 hd)
  have hC' : ∀ x ∈ C, x = b := by
    intro x hx
    have hxD : x ∈ D := mem_of_comparable mD fun y hy =>
      Or.inl ((hC.2.2.2 hx).trans (hD.2.1.2 hy))
    exact hD' x hxD
  have eC : C = {b} := Set.Subset.antisymm (fun x hx => hC' x hx) (by simpa using hC.2.2.1)
  have eD : D = {b} := Set.Subset.antisymm (fun x hx => hD' x hx) (by simpa using hD.2.1.1)
  refine ⟨hC' a hC.2.1.1, (hD' c hD.2.2.1).symm, eC, eD, ?_⟩
  rw [eD, ← eC, Set.union_self]; exact mC

lemma singleton_maxChain (b : P) :
    IsMaxChain (· ≤ ·) ({b} : Set P) ↔ ∀ x, x ≤ b ∨ b ≤ x → x = b := by
  constructor
  · intro h x hx
    have : x ∈ ({b} : Set P) := mem_of_comparable h fun y hy => by
      rw [Set.mem_singleton_iff] at hy; subst hy; exact hx
    simpa using this
  · intro h
    refine ⟨IsChain.singleton, fun E hE hs => Set.Subset.antisymm hs fun x hx => ?_⟩
    have hb : b ∈ E := hs rfl
    rcases eq_or_ne x b with rfl | hne
    · rfl
    · exact h x (hE hx hb hne)

lemma extremal_ends {a b c : P} {C D : Set P} (hC : MaxChainFrom a b C) (hD : MaxChainFrom b c D)
    (ha : IsMin a) (hc : IsMax c) : IsMaxChain (· ≤ ·) (C ∪ D) := by
  have h := part_a hC hD
  rw [maxChain_iff]
  refine ⟨h.1.1, fun E hE hs => h.2 E ⟨hE, ⟨hs h.1.2.1.1, fun x hx => ?_⟩,
    ⟨hs h.1.2.2.1, fun x hx => ?_⟩⟩ hs⟩
  · rcases eq_or_ne x a with rfl | hne
    · exact le_rfl
    · rcases hE hx (hs h.1.2.1.1) hne with h' | h'
      · exact ha h'
      · exact h'
  · rcases eq_or_ne x c with rfl | hne
    · exact le_rfl
    · rcases hE hx (hs h.1.2.2.1) hne with h' | h'
      · exact h'
      · exact hc h'

lemma literal_ends {a b : P} {E : Set P} (h : IsMaxChain (· ≤ ·) E) (ha : IsLeast E a)
    (hb : IsGreatest E b) : IsMin a ∧ IsMax b := by
  constructor
  · intro x hx
    have : x ∈ E := mem_of_comparable h fun y hy => Or.inl (hx.trans (ha.2 hy))
    exact ha.2 this
  · intro x hx
    have : x ∈ E := mem_of_comparable h fun y hy => Or.inr ((hb.2 hy).trans hx)
    exact hb.2 this

end Posets

lemma witness_c :
    MaxChainFrom (1 : Fin 4) 2 {1, 2} ∧ MaxChainFrom (2 : Fin 4) 3 {2, 3} ∧
      ¬ IsMaxChain (· ≤ ·) (({1, 2} : Set (Fin 4)) ∪ {2, 3}) := by
  have step : ∀ u v : Fin 4, u ≤ v → (∀ x : Fin 4, u ≤ x → x ≤ v → x = u ∨ x = v) →
      MaxChainFrom u v {u, v} := by
    intro u v huv h
    refine ⟨⟨fun x _ y _ _ => le_total x y, ⟨Or.inl rfl, ?_⟩, ⟨Or.inr rfl, ?_⟩⟩,
      fun E hE hs => Set.Subset.antisymm (fun x hx => ?_) hs⟩
    · rintro y (rfl | rfl)
      exacts [le_rfl, huv]
    · rintro y (rfl | rfl)
      exacts [huv, le_rfl]
    · exact h x (hE.2.1.2 hx) (hE.2.2.2 hx)
  refine ⟨step 1 2 (by decide) (by decide), step 2 3 (by decide) (by decide), fun h => ?_⟩
  have h0 : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) ∪ {2, 3} :=
    mem_of_comparable h fun y _ => Or.inl (Fin.zero_le _)
  revert h0
  simp [Fin.ext_iff]

/-- `x.grp.order.chains-and-antichains.04.solution` -/
theorem maximal_chains_between :
    (∀ (P : Type*) [PartialOrder P] (a b : P), a ≤ b → ∀ E : Set P,
      (MaxChainFrom a b E ↔ E ⊆ Set.Icc a b ∧ IsChain (· ≤ ·) E ∧
        ∀ F, F ⊆ Set.Icc a b → IsChain (· ≤ ·) F → E ⊆ F → F = E)) ∧
    (∀ (P : Type*) [PartialOrder P] (a b c : P) (C D : Set P),
      MaxChainFrom a b C → MaxChainFrom b c D → MaxChainFrom a c (C ∪ D)) ∧
    (∀ (P : Type*) [PartialOrder P] (a b c : P) (C D : Set P),
      ChainFrom a b C → ChainFrom b c D → IsMaxChain (· ≤ ·) C → IsMaxChain (· ≤ ·) D →
        a = b ∧ b = c ∧ C = {b} ∧ D = {b} ∧ IsMaxChain (· ≤ ·) (C ∪ D)) ∧
    (∀ (P : Type*) [PartialOrder P] (b : P),
      IsMaxChain (· ≤ ·) ({b} : Set P) ↔ ∀ x, x ≤ b ∨ b ≤ x → x = b) ∧
    (MaxChainFrom (1 : Fin 4) 2 {1, 2} ∧ MaxChainFrom (2 : Fin 4) 3 {2, 3} ∧
      ¬ IsMaxChain (· ≤ ·) (({1, 2} : Set (Fin 4)) ∪ {2, 3})) ∧
    (∀ (P : Type*) [PartialOrder P] (a b c : P) (C D : Set P),
      MaxChainFrom a b C → MaxChainFrom b c D → IsMin a → IsMax c →
        IsMaxChain (· ≤ ·) (C ∪ D)) ∧
    (∀ (P : Type*) [PartialOrder P] (a b : P) (E : Set P),
      IsMaxChain (· ≤ ·) E → IsLeast E a → IsGreatest E b → IsMin a ∧ IsMax b) :=
  ⟨fun _ _ _ _ h E => chainFrom_iff_interval h E,
    fun _ _ _ _ _ _ _ h1 h2 => part_a h1 h2,
    fun _ _ _ _ _ _ _ h1 h2 h3 h4 => part_b h1 h2 h3 h4,
    fun _ _ b => singleton_maxChain b,
    witness_c,
    fun _ _ _ _ _ _ _ h1 h2 h3 h4 => extremal_ends h1 h2 h3 h4,
    fun _ _ _ _ _ h1 h2 h3 => literal_ends h1 h2 h3⟩

/-! ### Exercise 2 -/

lemma maximal_antichain_part {P : Type*} [PartialOrder P] :
    IsAntichain (· ≤ ·) {m : P | IsMax m} ∧ IsAntichain (· ≤ ·) {m : P | IsMin m} ∧
    (Finite P → (∃ m : P, IsMax m) →
      (∀ C : Set P, IsMaxChain (· ≤ ·) C → ∃ c ∈ C, IsMax c) ∧
      (∀ t : Set P, IsAntichain (· ≤ ·) t → {m : P | IsMax m} ⊆ t → t = {m : P | IsMax m})) := by
  refine ⟨?_, ?_, fun _ ⟨m0, _⟩ => ⟨fun C hC => ?_, fun t ht hsub => ?_⟩⟩
  · intro m hm m' _ hne hle
    exact hne (le_antisymm hle (hm hle))
  · intro m _ m' hm' hne hle
    exact hne (le_antisymm hle (hm' hle))
  · have hne : C.Nonempty := by
      rcases C.eq_empty_or_nonempty with h | h
      · have : m0 ∈ C := mem_of_comparable hC fun y hy => by simp [h] at hy
        exact ⟨m0, this⟩
      · exact h
    obtain ⟨c, hc⟩ := (Set.toFinite C).exists_maximal hne
    have htop : ∀ z ∈ C, z ≤ c := by
      intro z hz
      rcases eq_or_ne z c with rfl | hzc
      · exact le_rfl
      · rcases hC.1 hz hc.1 hzc with h | h
        · exact h
        · exact hc.2 hz h
    refine ⟨c, hc.1, fun y hy => ?_⟩
    have : y ∈ C := mem_of_comparable hC fun z hz => Or.inr ((htop z hz).trans hy)
    exact htop y this
  · refine Set.Subset.antisymm (fun x hx => ?_) hsub
    obtain ⟨m, hxm, hm⟩ := (Set.toFinite (Set.univ : Set P)).exists_le_maximal (Set.mem_univ x)
    have hm' : IsMax m := fun y hy => hm.2 (Set.mem_univ y) hy
    have : x = m := by
      by_contra hne
      exact ht hx (hsub hm') hne hxm
    exact this ▸ hm'

lemma divisors_twelve :
    let r : {d : ℕ // d ∣ 12} → {d : ℕ // d ∣ 12} → Prop := fun x y => x.1 ∣ y.1
    let two : {d : ℕ // d ∣ 12} := ⟨2, by norm_num⟩
    let three : {d : ℕ // d ∣ 12} := ⟨3, by norm_num⟩
    let six : {d : ℕ // d ∣ 12} := ⟨6, by norm_num⟩
    IsAntichain r {two, three} ∧ (r two six ∧ two ≠ six) ∧ (r three six ∧ three ≠ six) := by
  intro r two three six
  refine ⟨?_, ⟨by show (2:ℕ) ∣ 6; norm_num, by simp [two, six]⟩,
    ⟨by show (3:ℕ) ∣ 6; norm_num, by simp [three, six]⟩⟩
  rintro x (rfl | rfl) y (rfl | rfl) hne h
  · exact hne rfl
  · have : (2:ℕ) ∣ 3 := h
    norm_num at this
  · have : (3:ℕ) ∣ 2 := h
    norm_num at this
  · exact hne rfl

lemma infinite_example :
    let s : ℤ ⊕ Unit := Sum.inr ()
    (∀ x : ℤ ⊕ Unit, IsMax x ↔ x = s) ∧
    IsMaxChain (· ≤ ·) (Set.range (Sum.inl : ℤ → ℤ ⊕ Unit)) ∧
    s ∉ Set.range (Sum.inl : ℤ → ℤ ⊕ Unit) ∧
    IsAntichain (· ≤ ·) ({s, Sum.inl 0} : Set (ℤ ⊕ Unit)) ∧
    ({s} : Set (ℤ ⊕ Unit)) ⊂ {s, Sum.inl 0} := by
  intro s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (n | u)
    · constructor
      · intro h
        have h2 : (Sum.inl (n+1) : ℤ ⊕ Unit) ≤ Sum.inl n :=
          h (Sum.inl_le_inl_iff.2 (by omega))
        rw [Sum.inl_le_inl_iff] at h2
        omega
      · intro h; simp [s] at h
    · refine ⟨fun _ => rfl, fun _ y hy => ?_⟩
      rcases y with m | v
      · exact absurd hy Sum.not_inr_le_inl
      · exact le_rfl
  · refine ⟨?_, fun E hE hs => Set.Subset.antisymm hs fun x hx => ?_⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
      rcases le_total m n with h | h
      · exact Or.inl (Sum.inl_le_inl_iff.2 h)
      · exact Or.inr (Sum.inl_le_inl_iff.2 h)
    · rcases x with n | u
      · exact ⟨n, rfl⟩
      · have h0 : (Sum.inl 0 : ℤ ⊕ Unit) ∈ E := hs ⟨0, rfl⟩
        rcases hE hx h0 (by simp) with h | h
        · exact absurd h Sum.not_inr_le_inl
        · exact absurd h Sum.not_inl_le_inr
  · rintro ⟨n, h⟩; simp [s] at h
  · rintro x (rfl | rfl) y (rfl | rfl) hne h
    · exact hne rfl
    · exact Sum.not_inr_le_inl h
    · exact Sum.not_inl_le_inr h
    · exact hne rfl
  · refine ⟨by intro x hx; exact Or.inl hx, fun h => ?_⟩
    have := h (Or.inr rfl : (Sum.inl 0 : ℤ ⊕ Unit) ∈ ({s, Sum.inl 0} : Set (ℤ ⊕ Unit)))
    simp [s] at this

/-- `x.grp.order.chains-and-antichains.02.solution` -/
theorem maximal_elements :
    (∀ (P : Type*) [PartialOrder P],
      IsAntichain (· ≤ ·) {m : P | IsMax m} ∧ IsAntichain (· ≤ ·) {m : P | IsMin m} ∧
      (Finite P → (∃ m : P, IsMax m) →
        (∀ C : Set P, IsMaxChain (· ≤ ·) C → ∃ c ∈ C, IsMax c) ∧
        (∀ t : Set P, IsAntichain (· ≤ ·) t → {m : P | IsMax m} ⊆ t → t = {m : P | IsMax m}))) ∧
    (let r : {d : ℕ // d ∣ 12} → {d : ℕ // d ∣ 12} → Prop := fun x y => x.1 ∣ y.1
     let two : {d : ℕ // d ∣ 12} := ⟨2, by norm_num⟩
     let three : {d : ℕ // d ∣ 12} := ⟨3, by norm_num⟩
     let six : {d : ℕ // d ∣ 12} := ⟨6, by norm_num⟩
     IsAntichain r {two, three} ∧ (r two six ∧ two ≠ six) ∧ (r three six ∧ three ≠ six)) ∧
    (let s : ℤ ⊕ Unit := Sum.inr ()
     (∀ x : ℤ ⊕ Unit, IsMax x ↔ x = s) ∧
     IsMaxChain (· ≤ ·) (Set.range (Sum.inl : ℤ → ℤ ⊕ Unit)) ∧
     s ∉ Set.range (Sum.inl : ℤ → ℤ ⊕ Unit) ∧
     IsAntichain (· ≤ ·) ({s, Sum.inl 0} : Set (ℤ ⊕ Unit)) ∧
     ({s} : Set (ℤ ⊕ Unit)) ⊂ {s, Sum.inl 0}) :=
  ⟨fun _ _ => maximal_antichain_part, divisors_twelve, infinite_example⟩

/-! ### Exercise 5 -/

lemma five {P : Type*} [PartialOrder P] [Fintype P] (h5 : Fintype.card P = 5) :
    (∃ s : Finset P, s.card = 3 ∧ IsChain (· ≤ ·) (s : Set P)) ∨
    (∃ s : Finset P, s.card = 3 ∧ IsAntichain (· ≤ ·) (s : Set P)) := by
  classical
  by_cases h : ∃ x y z : P, x < y ∧ y < z
  · obtain ⟨x, y, z, hxy, hyz⟩ := h
    left
    refine ⟨{x, y, z}, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hyz.ne]
      simp [hxy.ne, (hxy.trans hyz).ne]
    · intro u hu v hv _
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      have h1 := hxy.le
      have h2 := hyz.le
      have h3 := h1.trans h2
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first
        | exact Or.inl le_rfl
        | exact Or.inl (by assumption)
        | exact Or.inr (by assumption)
  · right
    have split := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset P)) (fun x => ∀ y, ¬ y < x)
    rw [Finset.card_univ, h5] at split
    have big : ∀ A : Finset P, 3 ≤ A.card → IsAntichain (· ≤ ·) (A : Set P) →
        ∃ s : Finset P, s.card = 3 ∧ IsAntichain (· ≤ ·) (s : Set P) := by
      intro A hA ha
      obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq hA
      exact ⟨s, hc, ha.subset (Finset.coe_subset.2 hs)⟩
    rcases (show 3 ≤ (Finset.univ.filter (fun x : P => ∀ y, ¬ y < x)).card ∨
        3 ≤ (Finset.univ.filter (fun x : P => ¬ ∀ y, ¬ y < x)).card by omega) with h3 | h3
    · refine big _ h3 fun u _ v hv hne hle => ?_
      rw [Finset.coe_filter] at hv
      exact hv.2 u (lt_of_le_of_ne hle hne)
    · refine big _ h3 fun u hu v _ hne hle => ?_
      rw [Finset.coe_filter] at hu
      obtain ⟨w, hw⟩ := not_forall.1 hu.2
      exact h ⟨w, u, v, not_not.1 hw, lt_of_le_of_ne hle hne⟩

lemma four :
    (∀ s : Finset (Fin 2 ⊕ Fin 2), IsChain (· ≤ ·) (s : Set (Fin 2 ⊕ Fin 2)) → s.card ≤ 2) ∧
    (∀ s : Finset (Fin 2 ⊕ Fin 2), IsAntichain (· ≤ ·) (s : Set (Fin 2 ⊕ Fin 2)) → s.card ≤ 2) := by
  have side : ∀ x y : Fin 2 ⊕ Fin 2, x.isLeft = y.isLeft → x ≤ y ∨ y ≤ x := by
    rintro (i | i) (j | j) h <;> simp at h ⊢ <;> omega
  have index : ∀ x y : Fin 2 ⊕ Fin 2, x ≤ y ∨ y ≤ x → Sum.elim id id x = Sum.elim id id y →
      x = y := by
    rintro (i | i) (j | j) h e <;> simp_all
  constructor
  · intro s hs
    have := Finset.card_le_card_of_injOn (Sum.elim id id : Fin 2 ⊕ Fin 2 → Fin 2)
      (s := s) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) fun x hx y hy e => by
        by_contra hne
        exact hne (index x y (hs hx hy hne) e)
    simpa using this
  · intro s hs
    have := Finset.card_le_card_of_injOn (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool)
      (s := s) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) fun x hx y hy e => by
        by_contra hne
        rcases side x y e with h | h
        · exact hs hx hy hne h
        · exact hs hy hx (Ne.symm hne) h
    simpa using this

/-- `x.grp.order.chains-and-antichains.05.solution` -/
theorem five_and_four :
    (∀ (P : Type*) [PartialOrder P] [Fintype P], Fintype.card P = 5 →
      (∃ s : Finset P, s.card = 3 ∧ IsChain (· ≤ ·) (s : Set P)) ∨
      (∃ s : Finset P, s.card = 3 ∧ IsAntichain (· ≤ ·) (s : Set P))) ∧
    (Fintype.card (Fin 2 ⊕ Fin 2) = 4 ∧
     (∀ s : Finset (Fin 2 ⊕ Fin 2), IsChain (· ≤ ·) (s : Set (Fin 2 ⊕ Fin 2)) → s.card ≤ 2) ∧
     (∀ s : Finset (Fin 2 ⊕ Fin 2), IsAntichain (· ≤ ·) (s : Set (Fin 2 ⊕ Fin 2)) → s.card ≤ 2)) :=
  ⟨fun _ _ _ h => five h, rfl, four⟩

/-! ### Exercise 6 -/

section Ranked

variable {P : Type*} [PartialOrder P] [Finite P] [BoundedOrder P]

omit [Finite P] in
lemma bot_top_mem {C : Set P} (h : IsMaxChain (· ≤ ·) C) : ⊥ ∈ C ∧ ⊤ ∈ C :=
  ⟨mem_of_comparable h fun _ _ => Or.inl bot_le, mem_of_comparable h fun _ _ => Or.inr le_top⟩

omit [Finite P] [BoundedOrder P] in
/-- Consecutive elements of a maximal chain cover one another. -/
lemma covers_of_consecutive {C : Set P} (h : IsMaxChain (· ≤ ·) C) {x y : P} (hx : x ∈ C)
    (hy : y ∈ C) (hxy : x < y) (hno : ∀ z ∈ C, ¬ (x < z ∧ z < y)) : x ⋖ y := by
  refine ⟨hxy, fun z hxz hzy => ?_⟩
  have : z ∈ C := by
    refine mem_of_comparable h fun w hw => ?_
    have hx' : w ≤ x ∨ x < w := by
      rcases eq_or_ne w x with rfl | hne
      · exact Or.inl le_rfl
      · rcases h.1 hw hx hne with h' | h'
        · exact Or.inl h'
        · exact Or.inr (lt_of_le_of_ne h' hne.symm)
    rcases hx' with h' | h'
    · exact Or.inr (h'.trans hxz.le)
    · have hy' : y ≤ w := by
        rcases eq_or_ne w y with rfl | hne
        · exact le_rfl
        · rcases h.1 hw hy hne with h'' | h''
          · exact absurd ⟨h', lt_of_le_of_ne h'' hne⟩ (hno w hw)
          · exact h''
      exact Or.inl (hzy.le.trans hy')
  exact hno z this ⟨hxz, hzy⟩

variable (r : P → ℕ) (hr : StrictMono r)
include hr

omit [Finite P] [BoundedOrder P] in
lemma eq_of_rank {C : Set P} (hC : IsChain (· ≤ ·) C) {x y : P} (hx : x ∈ C) (hy : y ∈ C)
    (h : r x = r y) : x = y := by
  by_contra hne
  rcases hC hx hy hne with h' | h'
  · exact (hr (lt_of_le_of_ne h' hne)).ne h
  · exact (hr (lt_of_le_of_ne h' (Ne.symm hne))).ne' h

omit [Finite P] [BoundedOrder P] in
lemma le_of_rank {C : Set P} (hC : IsChain (· ≤ ·) C) {x y : P} (hx : x ∈ C) (hy : y ∈ C)
    (h : r x ≤ r y) : x ≤ y := by
  rcases eq_or_ne x y with rfl | hne
  · exact le_rfl
  rcases hC hx hy hne with h' | h'
  · exact h'
  · exact absurd (hr (lt_of_le_of_ne h' hne.symm)) (not_lt.2 h)

lemma all_ranks (h0 : r ⊥ = 0)
    (interp : ∀ x y : P, x < y → r x + 1 < r y → ∃ z, x < z ∧ z < y)
    {C : Set P} (hC : IsMaxChain (· ≤ ·) C) :
    ∀ k ≤ r ⊤, ∃ x ∈ C, r x = k := by
  intro k hk
  have hbt := bot_top_mem hC
  obtain ⟨A, ⟨hA, hAk⟩, hAmax⟩ := Set.exists_max_image {x | x ∈ C ∧ r x ≤ k} r
    (Set.toFinite _) ⟨⊥, hbt.1, by omega⟩
  obtain ⟨B, ⟨hB, hBk⟩, hBmin⟩ := Set.exists_min_image {x | x ∈ C ∧ k ≤ r x} r
    (Set.toFinite _) ⟨⊤, hbt.2, hk⟩
  by_contra hcon
  have h1 : r A < k := lt_of_le_of_ne hAk fun h => hcon ⟨A, hA, h⟩
  have h2 : k < r B := lt_of_le_of_ne hBk fun h => hcon ⟨B, hB, h.symm⟩
  have hAB : A < B := by
    refine lt_of_le_of_ne (le_of_rank r hr hC.1 hA hB (by omega)) fun h => ?_
    rw [h] at h1; omega
  obtain ⟨z, hAz, hzB⟩ := interp A B hAB (by omega)
  have hz : z ∈ C := by
    refine mem_of_comparable hC fun w hw => ?_
    rcases le_or_gt (r w) k with h | h
    · exact Or.inr ((le_of_rank r hr hC.1 hw hA (hAmax w ⟨hw, h⟩)).trans hAz.le)
    · exact Or.inl (hzB.le.trans (le_of_rank r hr hC.1 hB hw (hBmin w ⟨hw, h.le⟩)))
  rcases le_or_gt (r z) k with h | h
  · exact absurd (hAmax z ⟨hz, h⟩) (not_le.2 (hr hAz))
  · exact absurd (hBmin z ⟨hz, h.le⟩) (not_le.2 (hr hzB))

omit [Finite P] in
lemma max_of_all_ranks {C : Set P} (hC : IsChain (· ≤ ·) C)
    (h : ∀ k ≤ r ⊤, ∃ x ∈ C, r x = k) : IsMaxChain (· ≤ ·) C := by
  rw [maxChain_iff]
  refine ⟨hC, fun E hE hs => Set.Subset.antisymm (fun x hx => ?_) hs⟩
  obtain ⟨y, hy, hxy⟩ := h (r x) (hr.monotone le_top)
  rwa [← eq_of_rank r hr hE (hs hy) hx hxy]

end Ranked

section Subsets

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

def pre (e : Fin n → α) (k : ℕ) : Finset α :=
  (Finset.univ.filter fun i : Fin n => (i : ℕ) < k).image e

omit [Fintype α] in
lemma card_pre {e : Fin n → α} (he : Function.Injective e) {k : ℕ} (hk : k ≤ n) :
    (pre e k).card = k := by
  rw [pre, Finset.card_image_of_injective _ he]
  have : (Finset.univ.filter fun i : Fin n => (i : ℕ) < k).image Fin.val = Finset.range k := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
  have h2 := congrArg Finset.card this
  rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h2

omit [Fintype α] in
lemma pre_succ (e : Fin n → α) (i : Fin n) : pre e (i + 1) = insert (e i) (pre e i) := by
  unfold pre
  rw [← Finset.image_insert]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

lemma count_subsets (hn : Fintype.card α = n) :
    Nat.card {C : Set (Finset α) // IsMaxChain (· ≤ ·) C} = n.factorial := by
  have hr : StrictMono (Finset.card : Finset α → ℕ) := Finset.card_strictMono
  have htop : (⊤ : Finset α).card = n := by rw [Finset.top_eq_univ, Finset.card_univ, hn]
  have interp : ∀ x y : Finset α, x < y → x.card + 1 < y.card → ∃ z, x < z ∧ z < y := by
    intro x y hxy h
    obtain ⟨z, hxz, hzy, hz⟩ := Finset.exists_subsuperset_card_eq (n := x.card + 1) hxy.le
      (by omega) h.le
    refine ⟨z, lt_of_le_of_ne hxz fun e => ?_, lt_of_le_of_ne hzy fun e => ?_⟩
    · rw [← e] at hz; omega
    · rw [e] at hz; omega
  let f : (Fin n ≃ α) → {C : Set (Finset α) // IsMaxChain (· ≤ ·) C} := fun e =>
    ⟨Set.range fun k : Fin (n+1) => pre e k, by
      refine max_of_all_ranks Finset.card hr ?_ ?_
      · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ _
        have mono : ∀ a b : ℕ, a ≤ b → pre e a ⊆ pre e b := by
          intro a b hab
          refine Finset.image_subset_image fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          omega
        rcases le_total (k : ℕ) l with h | h
        · exact Or.inl (mono _ _ h)
        · exact Or.inr (mono _ _ h)
      · intro k hk
        rw [htop] at hk
        exact ⟨pre e k, ⟨⟨k, by omega⟩, rfl⟩, card_pre e.injective hk⟩⟩
  have inj : Function.Injective f := by
    intro e e' h
    have hs : (Set.range fun k : Fin (n+1) => pre e k) =
        Set.range fun k : Fin (n+1) => pre e' k := congrArg Subtype.val h
    have hp : ∀ k ≤ n, pre e k = pre e' k := by
      intro k hk
      have : pre e k ∈ Set.range fun k : Fin (n+1) => pre e' k :=
        hs ▸ ⟨⟨k, by omega⟩, rfl⟩
      obtain ⟨l, hl⟩ := this
      have h2 := congrArg Finset.card hl
      rw [card_pre e'.injective (by omega), card_pre e.injective hk] at h2
      change pre e' l = pre e k at hl
      rw [← hl, h2]
    ext i
    have h1 : e i ∈ pre e' (i+1) := by
      rw [← hp _ (by omega), pre_succ]; exact Finset.mem_insert_self _ _
    rw [pre_succ, Finset.mem_insert] at h1
    rcases h1 with h1 | h1
    · exact h1
    · rw [← hp _ (by omega), pre, Finset.mem_image] at h1
      obtain ⟨j, hj, hji⟩ := h1
      rw [e.injective hji] at hj
      simp at hj
  have surj : Function.Surjective f := by
    rintro ⟨C, hC⟩
    have ex := all_ranks Finset.card hr rfl interp hC
    rw [htop] at ex
    choose A hA hAc using ex
    have step : ∀ i : Fin n, ∃ x, x ∉ A i (by omega) ∧
        A (i+1) (by omega) = insert x (A i (by omega)) := by
      intro i
      have sub : A i (by omega) ⊆ A (i+1) (by omega) :=
        le_of_rank Finset.card hr hC.1 (hA _ _) (hA _ _) (by rw [hAc, hAc]; omega)
      have : (A (i+1) (by omega) \ A i (by omega)).card = 1 := by
        rw [Finset.card_sdiff_of_subset sub, hAc, hAc]; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 this
      have hx' : x ∈ A (i+1) (by omega) \ A i (by omega) := hx ▸ Finset.mem_singleton_self _
      rw [Finset.mem_sdiff] at hx'
      refine ⟨x, hx'.2, ?_⟩
      rw [Finset.insert_eq, ← hx, Finset.sdiff_union_of_subset sub]
    choose x hx1 hx2 using step
    have key : ∀ k (hk : k ≤ n), pre x k = A k hk := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [Finset.card_eq_zero.1 (hAc 0 hk)]
        simp [pre]
      | succ k ih =>
        intro hk
        have := pre_succ x ⟨k, by omega⟩
        simp only at this
        rw [this, ih (by omega), hx2 ⟨k, by omega⟩]
    have xinj : Function.Injective x := by
      have : ∀ i j : Fin n, i < j → x i ≠ x j := by
        intro i j hij h
        apply hx1 j
        rw [← key _ (by omega), ← h, pre, Finset.mem_image]
        exact ⟨i, by simpa using hij, rfl⟩
      intro i j h
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd h (this i j h')
      · exact h'
      · exact absurd h.symm (this j i h')
    have xbij : Function.Bijective x :=
      (Fintype.bijective_iff_injective_and_card x).2 ⟨xinj, by rw [Fintype.card_fin, hn]⟩
    refine ⟨Equiv.ofBijective x xbij, Subtype.ext ?_⟩
    change (Set.range fun k : Fin (n+1) => pre x k) = C
    ext s
    constructor
    · rintro ⟨k, rfl⟩
      change pre x k ∈ C
      rw [key k (by omega)]; exact hA _ _
    · intro hs
      have hsn : s.card ≤ n := hn ▸ Finset.card_le_univ s
      refine ⟨⟨s.card, by omega⟩, ?_⟩
      change pre x s.card = s
      rw [key _ hsn]
      exact eq_of_rank Finset.card hr hC.1 (hA _ _) hs (hAc _ _)
  rw [← Nat.card_eq_of_bijective f ⟨inj, surj⟩, Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivFinOfCardEq hn).symm, Fintype.card_fin]

end Subsets

section Grid

def cnt {N : ℕ} (S : Finset (Fin N)) (k : ℕ) : ℕ := (S.filter fun i : Fin N => (i : ℕ) < k).card

lemma cnt_succ {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    cnt S (i+1) = cnt S i + if i ∈ S then 1 else 0 := by
  unfold cnt
  split_ifs with h
  · have : S.filter (fun j : Fin N => (j:ℕ) < i+1) =
        insert i (S.filter fun j : Fin N => (j:ℕ) < i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hj, h2⟩
        rcases eq_or_ne j i with e | e
        · exact Or.inl e
        · have : (j:ℕ) ≠ i := fun h => e (Fin.ext h)
          exact Or.inr ⟨hj, by omega⟩
      · rintro (rfl | ⟨hj, h2⟩)
        · exact ⟨h, by omega⟩
        · exact ⟨hj, by omega⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
  · rw [Nat.add_zero]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj, h2⟩
      have : (j:ℕ) ≠ i := fun e => h (Fin.ext e ▸ hj)
      exact ⟨hj, by omega⟩
    · rintro ⟨hj, h2⟩
      exact ⟨hj, by omega⟩

lemma count_grid (a b : ℕ) :
    Nat.card {C : Set (Fin (a+1) × Fin (b+1)) // IsMaxChain (· ≤ ·) C} = (a+b).choose a := by
  let r : Fin (a+1) × Fin (b+1) → ℕ := fun x => x.1.val + x.2.val
  have le_def : ∀ x y : Fin (a+1) × Fin (b+1), x ≤ y ↔ x.1.val ≤ y.1.val ∧ x.2.val ≤ y.2.val :=
    fun x y => Iff.rfl
  have hr : StrictMono r := by
    intro x y h
    have h1 := (le_def x y).1 h.le
    have h2 : ¬ (x.1.val = y.1.val ∧ x.2.val = y.2.val) := fun e =>
      h.ne (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
    change x.1.val + x.2.val < y.1.val + y.2.val
    omega
  have htop : r ⊤ = a + b := rfl
  have interp : ∀ x y, x < y → r x + 1 < r y → ∃ z, x < z ∧ z < y := by
    intro x y hxy h
    have h1 := (le_def x y).1 hxy.le
    change x.1.val + x.2.val + 1 < y.1.val + y.2.val at h
    have : ∃ z : Fin (a+1) × Fin (b+1), x ≤ z ∧ z ≤ y ∧ r z = r x + 1 := by
      rcases lt_or_ge x.1.val y.1.val with h' | h'
      · refine ⟨(⟨x.1.val+1, by omega⟩, x.2), ?_, ?_, ?_⟩
        · rw [le_def]; dsimp; omega
        · rw [le_def]; dsimp; omega
        · change x.1.val + 1 + x.2.val = x.1.val + x.2.val + 1; omega
      · refine ⟨(x.1, ⟨x.2.val+1, by omega⟩), ?_, ?_, ?_⟩
        · rw [le_def]; dsimp; omega
        · rw [le_def]; dsimp; omega
        · change x.1.val + (x.2.val + 1) = x.1.val + x.2.val + 1; omega
    obtain ⟨z, h3, h4, h5⟩ := this
    have h6 : r y = y.1.val + y.2.val := rfl
    have h7 : r x = x.1.val + x.2.val := rfl
    refine ⟨z, lt_of_le_of_ne h3 fun e => ?_, lt_of_le_of_ne h4 fun e => ?_⟩
    · rw [← e] at h5; omega
    · rw [e] at h5; omega
  have bound : ∀ S : Finset (Fin (a+b)), S.card = a → ∀ k ≤ a+b,
      cnt S k ≤ a ∧ cnt S k ≤ k ∧ k - cnt S k ≤ b := by
    intro S hS k hk
    have h1 : cnt S k ≤ a := by
      unfold cnt
      exact le_trans (Finset.card_filter_le _ _) hS.le
    have h2 : cnt (Finset.univ : Finset (Fin (a+b))) k = k := by
      have := card_pre (α := Fin (a+b)) (e := id) Function.injective_id hk
      rwa [pre, Finset.image_id] at this
    have h3 : cnt S k ≤ k := by
      rw [← h2]
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans_eq
        (by rw [h2]; exact h2)
    have h4 : cnt (Finset.univ : Finset (Fin (a+b))) k ≤ cnt S k + (Sᶜ).card := by
      unfold cnt
      refine le_trans (Finset.card_le_card (t := (S.filter fun i : Fin (a+b) => (i:ℕ) < k) ∪ Sᶜ) ?_)
        (Finset.card_union_le _ _)
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_compl]
      by_cases h : x ∈ S
      · exact Or.inl ⟨h, hx.2⟩
      · exact Or.inr h
    rw [Finset.card_compl, Fintype.card_fin, hS, h2] at h4
    exact ⟨h1, h3, by omega⟩
  let pt : (S : {S : Finset (Fin (a+b)) // S.card = a}) → Fin (a+b+1) → Fin (a+1) × Fin (b+1) :=
    fun S k =>
      (⟨cnt S.1 k, by have := (bound S.1 S.2 k (by omega)).1; omega⟩,
       ⟨k.val - cnt S.1 k, by have := (bound S.1 S.2 k (by omega)).2.2; omega⟩)
  have rpt : ∀ S k, r (pt S k) = k.val := by
    intro S k
    have := (bound S.1 S.2 k (by omega)).2.1
    change cnt S.1 k + (k.val - cnt S.1 k) = k.val
    omega
  have mono : ∀ S k l, k ≤ l → pt S k ≤ pt S l := by
    intro S k l hkl
    induction l using Fin.induction with
    | zero =>
      have : k = 0 := le_antisymm hkl (Fin.zero_le _)
      rw [this]
    | succ i ih =>
      rcases eq_or_lt_of_le hkl with h | h
      · rw [h]
      refine (ih (Fin.le_castSucc_iff.2 h)).trans ?_
      have h1 := cnt_succ S.1 i
      rw [le_def]
      change cnt S.1 i ≤ cnt S.1 (i.val+1) ∧ i.val - cnt S.1 i ≤ i.val + 1 - cnt S.1 (i.val+1)
      have h2 := (bound S.1 S.2 i (by omega)).2.1
      split_ifs at h1 <;> omega
  let f : {S : Finset (Fin (a+b)) // S.card = a} →
      {C : Set (Fin (a+1) × Fin (b+1)) // IsMaxChain (· ≤ ·) C} := fun S =>
    ⟨Set.range (pt S), by
      refine max_of_all_ranks r hr ?_ ?_
      · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ _
        rcases le_total k l with h | h
        · exact Or.inl (mono S _ _ h)
        · exact Or.inr (mono S _ _ h)
      · intro k hk
        rw [htop] at hk
        exact ⟨_, ⟨⟨k, by omega⟩, rfl⟩, rpt S _⟩⟩
  have inj : Function.Injective f := by
    intro S T h
    have hs : Set.range (pt S) = Set.range (pt T) := congrArg Subtype.val h
    have hp : ∀ k ≤ a+b, cnt S.1 k = cnt T.1 k := by
      intro k hk
      have : pt S ⟨k, by omega⟩ ∈ Set.range (pt T) := hs ▸ ⟨_, rfl⟩
      obtain ⟨l, hl⟩ := this
      have h2 := congrArg r hl
      rw [rpt, rpt] at h2
      have h3 : l = ⟨k, by omega⟩ := Fin.ext h2
      rw [h3] at hl
      exact (congrArg (fun z => z.1.val) hl).symm
    apply Subtype.ext
    ext i
    have h1 := cnt_succ S.1 i
    have h2 := cnt_succ T.1 i
    rw [hp _ (by omega), hp _ (by omega)] at h1
    rw [h1] at h2
    by_cases hS : i ∈ S.1 <;> by_cases hT : i ∈ T.1 <;> simp_all
  have surj : Function.Surjective f := by
    rintro ⟨C, hC⟩
    have ex := all_ranks r hr rfl interp hC
    rw [htop] at ex
    choose A hA hAc using ex
    let S : Finset (Fin (a+b)) := Finset.univ.filter fun i =>
      (A (i.val+1) (by omega)).1.val = (A i.val (by omega)).1.val + 1
    have key : ∀ k (hk : k ≤ a+b), cnt S k = (A k hk).1.val := by
      intro k
      induction k with
      | zero =>
        intro hk
        have : (A 0 hk).1.val + (A 0 hk).2.val = 0 := hAc 0 hk
        have h2 : cnt S 0 = 0 := by simp [cnt]
        omega
      | succ k ih =>
        intro hk
        have h1 := cnt_succ S ⟨k, by omega⟩
        simp only at h1
        rw [h1, ih (by omega)]
        have le : A k (by omega) ≤ A (k+1) hk :=
          le_of_rank r hr hC.1 (hA _ _) (hA _ _) (by rw [hAc, hAc]; omega)
        rw [le_def] at le
        have r1 : (A k (by omega)).1.val + (A k (by omega)).2.val = k := hAc _ _
        have r2 : (A (k+1) hk).1.val + (A (k+1) hk).2.val = k+1 := hAc _ _
        have mem : (⟨k, by omega⟩ : Fin (a+b)) ∈ S ↔
            (A (k+1) hk).1.val = (A k (by omega)).1.val + 1 := by
          simp [S]
        split_ifs with h
        · rw [mem] at h; omega
        · rw [mem] at h; omega
    have topA : A (a+b) le_rfl = ⊤ :=
      eq_of_rank r hr hC.1 (hA _ _) (bot_top_mem hC).2 (by rw [hAc, htop])
    have Scard : S.card = a := by
      have h1 : cnt S (a+b) = S.card := by
        unfold cnt
        rw [Finset.filter_true_of_mem fun i _ => i.isLt]
      rw [← h1, key _ le_rfl, topA]; rfl
    refine ⟨⟨S, Scard⟩, Subtype.ext ?_⟩
    change Set.range (pt ⟨S, Scard⟩) = C
    have eq : ∀ k : Fin (a+b+1), pt ⟨S, Scard⟩ k = A k.val (by omega) := by
      intro k
      have h1 := key k.val (by omega)
      have h2 : (A k.val (by omega)).1.val + (A k.val (by omega)).2.val = k.val := hAc _ _
      refine Prod.ext (Fin.ext h1) (Fin.ext ?_)
      change k.val - cnt S k.val = (A k.val (by omega)).2.val
      omega
    ext s
    constructor
    · rintro ⟨k, rfl⟩
      rw [eq]; exact hA _ _
    · intro hs
      have hsn : r s ≤ a+b := htop ▸ hr.monotone le_top
      refine ⟨⟨r s, by omega⟩, ?_⟩
      rw [eq]
      exact eq_of_rank r hr hC.1 (hA _ _) hs (hAc _ _)
  rw [← Nat.card_eq_of_bijective f ⟨inj, surj⟩, Nat.card_eq_fintype_card,
    Fintype.card_finset_len, Fintype.card_fin]

end Grid

lemma dvd_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (i j k l : ℕ) :
    p^i * q^j ∣ p^k * q^l ↔ i ≤ k ∧ j ≤ l := by
  constructor
  · intro h
    have c1 : Nat.Coprime (p^i) (q^l) := Nat.coprime_pow_primes _ _ hp hq hpq
    have c2 : Nat.Coprime (q^j) (p^k) := Nat.coprime_pow_primes _ _ hq hp hpq.symm
    have h1 : p^i ∣ p^k := c1.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans h)
    have h2 : q^j ∣ q^l := c2.dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans h)
    exact ⟨(Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h1,
      (Nat.pow_dvd_pow_iff_le_right hq.one_lt).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact mul_dvd_mul (pow_dvd_pow _ h1) (pow_dvd_pow _ h2)

lemma count_divisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a b : ℕ) :
    Nat.card {C : Set {d : ℕ // d ∣ p^a * q^b} //
      IsMaxChain (fun x y => x.1 ∣ y.1) C} = (a+b).choose a := by
  let g : Fin (a+1) × Fin (b+1) → {d : ℕ // d ∣ p^a * q^b} := fun x =>
    ⟨p^x.1.val * q^x.2.val, (dvd_pq hp hq hpq _ _ _ _).2
      ⟨by have := x.1.isLt; omega, by have := x.2.isLt; omega⟩⟩
  have gle : ∀ x y, (g x).1 ∣ (g y).1 ↔ x ≤ y := fun x y => dvd_pq hp hq hpq _ _ _ _
  have ginj : Function.Injective g := by
    intro x y h
    apply le_antisymm
    · rw [← gle, h]
    · rw [← gle, h]
  have gsurj : Function.Surjective g := by
    rintro ⟨d, hd⟩
    obtain ⟨d1, d2, h1, h2, rfl⟩ := Nat.dvd_mul.1 hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 h1
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).1 h2
    exact ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), rfl⟩
  let e : ((· ≤ ·) : Fin (a+1) × Fin (b+1) → _ → Prop) ≃r
      (fun x y : {d : ℕ // d ∣ p^a * q^b} => x.1 ∣ y.1) :=
    { toEquiv := Equiv.ofBijective g ⟨ginj, gsurj⟩
      map_rel_iff' := fun {x y} => gle x y }
  rw [← count_grid a b]
  have back : ∀ D : Set {d : ℕ // d ∣ p^a * q^b}, e '' (e.symm '' D) = D := fun D => by
    rw [Set.image_image]; simp
  have forth : ∀ C : Set (Fin (a+1) × Fin (b+1)), e.symm '' (e '' C) = C := fun C => by
    rw [Set.image_image]; simp
  exact Nat.card_congr
    { toFun := fun D => ⟨e.symm '' D.1, D.2.image e.symm⟩
      invFun := fun C => ⟨e '' C.1, C.2.image e⟩
      left_inv := fun D => Subtype.ext (back D.1)
      right_inv := fun C => Subtype.ext (forth C.1) }

lemma divisor_covers {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (i j k l : ℕ) :
    (p^i * q^j ∣ p^k * q^l ∧ p^i * q^j ≠ p^k * q^l ∧
      ∀ d, p^i * q^j ∣ d → d ∣ p^k * q^l → d = p^i * q^j ∨ d = p^k * q^l) ↔
    (k = i+1 ∧ l = j) ∨ (k = i ∧ l = j+1) := by
  have inj : ∀ i j k l : ℕ, p^i * q^j = p^k * q^l ↔ i = k ∧ j = l := by
    intro i j k l
    constructor
    · intro h
      have h1 := (dvd_pq hp hq hpq i j k l).1 (h ▸ dvd_rfl)
      have h2 := (dvd_pq hp hq hpq k l i j).1 (h ▸ dvd_rfl)
      omega
    · rintro ⟨rfl, rfl⟩; rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [dvd_pq hp hq hpq] at h1
    rw [Ne, inj] at h2
    rcases lt_or_ge i k with h | h
    · have := h3 (p^(i+1) * q^j) ((dvd_pq hp hq hpq _ _ _ _).2 ⟨by omega, le_rfl⟩)
        ((dvd_pq hp hq hpq _ _ _ _).2 ⟨by omega, h1.2⟩)
      rw [inj, inj] at this
      omega
    · have := h3 (p^i * q^(j+1)) ((dvd_pq hp hq hpq _ _ _ _).2 ⟨le_rfl, by omega⟩)
        ((dvd_pq hp hq hpq _ _ _ _).2 ⟨h1.1, by omega⟩)
      rw [inj, inj] at this
      omega
  · intro h
    refine ⟨(dvd_pq hp hq hpq _ _ _ _).2 (by omega), by rw [Ne, inj]; omega, fun d hd1 hd2 => ?_⟩
    obtain ⟨d1, d2, e1, e2, rfl⟩ := Nat.dvd_mul.1 hd2
    obtain ⟨m, _, rfl⟩ := (Nat.dvd_prime_pow hp).1 e1
    obtain ⟨n, _, rfl⟩ := (Nat.dvd_prime_pow hq).1 e2
    rw [dvd_pq hp hq hpq] at hd1 hd2
    rw [inj, inj]
    omega

section Elementary

variable (p : ℕ) [hp : Fact p.Prime]

abbrev V := Multiplicative (ZMod p × ZMod p)

lemma card_V : Nat.card (V p) = p^2 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, sq]

lemma order_V (x : V p) (hx : x ≠ 1) : orderOf x = p := by
  refine orderOf_eq_prime ?_ hx
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  ext <;> simp

lemma card_nonid : Nat.card {x : V p // x ≠ 1} = p^2 - 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  classical
  have : Fintype (V p) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card, card_V]

lemma orders (H : Subgroup (V p)) : Nat.card H = 1 ∨ Nat.card H = p ∨ Nat.card H = p^2 := by
  have h : Nat.card H ∣ p^2 := card_V p ▸ Subgroup.card_subgroup_dvd_card H
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp.out).1 h
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp [e]

lemma top_only (H : Subgroup (V p)) : Nat.card H = p^2 ↔ H = ⊤ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  constructor
  · intro h
    exact Subgroup.eq_top_of_card_eq H (h.trans (card_V p).symm)
  · rintro rfl
    rw [Subgroup.card_top, card_V]

lemma gen (H : Subgroup (V p)) (hH : Nat.card H = p) (x : V p) (hx : x ≠ 1) :
    x ∈ H ↔ H = Subgroup.zpowers x := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  constructor
  · intro h
    symm
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 h) ?_
    rw [hH, Nat.card_zpowers, order_V p x hx]
  · rintro rfl
    exact Subgroup.mem_zpowers x

lemma inside (H : Subgroup (V p)) (hH : Nat.card H = p) :
    Nat.card {x : V p // x ∈ H ∧ x ≠ 1} = p - 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  classical
  have : Fintype (V p) := Fintype.ofFinite _
  have e : {x : V p // x ∈ H ∧ x ≠ 1} ≃ {h : H // h ≠ 1} :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      invFun := fun h => ⟨h.1.1, h.1.2, fun e => h.2 (Subtype.ext e)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hH]

lemma card_lines : Nat.card {H : Subgroup (V p) // Nat.card H = p} = p + 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite (Subgroup (V p)) := Finite.of_injective (fun H => (H : Set (V p)))
    SetLike.coe_injective
  have : Fintype {H : Subgroup (V p) // Nat.card H = p} := Fintype.ofFinite _
  have e : {x : V p // x ≠ 1} ≃
      Σ H : {H : Subgroup (V p) // Nat.card H = p}, {x : V p // x ∈ H.1 ∧ x ≠ 1} :=
    { toFun := fun x => ⟨⟨Subgroup.zpowers x.1, by rw [Nat.card_zpowers, order_V p _ x.2]⟩,
        ⟨x.1, Subgroup.mem_zpowers _, x.2⟩⟩
      invFun := fun s => ⟨s.2.1, s.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨H, hH⟩, ⟨x, hxH, hx⟩⟩
        have := (gen p H hH x hx).1 hxH
        subst this
        rfl }
  have h := Nat.card_congr e
  rw [card_nonid, Nat.card_sigma] at h
  simp only [fun H : {H : Subgroup (V p) // Nat.card H = p} => inside p H.1 H.2,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at h
  have h1 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
  have h2 : (p+1) * (p-1) = p^2 - 1 := by
    have := Nat.sq_sub_sq p 1
    simpa using this.symm
  exact Nat.eq_of_mul_eq_mul_right h1 (h.symm.trans h2.symm)

lemma count_subgroup_chains :
    Nat.card {C : Set (Subgroup (V p)) // IsMaxChain (· ≤ ·) C} = p + 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have p2 := hp.out.two_le
  have ppp : p < p^2 := by nlinarith
  have ne_bot : ∀ H : Subgroup (V p), Nat.card H = p → H ≠ ⊥ := by
    intro H h e
    rw [e, Subgroup.card_bot] at h
    omega
  have ne_top : ∀ H : Subgroup (V p), Nat.card H = p → H ≠ ⊤ := by
    intro H h e
    rw [← top_only] at e
    omega
  have three : ∀ H K : Subgroup (V p), Nat.card H = p → (K ≤ H ∨ H ≤ K) →
      K = ⊥ ∨ K = H ∨ K = ⊤ := by
    intro H K hH h
    rcases orders p K with hK | hK | hK
    · exact Or.inl (Subgroup.card_eq_one.1 hK)
    · rcases h with h | h
      · exact Or.inr (Or.inl (Subgroup.eq_of_le_of_card_ge h (by omega)))
      · exact Or.inr (Or.inl (Subgroup.eq_of_le_of_card_ge h (by omega)).symm)
    · exact Or.inr (Or.inr ((top_only p K).1 hK))
  have isMax : ∀ H : Subgroup (V p), Nat.card H = p →
      IsMaxChain (· ≤ ·) ({⊥, H, ⊤} : Set (Subgroup (V p))) := by
    intro H hH
    rw [maxChain_iff]
    refine ⟨?_, fun E hE hs => Set.Subset.antisymm (fun K hK => ?_) hs⟩
    · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hne
      all_goals first
        | exact absurd rfl hne
        | exact Or.inl bot_le
        | exact Or.inr bot_le
        | exact Or.inl le_top
        | exact Or.inr le_top
    · have hHE : H ∈ E := hs (Or.inr (Or.inl rfl))
      have : K ≤ H ∨ H ≤ K := by
        rcases eq_or_ne K H with rfl | hne
        · exact Or.inl le_rfl
        · exact hE hK hHE hne
      exact three H K hH this
  let f : {H : Subgroup (V p) // Nat.card H = p} →
      {C : Set (Subgroup (V p)) // IsMaxChain (· ≤ ·) C} := fun H => ⟨{⊥, H.1, ⊤}, isMax H.1 H.2⟩
  have inj : Function.Injective f := by
    rintro ⟨H, hH⟩ ⟨K, hK⟩ h
    have hs : ({⊥, H, ⊤} : Set (Subgroup (V p))) = {⊥, K, ⊤} := congrArg Subtype.val h
    have : H ∈ ({⊥, K, ⊤} : Set (Subgroup (V p))) := hs ▸ Or.inr (Or.inl rfl)
    rcases this with e | e | e
    · exact absurd e (ne_bot H hH)
    · exact Subtype.ext e
    · exact absurd e (ne_top H hH)
  have surj : Function.Surjective f := by
    rintro ⟨C, hC⟩
    have ex : ∃ H ∈ C, Nat.card H = p := by
      by_contra hcon
      have only : ∀ K ∈ C, K = ⊥ ∨ K = ⊤ := by
        intro K hK
        rcases orders p K with h | h | h
        · exact Or.inl (Subgroup.card_eq_one.1 h)
        · exact absurd ⟨K, hK, h⟩ hcon
        · exact Or.inr ((top_only p K).1 h)
      let x : V p := Multiplicative.ofAdd (1, 0)
      have hx : x ≠ 1 := by
        intro h
        have := congrArg (fun z : V p => z.toAdd.1) h
        exact one_ne_zero this
      have hc : Nat.card (Subgroup.zpowers x) = p := by rw [Nat.card_zpowers, order_V p x hx]
      have : Subgroup.zpowers x ∈ C := mem_of_comparable hC fun K hK => by
        rcases only K hK with rfl | rfl
        exacts [Or.inr bot_le, Or.inl le_top]
      exact hcon ⟨_, this, hc⟩
    obtain ⟨H, hHC, hH⟩ := ex
    refine ⟨⟨H, hH⟩, Subtype.ext ?_⟩
    have hsub : C ⊆ {⊥, H, ⊤} := by
      intro K hK
      have : K ≤ H ∨ H ≤ K := by
        rcases eq_or_ne K H with rfl | hne
        · exact Or.inl le_rfl
        · exact hC.1 hK hHC hne
      exact three H K hH this
    exact (hC.2 (isMax H hH).1 hsub).symm
  rw [← Nat.card_eq_of_bijective f ⟨inj, surj⟩, card_lines]

lemma form_of_chain (C : Set (Subgroup (V p))) (hC : IsMaxChain (· ≤ ·) C) :
    ∃ H : Subgroup (V p), Nat.card H = p ∧ C = {⊥, H, ⊤} := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have ex : ∃ H ∈ C, Nat.card H = p := by
    by_contra hcon
    have only : ∀ K ∈ C, K = ⊥ ∨ K = ⊤ := by
      intro K hK
      rcases orders p K with h | h | h
      · exact Or.inl (Subgroup.card_eq_one.1 h)
      · exact absurd ⟨K, hK, h⟩ hcon
      · exact Or.inr ((top_only p K).1 h)
    let x : V p := Multiplicative.ofAdd (1, 0)
    have hx : x ≠ 1 := by
      intro h
      have := congrArg (fun z : V p => z.toAdd.1) h
      exact one_ne_zero this
    have hc : Nat.card (Subgroup.zpowers x) = p := by rw [Nat.card_zpowers, order_V p x hx]
    have : Subgroup.zpowers x ∈ C := mem_of_comparable hC fun K hK => by
      rcases only K hK with rfl | rfl
      exacts [Or.inr bot_le, Or.inl le_top]
    exact hcon ⟨_, this, hc⟩
  obtain ⟨H, hHC, hH⟩ := ex
  refine ⟨H, hH, ?_⟩
  have three : ∀ K : Subgroup (V p), (K ≤ H ∨ H ≤ K) → K = ⊥ ∨ K = H ∨ K = ⊤ := by
    intro K h
    rcases orders p K with hK | hK | hK
    · exact Or.inl (Subgroup.card_eq_one.1 hK)
    · rcases h with h | h
      · exact Or.inr (Or.inl (Subgroup.eq_of_le_of_card_ge h (by omega)))
      · exact Or.inr (Or.inl (Subgroup.eq_of_le_of_card_ge h (by omega)).symm)
    · exact Or.inr (Or.inr ((top_only p K).1 hK))
  have bt : ⊥ ∈ C ∧ ⊤ ∈ C := ⟨mem_of_comparable hC fun _ _ => Or.inl bot_le,
    mem_of_comparable hC fun _ _ => Or.inr le_top⟩
  refine Set.Subset.antisymm (fun K hK => ?_) ?_
  · have : K ≤ H ∨ H ≤ K := by
      rcases eq_or_ne K H with rfl | hne
      · exact Or.inl le_rfl
      · exact hC.1 hK hHC hne
    exact three K this
  · rintro K (rfl | rfl | rfl)
    exacts [bt.1, hHC, bt.2]

end Elementary

/-- `x.grp.order.chains-and-antichains.06.solution` -/
theorem count_maximal_chains :
    (∀ (P : Type*) [PartialOrder P] [Finite P] [BoundedOrder P] (C : Set P),
      IsMaxChain (· ≤ ·) C → (⊥ ∈ C ∧ ⊤ ∈ C) ∧
        ∀ x ∈ C, ∀ y ∈ C, x < y → (∀ z ∈ C, ¬ (x < z ∧ z < y)) → x ⋖ y) ∧
    (∀ (α : Type*) [DecidableEq α] (A B : Finset α),
      A ⋖ B ↔ ∃ s, ∃ h : s ∉ A, Finset.cons s A h = B) ∧
    (∀ (α : Type*) [Fintype α] [DecidableEq α],
      Nat.card {C : Set (Finset α) // IsMaxChain (· ≤ ·) C} = (Fintype.card α).factorial) ∧
    (∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
      Nat.card {C : Set {d : ℕ // d ∣ p^a * q^b} //
        IsMaxChain (fun x y => x.1 ∣ y.1) C} = (a+b).choose a) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ i j k l : ℕ,
      (p^i * q^j ∣ p^k * q^l ∧ p^i * q^j ≠ p^k * q^l ∧
        ∀ d, p^i * q^j ∣ d → d ∣ p^k * q^l → d = p^i * q^j ∨ d = p^k * q^l) ↔
      (k = i+1 ∧ l = j) ∨ (k = i ∧ l = j+1)) ∧
    (∀ p : ℕ, p.Prime →
      (∀ H : Subgroup (V p), Nat.card H = 1 ∨ Nat.card H = p ∨ Nat.card H = p^2) ∧
      (∀ H : Subgroup (V p), Nat.card H = p^2 ↔ H = ⊤) ∧
      (∀ x : V p, x ≠ 1 → orderOf x = p) ∧
      Nat.card {x : V p // x ≠ 1} = p^2 - 1 ∧
      (∀ x : V p, x ≠ 1 → ∀ H : Subgroup (V p), Nat.card H = p →
        (x ∈ H ↔ H = Subgroup.zpowers x)) ∧
      (∀ H : Subgroup (V p), Nat.card H = p → Nat.card {x : V p // x ∈ H ∧ x ≠ 1} = p - 1) ∧
      Nat.card {H : Subgroup (V p) // Nat.card H = p} = p + 1 ∧
      Nat.card {C : Set (Subgroup (V p)) // IsMaxChain (· ≤ ·) C} = p + 1 ∧
      (∀ C : Set (Subgroup (V p)), IsMaxChain (· ≤ ·) C →
        ∃ H : Subgroup (V p), Nat.card H = p ∧ C = {⊥, H, ⊤})) := by
  refine ⟨fun P _ _ _ C h => ⟨bot_top_mem h, fun x hx y hy hxy hno =>
      covers_of_consecutive h hx hy hxy hno⟩,
    fun α _ A B => Finset.covBy_iff_exists_cons,
    fun α _ _ => count_subsets rfl,
    fun p q a b hp hq h => count_divisors hp hq h a b,
    fun p q hp hq h i j k l => divisor_covers hp hq h i j k l, fun p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨orders p, top_only p, order_V p, card_nonid p,
    fun x hx H hH => gen p H hH x hx, inside p, card_lines p, count_subgroup_chains p,
    form_of_chain p⟩

/-! ### Exercises 7 and 9 -/

lemma mem_U {G : Type*} [Group G] {H : ℕ → Subgroup G} (hH : Monotone H) (x : G) :
    x ∈ ⨆ n, H n ↔ ∃ n, x ∈ H n :=
  Subgroup.mem_iSup_of_directed hH.directed_le

lemma finite_in_one {G : Type*} [Group G] {H : ℕ → Subgroup G} (hH : Monotone H)
    (s : Finset G) (hs : ∀ x ∈ s, x ∈ ⨆ n, H n) : ∃ N, ∀ x ∈ s, x ∈ H N := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨N, hN⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨M, hM⟩ := (mem_U hH a).1 (hs a (Finset.mem_insert_self _ _))
    refine ⟨max N M, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hH (le_max_right _ _) hM
    · exact hH (le_max_left _ _) (hN x hx)

lemma fg_in_one {G : Type*} [Group G] {H : ℕ → Subgroup G} (hH : Monotone H)
    (h : Subgroup.FG (⨆ n, H n)) : ∃ N, (⨆ n, H n) = H N := by
  obtain ⟨S, hs, hfin⟩ := (Subgroup.fg_iff _).1 h
  obtain ⟨N, hN⟩ := finite_in_one hH hfin.toFinset fun x hx =>
    hs ▸ Subgroup.subset_closure (hfin.mem_toFinset.1 hx)
  refine ⟨N, le_antisymm ?_ (le_iSup H N)⟩
  rw [← hs, Subgroup.closure_le]
  exact fun x hx => hN x (hfin.mem_toFinset.2 hx)

lemma fg_of_cyclic {G : Type*} [Group G] (h : IsCyclic G) : Group.FG G := by
  obtain ⟨g, hg⟩ := h.exists_generator
  refine Group.fg_iff.2 ⟨{g}, ?_, Set.finite_singleton g⟩
  rw [← Subgroup.zpowers_eq_closure, eq_top_iff]
  exact fun x _ => hg x

/-- `x.grp.order.chains-and-antichains.09.solution` -/
theorem ascending_chain_of_fg :
    (∀ (G : Type*) [Group G], (∀ K : Subgroup G, Subgroup.FG K) → ∀ H : ℕ → Subgroup G, Monotone H →
      ((⨆ n, H n : Subgroup G) : Set G) = ⋃ n, (H n : Set G) ∧
      ∃ N, (⨆ n, H n) = H N ∧ ∀ i ≥ N, H i = H N) ∧
    (Group.FG (Multiplicative ℤ) ∧ Infinite (Subgroup (Multiplicative ℤ))) ∧
    (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) = ⊤ ∧ Infinite (Multiplicative ℤ)) := by
  refine ⟨fun G _ hfg H hH => ⟨Subgroup.coe_iSup_of_directed hH.directed_le, ?_⟩,
    ⟨inferInstance, ?_⟩, ?_, inferInstance⟩
  · obtain ⟨N, hN⟩ := fg_in_one hH (hfg _)
    exact ⟨N, hN, fun i hi => le_antisymm (hN ▸ le_iSup H i) (hH hi)⟩
  · refine Infinite.of_injective
      (fun n : ℕ => Subgroup.zpowers (Multiplicative.ofAdd ((2:ℤ)^n))) fun m n h => ?_
    have key : ∀ m n : ℕ, Subgroup.zpowers (Multiplicative.ofAdd ((2:ℤ)^m)) =
        Subgroup.zpowers (Multiplicative.ofAdd ((2:ℤ)^n)) → n ≤ m := by
      intro m n h
      have : Multiplicative.ofAdd ((2:ℤ)^m) ∈
          Subgroup.zpowers (Multiplicative.ofAdd ((2:ℤ)^n)) := h ▸ Subgroup.mem_zpowers _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 this
      have h2 : k * (2:ℤ)^n = 2^m := by
        have := congrArg Multiplicative.toAdd hk
        simpa using this
      have h3 : (2:ℤ)^n ∣ 2^m := ⟨k, by rw [← h2, mul_comm]⟩
      exact (pow_dvd_pow_iff (by norm_num) (by decide)).1 h3
    exact le_antisymm (key n m h.symm) (key m n h)
  · rw [eq_top_iff]
    intro x _
    refine Subgroup.mem_zpowers_iff.2 ⟨x.toAdd, ?_⟩
    apply Multiplicative.toAdd.injective
    simp

/-! The Prüfer 2-group and the rationals. -/

abbrev T := Multiplicative (AddCircle (1 : ℚ))

noncomputable def x (n : ℕ) : T := Multiplicative.ofAdd (((1 / (2^n : ℕ) : ℚ)) : AddCircle (1:ℚ))

lemma x_order (n : ℕ) : orderOf (x n) = 2^n := by
  rw [x, orderOf_ofAdd_eq_addOrderOf]
  exact AddCircle.addOrderOf_period_div (p := (1:ℚ)) (by positivity)

lemma x_sq (n : ℕ) : x (n+1) ^ 2 = x n := by
  unfold x
  rw [← ofAdd_nsmul, ← AddCircle.coe_nsmul]
  congr 2
  push_cast
  rw [nsmul_eq_mul, pow_succ]
  field_simp
  norm_num

lemma x_mono : Monotone fun n => Subgroup.zpowers (x n) :=
  monotone_nat_of_le_succ fun n => by
    rw [Subgroup.zpowers_le, ← x_sq n]
    exact Subgroup.npow_mem_zpowers _ _

noncomputable abbrev Pr : Subgroup T := ⨆ n, Subgroup.zpowers (x n)

noncomputable def K (n : ℕ) : Subgroup Pr := (Subgroup.zpowers (x n)).subgroupOf Pr

lemma prufer :
    Monotone K ∧ (∀ n, IsCyclic (K n) ∧ Nat.card (K n) = 2^n ∧ Finite (K n) ∧ Subgroup.FG (K n) ∧
      K n ≠ ⊤) ∧ (⨆ n, K n) = ⊤ ∧ ¬ Finite Pr ∧ ¬ Group.FG Pr ∧ ¬ IsCyclic Pr := by
  have le : ∀ n, Subgroup.zpowers (x n) ≤ Pr := fun n => le_iSup (fun n => Subgroup.zpowers (x n)) n
  have mono : Monotone K := fun a b h y hy => x_mono h hy
  have eqv : ∀ n, K n ≃* Subgroup.zpowers (x n) := fun n => Subgroup.subgroupOfEquivOfLe (le n)
  have card : ∀ n, Nat.card (K n) = 2^n := fun n => by
    rw [Nat.card_congr (eqv n).toEquiv, Nat.card_zpowers, x_order]
  have fin : ∀ n, Finite (K n) := fun n =>
    (Nat.card_pos_iff.1 (by rw [card]; positivity)).2
  have inf : ¬ Finite Pr := by
    intro h
    have h1 := Subgroup.card_le_card_group (K (Nat.card Pr))
    rw [card] at h1
    exact absurd h1 (not_le.2 Nat.lt_two_pow_self)
  have top : (⨆ n, K n) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    obtain ⟨n, hn⟩ := (mem_U x_mono y).1 hy
    exact (mem_U mono _).2 ⟨n, hn⟩
  have proper : ∀ n, K n ≠ ⊤ := by
    intro n h
    have := fin n
    rw [h] at this
    exact inf (Finite.of_equiv _ Subgroup.topEquiv.toEquiv)
  have nfg : ¬ Group.FG Pr := by
    intro h
    have h2 : Subgroup.FG (⨆ n, K n) := by
      rw [top]; exact Group.fg_def.1 h
    obtain ⟨N, hN⟩ := fg_in_one mono h2
    exact proper N (hN.symm.trans top)
  refine ⟨mono, fun n => ⟨?_, card n, fin n, ?_, proper n⟩, top, inf, nfg, fun h => ?_⟩
  · exact isCyclic_of_surjective (eqv n).symm (eqv n).symm.surjective
  · have := fin n
    exact (Group.fg_iff_subgroup_fg _).1 inferInstance
  · exact nfg (fg_of_cyclic h)

noncomputable def Q (n : ℕ) : Subgroup (Multiplicative ℚ) :=
  Subgroup.zpowers (Multiplicative.ofAdd (1 / (n.factorial : ℚ)))

lemma rationals :
    Monotone Q ∧ (∀ n, IsCyclic (Q n) ∧ Infinite (Q n) ∧ Q n ≠ ⊤) ∧ (⨆ n, Q n) = ⊤ ∧
      ¬ Group.FG (Multiplicative ℚ) ∧ ¬ IsCyclic (Multiplicative ℚ) ∧
      (∀ y : Multiplicative ℚ, y ≠ 1 → ¬ IsOfFinOrder y) := by
  have mono : Monotone Q := monotone_nat_of_le_succ fun n => by
    unfold Q
    rw [Subgroup.zpowers_le]
    refine Subgroup.mem_zpowers_iff.2 ⟨(n+1 : ℕ), ?_⟩
    rw [← ofAdd_zsmul]
    congr 1
    rw [zsmul_eq_mul, Nat.factorial_succ]
    have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    push_cast
    field_simp
  have top : (⨆ n, Q n) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine (mem_U mono _).2 ⟨y.toAdd.den, Subgroup.mem_zpowers_iff.2
      ⟨y.toAdd.num * ((y.toAdd.den - 1).factorial : ℤ), ?_⟩⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
    have h1 : y.toAdd.den.factorial = y.toAdd.den * (y.toAdd.den - 1).factorial :=
      (Nat.mul_factorial_pred y.toAdd.den_nz).symm
    have h2 : ((y.toAdd.den - 1).factorial : ℚ) ≠ 0 := by
      exact_mod_cast (y.toAdd.den - 1).factorial_ne_zero
    conv_rhs => rw [← Rat.num_div_den y.toAdd]
    rw [h1]
    push_cast
    field_simp
  have proper : ∀ n, Q n ≠ ⊤ := by
    intro n h
    have : Multiplicative.ofAdd (1 / (2 * n.factorial : ℚ)) ∈ Q n := h ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 this
    have h1 := congrArg Multiplicative.toAdd hk
    rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, zsmul_eq_mul] at h1
    have h2 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp at h1
    have h3 : k * 2 = 1 := by exact_mod_cast h1
    omega
  have nfg : ¬ Group.FG (Multiplicative ℚ) := by
    intro h
    have h2 : Subgroup.FG (⨆ n, Q n) := by
      rw [top]; exact Group.fg_def.1 h
    obtain ⟨N, hN⟩ := fg_in_one mono h2
    exact proper N (hN.symm.trans top)
  have inf : ∀ n, Infinite (Q n) := by
    intro n
    have : ¬ IsOfFinOrder (Multiplicative.ofAdd (1 / (n.factorial : ℚ))) := by
      rw [isOfFinOrder_iff_pow_eq_one]
      rintro ⟨m, hm, h⟩
      have h1 := congrArg Multiplicative.toAdd h
      rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul] at h1
      have h2 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      field_simp at h1
      have : m = 0 := by exact_mod_cast h1
      omega
    exact infinite_zpowers.2 this
  refine ⟨mono, fun n => ⟨?_, inf n, proper n⟩, top, nfg, fun h => nfg (fg_of_cyclic h), ?_⟩
  · unfold Q; infer_instance
  · intro y hy h
    obtain ⟨m, hm, h'⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have h1 := congrArg Multiplicative.toAdd h'
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have : m = 0 := by exact_mod_cast h2
      omega
    · exact hy (Multiplicative.toAdd.injective h2)

/-- `x.grp.order.chains-and-antichains.07.solution` -/
theorem unions_of_ascending_sequences :
    (∀ (G : Type*) [Group G] (H : ℕ → Subgroup G), Monotone H →
      ((⨆ n, H n : Subgroup G) : Set G) = ⋃ n, (H n : Set G) ∧
      (∀ u ∈ ⨆ n, H n, ∀ v ∈ ⨆ n, H n, ∃ i, u ∈ H i ∧ v ∈ H i) ∧
      ((∀ n, (H n).Normal) → (⨆ n, H n).Normal) ∧
      ((∀ n, IsMulCommutative (H n)) → IsMulCommutative (⨆ n, H n : Subgroup G)) ∧
      (∀ p : ℕ, p.Prime → (∀ n, ∀ g ∈ H n, ∃ k, orderOf g = p^k) →
        ∀ g ∈ ⨆ n, H n, ∃ k, orderOf g = p^k)) ∧
    (Monotone K ∧ (∀ n, IsCyclic (K n) ∧ Nat.card (K n) = 2^n ∧ Finite (K n) ∧ Subgroup.FG (K n) ∧
      K n ≠ ⊤) ∧ (⨆ n, K n) = ⊤ ∧ ¬ Finite Pr ∧ ¬ Group.FG Pr ∧ ¬ IsCyclic Pr) ∧
    (Monotone Q ∧ (∀ n, IsCyclic (Q n) ∧ Infinite (Q n) ∧ Q n ≠ ⊤) ∧ (⨆ n, Q n) = ⊤ ∧
      ¬ Group.FG (Multiplicative ℚ) ∧ ¬ IsCyclic (Multiplicative ℚ) ∧
      (∀ y : Multiplicative ℚ, y ≠ 1 → ¬ IsOfFinOrder y)) := by
  refine ⟨fun G _ H hH => ?_, prufer, rationals⟩
  have two : ∀ u ∈ ⨆ n, H n, ∀ v ∈ ⨆ n, H n, ∃ i, u ∈ H i ∧ v ∈ H i := by
    intro u hu v hv
    obtain ⟨i, hi⟩ := (mem_U hH u).1 hu
    obtain ⟨j, hj⟩ := (mem_U hH v).1 hv
    exact ⟨max i j, hH (le_max_left _ _) hi, hH (le_max_right _ _) hj⟩
  refine ⟨Subgroup.coe_iSup_of_directed hH.directed_le, two, fun hn => ?_, fun hc => ?_,
    fun p _ h g hg => ?_⟩
  · refine ⟨fun u hu g => ?_⟩
    obtain ⟨i, hi⟩ := (mem_U hH u).1 hu
    exact (mem_U hH _).2 ⟨i, (hn i).conj_mem u hi g⟩
  · refine ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => Subtype.ext ?_⟩⟩
    obtain ⟨i, hi, hj⟩ := two u hu v hv
    have := (hc i).is_comm.comm ⟨u, hi⟩ ⟨v, hj⟩
    change u * v = v * u
    exact congrArg Subtype.val this
  · obtain ⟨i, hi⟩ := (mem_U hH g).1 hg
    exact h i g hi

/-! ### Exercise 8 -/

def shift : Multiplicative ℤ →* Equiv.Perm ℚ where
  toFun n := Equiv.addRight (n.toAdd : ℚ)
  map_one' := by ext; simp
  map_mul' a b := by
    ext y
    simp only [toAdd_mul, Equiv.Perm.mul_apply, Equiv.coe_addRight]
    push_cast
    ring

def dbl : Equiv.Perm ℚ := Equiv.mulLeft₀ 2 (by norm_num)

lemma conj_shift (n : ℤ) :
    MulAut.conj dbl (shift (Multiplicative.ofAdd n)) = shift (Multiplicative.ofAdd (2*n)) := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  ext y
  change (2:ℚ) * (y + (n:ℚ)) = 2 * y + ((2*n : ℤ) : ℚ)
  push_cast
  ring

lemma shift_inj : Function.Injective shift := by
  intro a b h
  have := congrArg (fun f : Equiv.Perm ℚ => f 0) h
  simp [shift] at this
  exact this

lemma perm_witness :
    let H : Subgroup (Equiv.Perm ℚ) := shift.range
    let E : Subgroup (Equiv.Perm ℚ) := H.map (MulAut.conj dbl).toMonoidHom
    (∀ f, f ∈ E ↔ ∃ n : ℤ, f = shift (Multiplicative.ofAdd (2*n))) ∧
    E < H ∧ Nonempty (H ≃ E) ∧ ¬ H.map (MulAut.conj dbl⁻¹).toMonoidHom ≤ H := by
  intro H E
  have memE : ∀ f, f ∈ E ↔ ∃ n : ℤ, f = shift (Multiplicative.ofAdd (2*n)) := by
    intro f
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n.toAdd, conj_shift n.toAdd⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨Multiplicative.ofAdd n, rfl⟩, conj_shift n⟩
  have le : E ≤ H := by
    intro f hf
    obtain ⟨n, rfl⟩ := (memE f).1 hf
    exact ⟨_, rfl⟩
  have one : shift (Multiplicative.ofAdd 1) ∉ E := by
    intro h
    obtain ⟨n, hn⟩ := (memE _).1 h
    have := congrArg Multiplicative.toAdd (shift_inj hn)
    rw [toAdd_ofAdd, toAdd_ofAdd] at this
    omega
  refine ⟨memE, lt_of_le_of_ne le fun h => one (h ▸ ⟨_, rfl⟩),
    ⟨(Subgroup.equivMapOfInjective H _ (MulAut.conj dbl).injective).toEquiv⟩, fun h => ?_⟩
  apply one
  have h1 : (MulAut.conj dbl⁻¹) (shift (Multiplicative.ofAdd 1)) ∈ H :=
    h ⟨_, ⟨_, rfl⟩, rfl⟩
  refine ⟨_, h1, ?_⟩
  change MulAut.conj dbl (MulAut.conj dbl⁻¹ _) = _
  rw [map_inv, MulAut.apply_inv_self]

/-- `x.grp.order.chains-and-antichains.08.solution` -/
theorem step_four_is_wrong :
    (∃ f : ℤ → ℤ, Function.Injective f ∧ Set.range f = {m : ℤ | Even m} ∧
      {m : ℤ | Even m} ⊂ Set.univ) ∧
    (let H : Subgroup (Equiv.Perm ℚ) := shift.range
     let E : Subgroup (Equiv.Perm ℚ) := H.map (MulAut.conj dbl).toMonoidHom
     (∀ f, f ∈ E ↔ ∃ n : ℤ, f = shift (Multiplicative.ofAdd (2*n))) ∧
     E < H ∧ Nonempty (H ≃ E) ∧ ¬ H.map (MulAut.conj dbl⁻¹).toMonoidHom ≤ H) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (g : G),
      (∀ A B : Set G, A ⊆ B → MulAut.conj g '' A ⊆ MulAut.conj g '' B) ∧
      Function.Injective (MulAut.conj g) ∧
      (H.map (MulAut.conj g).toMonoidHom ≤ H → H ≤ H.map (MulAut.conj g⁻¹).toMonoidHom) ∧
      (H.map (MulAut.conj g).toMonoidHom = H → H.map (MulAut.conj g⁻¹).toMonoidHom ≤ H) ∧
      (Finite H → H.map (MulAut.conj g).toMonoidHom ≤ H →
        H.map (MulAut.conj g).toMonoidHom = H ∧ H.map (MulAut.conj g⁻¹).toMonoidHom ≤ H)) := by
  refine ⟨⟨fun m => 2*m, fun a b h => by dsimp at h; omega, ?_, ?_⟩, perm_witness,
    fun G _ H g => ?_⟩
  · ext m
    simp only [Set.mem_range, Set.mem_ofPred_eq, even_iff_exists_two_mul]
    exact ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩
  · refine ⟨Set.subset_univ _, fun h => ?_⟩
    have := h (Set.mem_univ 1)
    simp at this
  · have inv : ∀ a : G, MulAut.conj g⁻¹ (MulAut.conj g a) = a := by
      intro a; rw [map_inv, MulAut.inv_apply_self]
    have h5 : H.map (MulAut.conj g).toMonoidHom = H →
        H.map (MulAut.conj g⁻¹).toMonoidHom ≤ H := by
      rintro h _ ⟨a, ha, rfl⟩
      rw [← h] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      change MulAut.conj g⁻¹ (MulAut.conj g b) ∈ H
      rw [inv]; exact hb
    refine ⟨fun A B h => Set.image_mono h, (MulAut.conj g).injective, fun h a ha => ?_, h5,
      fun _ h => ?_⟩
    · exact ⟨MulAut.conj g a, h ⟨a, ha, rfl⟩, inv a⟩
    · have e : H.map (MulAut.conj g).toMonoidHom = H := by
        refine Subgroup.eq_of_le_of_card_ge h (le_of_eq ?_)
        exact Nat.card_congr
          (Subgroup.equivMapOfInjective H _ (MulAut.conj g).injective).toEquiv
      exact ⟨e, h5 e⟩

end Arche.Lessons.Sol.L2.B11
