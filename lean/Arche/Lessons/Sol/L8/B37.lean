import Mathlib

/-!
Witnesses of eight false claims from the techniques cluster.
-/

namespace Arche.Lessons.Sol.L8.B37

/-! ### Canonical representatives -/

/-- `tech.check-well-definedness.false-canonical-representatives.witness` -/
theorem canonical_representatives :
    let f : ZMod 2 → ZMod 3 := fun x => (x.val : ZMod 3)
    (∀ x y : ℤ, ((x + y : ℤ) : ZMod 3) = (x : ZMod 3) + (y : ZMod 3)) ∧
    f (1 + 1) = f 0 ∧ f 0 = 0 ∧ f 1 + f 1 = 2 ∧ f (1 + 1) ≠ f 1 + f 1 ∧
    ((1 : ZMod 2) + 1).val = 0 ∧ (1 : ZMod 2).val + (1 : ZMod 2).val = 2 ∧
    (0 : ZMod 2) = 2 ∧ (0 : ZMod 3) ≠ 2 ∧
    (∀ x : ZMod 2, (x.val : ZMod 2) = x) ∧
    (∀ m : ℕ, ∀ x y : ZMod 1, (((x + y).val : ℕ) : ZMod m) = (x.val : ZMod m) + (y.val : ZMod m)) ∧
    (¬ ∀ (n m : ℕ) (r : ℤ →+ ZMod m) (x y : ZMod n),
      r ((x + y).val : ℤ) = r (x.val : ℤ) + r (y.val : ℤ)) := by
  intro f
  refine ⟨fun x y => by push_cast; ring, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro m x y
    have h : ∀ z : ZMod 1, z.val = 0 := by decide
    simp [h]
  · intro h
    have := h 2 3 (Int.castAddHom (ZMod 3)) 1 1
    revert this
    decide

/-! ### Irredundant generating sets -/

/-- A generating set from which no element can be removed. -/
def Irr {G : Type*} [Group G] (S : Set G) : Prop :=
  Subgroup.closure S = ⊤ ∧ ∀ s ∈ S, Subgroup.closure (S \ {s}) ≠ ⊤

def AIrr {G : Type*} [AddGroup G] (S : Set G) : Prop :=
  AddSubgroup.closure S = ⊤ ∧ ∀ s ∈ S, AddSubgroup.closure (S \ {s}) ≠ ⊤

lemma irr_eq_singleton {G : Type*} [Group G] {S : Set G} (h : Irr S) {g : G} (hg : g ∈ S)
    (htop : Subgroup.closure {g} = ⊤) : S = {g} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 hg)
  intro s hs
  by_contra hne
  apply h.2 s hs
  apply top_unique
  rw [← htop]
  apply Subgroup.closure_mono
  rw [Set.singleton_subset_iff]
  refine ⟨hg, fun e => hne ?_⟩
  simp only [Set.mem_singleton_iff] at e ⊢
  exact e.symm

lemma irr_one_notMem {G : Type*} [Group G] {S : Set G} (h : Irr S) : (1 : G) ∉ S := by
  intro h1
  apply h.2 1 h1
  rw [Subgroup.closure_sdiff_one]
  exact h.1

/-- In a group of order at most five all irredundant generating sets have one size. -/
lemma small_irr {G : Type*} [Group G] [Finite G] (hG : Nat.card G ≤ 5) (S T : Set G)
    (hS : Irr S) (hT : Irr T) : S.ncard = T.ncard := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have nontriv : ∀ U : Set G, Irr U → 1 < Nat.card G → ∃ g ∈ U, g ≠ 1 := by
    intro U hU h1
    by_contra hc
    push Not at hc
    have : Subgroup.closure U = ⊥ := by
      rw [Subgroup.closure_eq_bot_iff]
      intro u hu
      exact hc u hu
    rw [hU.1] at this
    have h2 := congrArg (fun H : Subgroup G => Nat.card H) this
    simp at h2
    omega
  by_cases h1 : Nat.card G = 1
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h1).1
    have e : ∀ U : Set G, Irr U → U = ∅ := by
      intro U hU
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hu
      exact irr_one_notMem hU (Subsingleton.elim u 1 ▸ hu)
    rw [e S hS, e T hT]
  have h2 : 1 < Nat.card G := by omega
  by_cases hcyc : ∃ g : G, orderOf g = Nat.card G
  · have key : ∀ U : Set G, Irr U → U.ncard = 1 := by
      intro U hU
      have : ∃ g ∈ U, Subgroup.closure {g} = ⊤ := by
        have gen : ∀ x : G, orderOf x = Nat.card G → Subgroup.closure {x} = ⊤ := by
          intro x hx
          apply Subgroup.eq_top_of_card_eq
          rw [← Subgroup.zpowers_eq_closure, Nat.card_zpowers, hx]
        by_cases h4 : Nat.card G = 4
        · by_contra hc
          push Not at hc
          obtain ⟨g, hg⟩ := hcyc
          have hsub : U ⊆ Subgroup.zpowers (g ^ 2) := by
            intro u hu
            have hg' : Subgroup.zpowers g = ⊤ := by
              rw [Subgroup.zpowers_eq_closure]; exact gen g hg
            have : u ∈ Subgroup.zpowers g := hg' ▸ Subgroup.mem_top u
            obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 this
            rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
            · refine Subgroup.mem_zpowers_iff.2 ⟨j, ?_⟩
              rw [← hk, hj, ← zpow_natCast, ← zpow_mul]
              congr 1; push_cast; ring
            · exfalso
              apply hc u hu
              apply gen
              rw [h4, ← hk]
              have g4 : g ^ (4 : ℤ) = 1 := by
                have := pow_orderOf_eq_one g
                rw [hg, h4] at this
                exact_mod_cast this
              have : orderOf (g ^ k) = orderOf g := by
                apply orderOf_eq_orderOf_iff.2
                intro n
                constructor
                · intro hn
                  have e : (g ^ k) ^ k = g := by
                    rw [← zpow_mul, hj]
                    have : (2 * j + 1) * (2 * j + 1) = 4 * (j * j + j) + 1 := by ring
                    rw [this, zpow_add, zpow_mul, g4, one_zpow, one_mul, zpow_one]
                  have : ((g ^ k) ^ k) ^ n = 1 := by
                    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hn,
                      one_zpow]
                  rwa [e] at this
                · intro hn
                  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hn, one_zpow]
              rw [this, hg, h4]
          have hle : Subgroup.closure U ≤ Subgroup.zpowers (g ^ 2) :=
            (Subgroup.closure_le _).2 hsub
          rw [hU.1, top_le_iff] at hle
          have := congrArg (fun H : Subgroup G => Nat.card H) hle
          simp only [Nat.card_zpowers, Subgroup.card_top] at this
          rw [orderOf_pow, hg, h4] at this
          revert this; decide
        · have hp : (Nat.card G).Prime := by
            have : Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 5 := by omega
            rcases this with h | h | h <;> rw [h] <;> norm_num
          obtain ⟨u, hu, hu1⟩ := nontriv U hU h2
          refine ⟨u, hu, gen u ?_⟩
          rcases (Nat.dvd_prime hp).1 (orderOf_dvd_natCard u) with h | h
          · exact absurd (orderOf_eq_one_iff.1 h) hu1
          · exact h
      obtain ⟨g, hg, htop⟩ := this
      rw [irr_eq_singleton hU hg htop, Set.ncard_singleton]
    rw [key S hS, key T hT]
  · have h4 : Nat.card G = 4 := by
      by_contra h4
      have hp : (Nat.card G).Prime := by
        have : Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 5 := by omega
        rcases this with h | h | h <;> rw [h] <;> norm_num
      obtain ⟨u, _, hu1⟩ := nontriv S hS h2
      rcases (Nat.dvd_prime hp).1 (orderOf_dvd_natCard u) with h | h
      · exact hu1 (orderOf_eq_one_iff.1 h)
      · exact hcyc ⟨u, h⟩
    have ord : ∀ u : G, u ≠ 1 → orderOf u = 2 := by
      intro u hu
      have hd : orderOf u ∣ 2 ^ 2 := by
        have := orderOf_dvd_natCard u
        rwa [h4] at this
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      interval_cases k
      · exact absurd (orderOf_eq_one_iff.1 (by simpa using e)) hu
      · simpa using e
      · exact absurd ⟨u, by rw [h4, e]; rfl⟩ hcyc
    have key : ∀ U : Set G, Irr U → U.ncard = 2 := by
      intro U hU
      obtain ⟨a, ha, ha1⟩ := nontriv U hU h2
      have cl : Nat.card (Subgroup.closure ({a} : Set G)) = 2 := by
        rw [← Subgroup.zpowers_eq_closure, Nat.card_zpowers, ord a ha1]
      have : ∃ b ∈ U, b ∉ Subgroup.closure ({a} : Set G) := by
        by_contra hc
        push Not at hc
        have hle : Subgroup.closure U ≤ Subgroup.closure {a} := (Subgroup.closure_le _).2 hc
        rw [hU.1, top_le_iff] at hle
        rw [hle, Subgroup.card_top, h4] at cl
        omega
      obtain ⟨b, hb, hbn⟩ := this
      have hab : a ≠ b := by
        rintro rfl
        exact hbn (Subgroup.subset_closure rfl)
      have htop : Subgroup.closure ({a, b} : Set G) = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        have hlt : Subgroup.closure ({a} : Set G) < Subgroup.closure {a, b} := by
          refine lt_of_le_of_ne (Subgroup.closure_mono (by simp)) fun e => hbn ?_
          rw [e]; exact Subgroup.subset_closure (by simp)
        have hd := Subgroup.card_subgroup_dvd_card (Subgroup.closure ({a, b} : Set G))
        have hle := Subgroup.card_le_of_le hlt.le
        have hne : Nat.card (Subgroup.closure ({a, b} : Set G)) ≠ 2 := by
          intro h
          exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le (by rw [h, cl]))
        rw [h4] at hd ⊢
        rw [cl] at hle
        have := Nat.le_of_dvd (by norm_num) hd
        interval_cases h : Nat.card (Subgroup.closure ({a, b} : Set G)) <;> omega
      have : U = {a, b} := by
        refine Set.Subset.antisymm ?_ (by
          intro x hx
          rcases hx with rfl | rfl
          · exact ha
          · exact hb)
        intro s hs
        by_contra hne
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
        apply hU.2 s hs
        apply top_unique
        rw [← htop]
        apply Subgroup.closure_mono
        rintro x (rfl | rfl)
        · exact ⟨ha, fun e => hne.1 (by simpa using e.symm)⟩
        · exact ⟨hb, fun e => hne.2 (by simpa using e.symm)⟩
      rw [this, Set.ncard_pair hab]
    rw [key S hS, key T hT]

/-- In a group of order at most five an irredundant generating set has the fewest elements. -/
lemma small_min {G : Type*} [Group G] [Finite G] (hG : Nat.card G ≤ 5) (S T : Set G)
    (hS : Irr S) (hT : Subgroup.closure T = ⊤) : S.ncard ≤ T.ncard := by
  obtain ⟨U, hUT, hU⟩ := Set.Finite.exists_le_minimal (s := {U : Set G | Subgroup.closure U = ⊤})
    (Set.toFinite _) hT
  have irr : Irr U := by
    refine ⟨hU.1, fun u hu h => ?_⟩
    exact (hU.2 h Set.sdiff_subset hu).2 rfl
  rw [small_irr hG S U hS irr]
  exact Set.ncard_le_ncard hUT (Set.toFinite _)

lemma small_cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G] (hG : Nat.card G ≤ 5)
    (h1 : 1 < Nat.card G) (S : Set G) (hS : Irr S) : S.ncard = 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have top : Subgroup.closure ({g} : Set G) = ⊤ := by
    rw [← Subgroup.zpowers_eq_closure, Subgroup.eq_top_iff']; exact hg
  have irr : Irr ({g} : Set G) := by
    refine ⟨top, fun s hs h => ?_⟩
    obtain rfl : s = g := hs
    rw [sdiff_self, Set.bot_eq_empty, Subgroup.closure_empty] at h
    have := congrArg (fun H : Subgroup G => Nat.card H) h
    simp at this
    omega
  rw [small_irr hG S _ hS irr, Set.ncard_singleton]

lemma four_group :
    let V := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
    (∀ x : V, Subgroup.zpowers x ≠ ⊤) ∧
    (∀ a b : V, a ≠ 1 → b ≠ 1 → a ≠ b → Subgroup.closure ({a, b} : Set V) = ⊤) ∧
    (∀ S : Set V, Irr S → S.ncard = 2) := by
  intro V
  have c4 : Nat.card V = 4 := by simp [V]
  have no : ∀ x : V, Subgroup.zpowers x ≠ ⊤ := by
    intro x h
    have hx : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one
      ((by decide : ∀ y : V, y ^ 2 = 1) x)
    have := Nat.le_of_dvd two_pos hx
    rw [← Nat.card_zpowers, h, Subgroup.card_top, c4] at this
    omega
  have two : ∀ a b : V, a ≠ 1 → b ≠ 1 → a ≠ b → Subgroup.closure ({a, b} : Set V) = ⊤ := by
    intro a b ha hb hab
    rw [Subgroup.eq_top_iff']
    intro x
    have ma : a ∈ Subgroup.closure ({a, b} : Set V) := Subgroup.subset_closure (by simp)
    have mb : b ∈ Subgroup.closure ({a, b} : Set V) := Subgroup.subset_closure (by simp)
    have key : ∀ a b : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
        (a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b) → ∀ x, x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by decide
    have : x = 1 ∨ x = a ∨ x = b ∨ x = a * b := key a b ⟨ha, hb, hab⟩ x
    rcases this with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact ma
    · exact mb
    · exact mul_mem ma mb
  refine ⟨no, two, fun S hS => ?_⟩
  let a : V := (Multiplicative.ofAdd 1, 1)
  let b : V := (1, Multiplicative.ofAdd 1)
  have ha : a ≠ 1 := by decide
  have hb : b ≠ 1 := by decide
  have hab : a ≠ b := by decide
  have irr : Irr ({a, b} : Set V) := by
    refine ⟨two a b ha hb hab, fun s hs h => ?_⟩
    have key : ∀ t : V, ({a, b} : Set V) \ {s} ⊆ {t} → False := by
      intro t hsub
      apply no t
      rw [Subgroup.zpowers_eq_closure]
      exact top_unique (h ▸ Subgroup.closure_mono hsub)
    rcases hs with rfl | rfl
    · exact key b (by rintro x ⟨rfl | rfl, hx⟩ <;> simp_all)
    · exact key a (by rintro x ⟨rfl | rfl, hx⟩ <;> simp_all)
  rw [small_irr (by rw [c4]; norm_num) S _ hS irr, Set.ncard_pair hab]

lemma int_top_of_one {H : AddSubgroup ℤ} (h : (1 : ℤ) ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have := H.zsmul_mem h x
  simpa using this

lemma airr_int_two_three : AIrr ({2, 3} : Set ℤ) := by
  refine ⟨int_top_of_one ?_, ?_⟩
  · have h2 : (2 : ℤ) ∈ AddSubgroup.closure ({2, 3} : Set ℤ) :=
      AddSubgroup.subset_closure (by simp)
    have h3 : (3 : ℤ) ∈ AddSubgroup.closure ({2, 3} : Set ℤ) :=
      AddSubgroup.subset_closure (by simp)
    exact sub_mem h3 h2
  · intro s hs htop
    have key : ∀ t : ℤ, ¬ t ∣ 1 → ({2, 3} : Set ℤ) \ {s} ⊆ {t} → False := by
      intro t ht hsub
      have h1 : (1 : ℤ) ∈ AddSubgroup.closure ({t} : Set ℤ) :=
        AddSubgroup.closure_mono hsub (htop ▸ AddSubgroup.mem_top _)
      obtain ⟨k, hk⟩ := AddSubgroup.mem_closure_singleton.1 h1
      exact ht ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
    rcases hs with rfl | rfl
    · exact key 3 (by omega) (by rintro x ⟨rfl | rfl, hx⟩ <;> simp_all)
    · exact key 2 (by omega) (by rintro x ⟨rfl | rfl, hx⟩ <;> simp_all)

lemma airr_int_one : AIrr ({1} : Set ℤ) := by
  refine ⟨int_top_of_one (AddSubgroup.subset_closure rfl), ?_⟩
  intro s hs htop
  obtain rfl : s = 1 := hs
  rw [sdiff_self, Set.bot_eq_empty, AddSubgroup.closure_empty] at htop
  have : (1 : ℤ) ∈ (⊥ : AddSubgroup ℤ) := htop ▸ AddSubgroup.mem_top _
  simp at this

lemma z6_top_of_one {H : AddSubgroup (ZMod 6)} (h : (1 : ZMod 6) ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have := H.nsmul_mem h x.val
  simpa using this

lemma z6_single (t : ZMod 6) (ht : ∀ k : Fin 6, (k : ℕ) • t ≠ 1) :
    AddSubgroup.closure ({t} : Set (ZMod 6)) ≠ ⊤ := by
  intro htop
  have h1 : (1 : ZMod 6) ∈ AddSubmonoid.closure ({t} : Set (ZMod 6)) := by
    rw [← AddSubgroup.closure_toAddSubmonoid_of_isOfFinAddOrder
      (fun x _ => isOfFinAddOrder_of_finite x), htop]
    trivial
  obtain ⟨n, hn⟩ := AddSubmonoid.mem_closure_singleton.1 h1
  apply ht ⟨n % 6, Nat.mod_lt _ (by norm_num)⟩
  have h6 : (6 : ℕ) • t = 0 := (by decide : ∀ u : ZMod 6, (6 : ℕ) • u = 0) t
  show (n % 6) • t = 1
  rw [← hn]
  conv_rhs => rw [← Nat.mod_add_div n 6, add_nsmul, mul_comm, mul_nsmul', h6, nsmul_zero,
    add_zero]

lemma airr_z6_two_three : AIrr ({2, 3} : Set (ZMod 6)) := by
  refine ⟨z6_top_of_one ?_, ?_⟩
  · have h2 : (2 : ZMod 6) ∈ AddSubgroup.closure ({2, 3} : Set (ZMod 6)) :=
      AddSubgroup.subset_closure (by simp)
    have h3 : (3 : ZMod 6) ∈ AddSubgroup.closure ({2, 3} : Set (ZMod 6)) :=
      AddSubgroup.subset_closure (by simp)
    have e : (3 : ZMod 6) - 2 = 1 := by decide
    exact e ▸ sub_mem h3 h2
  · intro s hs htop
    have key : ∀ t : ZMod 6, (∀ k : Fin 6, (k : ℕ) • t ≠ 1) →
        ({2, 3} : Set (ZMod 6)) \ {s} ⊆ {t} → False := by
      intro t ht hsub
      exact z6_single t ht (top_unique (htop ▸ AddSubgroup.closure_mono hsub))
    rcases hs with rfl | rfl
    · exact key 3 (by decide) (by rintro x ⟨rfl | rfl, hx⟩ <;> simp_all)
    · exact key 2 (by decide) (by rintro x ⟨rfl | rfl, hx⟩ <;> simp_all)

lemma airr_z6_one : AIrr ({1} : Set (ZMod 6)) := by
  refine ⟨z6_top_of_one (AddSubgroup.subset_closure rfl), ?_⟩
  intro s hs htop
  obtain rfl : s = 1 := hs
  rw [sdiff_self, Set.bot_eq_empty, AddSubgroup.closure_empty] at htop
  have : (1 : ZMod 6) ∈ (⊥ : AddSubgroup (ZMod 6)) := htop ▸ AddSubgroup.mem_top _
  rw [AddSubgroup.mem_bot] at this
  revert this; decide

lemma ncard23 : ({2, 3} : Set ℤ).ncard = 2 := Set.ncard_pair (by decide)

/-- `tech.check-well-definedness.false-irredundant-generating-sets.witness` -/
theorem irredundant_generating_sets :
    Module.finrank ℤ ℤ = 1 ∧ AIrr ({1} : Set ℤ) ∧ AIrr ({2, 3} : Set ℤ) ∧
    ({1} : Set ℤ).ncard = 1 ∧ ({2, 3} : Set ℤ).ncard = 2 ∧
    AIrr ({1} : Set (ZMod 6)) ∧ AIrr ({2, 3} : Set (ZMod 6)) ∧
    ({1} : Set (ZMod 6)).ncard = 1 ∧ ({2, 3} : Set (ZMod 6)).ncard = 2 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 5 → ∀ S T : Set G, Irr S → Irr T →
      S.ncard = T.ncard) ∧
    ((2 : ZMod 2) = 0 ∧ (3 : ZMod 2) = 1) ∧
    (¬ ∀ (A : Type) [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A] (S : Set A),
      AIrr S → S.ncard = Module.finrank ℤ A) ∧
    (¬ ∀ (A : Type) [AddCommGroup A] [AddGroup.FG A] (S T : Set A),
      AIrr S → AIrr T → S.ncard = T.ncard) := by
  refine ⟨Module.finrank_self ℤ, airr_int_one, airr_int_two_three, Set.ncard_singleton _,
    ncard23, airr_z6_one, airr_z6_two_three, Set.ncard_singleton _,
    Set.ncard_pair (by decide), fun G _ _ h S T hS hT => small_irr h S T hS hT,
    by decide, ?_, ?_⟩
  · intro h
    have := h ℤ {2, 3} airr_int_two_three
    rw [ncard23, Module.finrank_self] at this
    omega
  · intro h
    have := h ℤ {1} {2, 3} airr_int_one airr_int_two_three
    rw [ncard23, Set.ncard_singleton] at this
    omega

/-! ### Minimal generating sets of the cyclic group of order six -/

/-- `tech.choose-an-extremal-object.false-minimal-generating-set-is-smallest.witness` -/
theorem minimal_generating_set :
    let g : Multiplicative (ZMod 6) := Multiplicative.ofAdd 1
    Subgroup.zpowers g = ⊤ ∧ Irr ({g ^ 2, g ^ 3} : Set (Multiplicative (ZMod 6))) ∧
    g ^ 3 * (g ^ 2)⁻¹ = g ∧
    (Subgroup.zpowers (g ^ 2) : Set (Multiplicative (ZMod 6))) = {1, g ^ 2, g ^ 4} ∧
    (Subgroup.zpowers (g ^ 3) : Set (Multiplicative (ZMod 6))) = {1, g ^ 3} ∧
    Subgroup.zpowers (g ^ 2) ≠ ⊤ ∧ Subgroup.zpowers (g ^ 3) ≠ ⊤ ∧
    ({g ^ 2, g ^ 3} : Set (Multiplicative (ZMod 6))).ncard = 2 ∧
    ({g} : Set (Multiplicative (ZMod 6))).ncard = 1 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 5 → ∀ S T : Set G, Irr S →
      Subgroup.closure T = ⊤ → S.ncard ≤ T.ncard) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G], Nat.card G ≤ 5 → 1 < Nat.card G →
      ∀ S : Set G, Irr S → S.ncard = 1) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 1 → ∀ S : Set G, Irr S → S = ∅) ∧
    (let V := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
     (∀ x : V, Subgroup.zpowers x ≠ ⊤) ∧
     (∀ a b : V, a ≠ 1 → b ≠ 1 → a ≠ b → Subgroup.closure ({a, b} : Set V) = ⊤) ∧
     (∀ S : Set V, Irr S → S.ncard = 2)) ∧
    (∀ M : Subgroup (Multiplicative (ZMod 6)), IsCoatom M →
      M = Subgroup.zpowers (g ^ 2) ∨ M = Subgroup.zpowers (g ^ 3)) ∧
    IsCoatom (Subgroup.zpowers (g ^ 2)) ∧ IsCoatom (Subgroup.zpowers (g ^ 3)) ∧
    Subgroup.zpowers (g ^ 2) ⊓ Subgroup.zpowers (g ^ 3) = ⊥ ∧
    frattini (Multiplicative (ZMod 6)) = ⊥ ∧
    (∀ (K : Type*) [Field K] [Module K (ZMod 6)], False) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (S : Set G), Irr S →
      ∀ T : Set G, Subgroup.closure T = ⊤ → S.ncard ≤ T.ncard) := by
  intro g
  have hg : ∀ x : Multiplicative (ZMod 6), x ∈ Subgroup.zpowers g := by
    intro x
    refine Subgroup.mem_zpowers_iff.2 ⟨(x.toAdd.val : ℤ), ?_⟩
    rw [zpow_natCast]
    revert x; decide
  have htop : Subgroup.zpowers g = ⊤ := (Subgroup.eq_top_iff' _).2 hg
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by simp
  have o2 : orderOf (g ^ 2) = 3 := orderOf_eq_prime (by decide) (by decide)
  have o3 : orderOf (g ^ 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have c2 : Nat.card (Subgroup.zpowers (g ^ 2)) = 3 := by rw [Nat.card_zpowers, o2]
  have c3 : Nat.card (Subgroup.zpowers (g ^ 3)) = 2 := by rw [Nat.card_zpowers, o3]
  have n2 : Subgroup.zpowers (g ^ 2) ≠ ⊤ := by
    intro h; rw [h, Subgroup.card_top, hcard] at c2; omega
  have n3 : Subgroup.zpowers (g ^ 3) ≠ ⊤ := by
    intro h; rw [h, Subgroup.card_top, hcard] at c3; omega
  have e : g ^ 3 * (g ^ 2)⁻¹ = g := by decide
  have ne23 : g ^ 2 ≠ g ^ 3 := by decide
  have irr : Irr ({g ^ 2, g ^ 3} : Set (Multiplicative (ZMod 6))) := by
    refine ⟨?_, ?_⟩
    · rw [eq_top_iff, ← htop, Subgroup.zpowers_le]
      have h2 : g ^ 2 ∈ Subgroup.closure ({g ^ 2, g ^ 3} : Set (Multiplicative (ZMod 6))) :=
        Subgroup.subset_closure (by simp)
      have h3 : g ^ 3 ∈ Subgroup.closure ({g ^ 2, g ^ 3} : Set (Multiplicative (ZMod 6))) :=
        Subgroup.subset_closure (by simp)
      have := mul_mem h3 (inv_mem h2)
      rwa [e] at this
    · intro s hs h
      have key : ∀ t : Multiplicative (ZMod 6), Subgroup.zpowers t ≠ ⊤ →
          ({g ^ 2, g ^ 3} : Set (Multiplicative (ZMod 6))) \ {s} ⊆ {t} → False := by
        intro t ht hsub
        apply ht
        rw [Subgroup.zpowers_eq_closure]
        exact top_unique (h ▸ Subgroup.closure_mono hsub)
      rcases hs with rfl | rfl
      · exact key _ n3 (by rintro x ⟨rfl | rfl, hx⟩ <;> simp_all)
      · exact key _ n2 (by rintro x ⟨rfl | rfl, hx⟩ <;> simp_all)
  have co : ∀ (H : Subgroup (Multiplicative (ZMod 6))) (p q : ℕ), p.Prime → Nat.card H = q →
      q * p = 6 → H ≠ ⊤ → IsCoatom H := by
    intro H p q hp hq hpq hne
    refine ⟨hne, fun K hK => ?_⟩
    apply Subgroup.eq_top_of_card_eq
    have h1 := Subgroup.card_dvd_of_le hK.le
    have h2 := Subgroup.card_subgroup_dvd_card K
    have h3 : Nat.card K ≠ Nat.card H := fun h =>
      hK.ne (Subgroup.eq_of_le_of_card_ge hK.le h.le)
    rw [hcard] at h2 ⊢
    rw [hq] at h1 h3
    obtain ⟨m, hm⟩ := h1
    rw [hm, ← hpq] at h2
    have q0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hmp : m ∣ p := Nat.dvd_of_mul_dvd_mul_left q0 h2
    rcases (Nat.dvd_prime hp).1 hmp with rfl | rfl
    · omega
    · omega
  have co2 := co _ 2 3 Nat.prime_two c2 rfl n2
  have co3 := co _ 3 2 Nat.prime_three c3 rfl n3
  have inf : Subgroup.zpowers (g ^ 2) ⊓ Subgroup.zpowers (g ^ 3) = ⊥ := by
    rw [← Subgroup.card_eq_one]
    have a := Subgroup.card_dvd_of_le
      (inf_le_left : Subgroup.zpowers (g ^ 2) ⊓ Subgroup.zpowers (g ^ 3) ≤ _)
    have b := Subgroup.card_dvd_of_le
      (inf_le_right : Subgroup.zpowers (g ^ 2) ⊓ Subgroup.zpowers (g ^ 3) ≤ _)
    rw [c2] at a
    rw [c3] at b
    exact Nat.dvd_one.1 (Nat.dvd_gcd a b)
  have set2 : (Subgroup.zpowers (g ^ 2) : Set (Multiplicative (ZMod 6))) = {1, g ^ 2, g ^ 4} := by
    ext x
    rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, o2]
    simp [Finset.range_add_one, ← pow_mul, or_comm, or_assoc]
  have set3 : (Subgroup.zpowers (g ^ 3) : Set (Multiplicative (ZMod 6))) = {1, g ^ 3} := by
    ext x
    rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, o3]
    simp [Finset.range_add_one, or_comm]
  refine ⟨htop, irr, e, set2, set3, n2, n3, Set.ncard_pair ne23, Set.ncard_singleton _,
    fun G _ _ h S T hS hT => small_min h S T hS hT,
    fun G _ _ _ h h1 S hS => small_cyclic h h1 S hS, ?_, four_group, ?_, co2, co3, inf,
    ?_, ?_, ?_⟩
  · intro G _ h1 S hS
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h1).1
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    exact irr_one_notMem hS (Subsingleton.elim u 1 ▸ hu)
  · intro M hM
    have eq : ∀ Z : Subgroup (Multiplicative (ZMod 6)), Z ≠ ⊤ → M ≤ Z → M = Z := by
      intro Z hZ hle
      by_contra hne
      exact hZ (hM.2 Z (lt_of_le_of_ne hle hne))
    by_cases h2 : M ≤ Subgroup.zpowers (g ^ 2)
    · exact Or.inl (eq _ n2 h2)
    by_cases h3 : M ≤ Subgroup.zpowers (g ^ 3)
    · exact Or.inr (eq _ n3 h3)
    exfalso
    obtain ⟨x, hx, hx'⟩ := not_le_iff_exists_mem_notMem.1 h2
    obtain ⟨y, hy, hy'⟩ := not_le_iff_exists_mem_notMem.1 h3
    rw [← SetLike.mem_coe, set2] at hx'
    rw [← SetLike.mem_coe, set3] at hy'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx' hy'
    have key : ∀ x y : Multiplicative (ZMod 6), ¬(x = 1 ∨ x = g ^ 2 ∨ x = g ^ 4) →
        ¬(y = 1 ∨ y = g ^ 3) → ∃ i j : Fin 6, x ^ (i : ℕ) * y ^ (j : ℕ) = g := by
      show ∀ x y : Multiplicative (ZMod 6),
        ¬(x = 1 ∨ x = Multiplicative.ofAdd 1 ^ 2 ∨ x = Multiplicative.ofAdd 1 ^ 4) →
        ¬(y = 1 ∨ y = Multiplicative.ofAdd 1 ^ 3) →
        ∃ i j : Fin 6, x ^ (i : ℕ) * y ^ (j : ℕ) = Multiplicative.ofAdd 1
      decide
    obtain ⟨i, j, e⟩ := key x y hx' hy'
    apply hM.1
    rw [eq_top_iff, ← htop, Subgroup.zpowers_le, ← e]
    exact mul_mem (pow_mem hx _) (pow_mem hy _)
  · rw [eq_bot_iff, ← inf]
    exact le_inf (frattini_le_coatom co2) (frattini_le_coatom co3)
  · intro K _ _
    have h23 : (2 : K) • (3 : ZMod 6) = 0 := by
      rw [two_smul]; decide
    rcases smul_eq_zero.1 h23 with h | h
    · have : (2 : K) • (1 : ZMod 6) = 0 := by rw [h, zero_smul]
      rw [two_smul] at this
      revert this; decide
    · revert h; decide
  · intro h
    have := h (Multiplicative (ZMod 6)) {g ^ 2, g ^ 3} irr {g}
      (by rw [← Subgroup.zpowers_eq_closure, htop])
    rw [Set.ncard_pair ne23, Set.ncard_singleton] at this
    omega

/-! ### No maximal subgroup -/

lemma no_coatom_of_divisible {A : Type*} [AddCommGroup A]
    (hdiv : ∀ p : ℕ, p.Prime → ∀ x : A, ∃ y : A, p • y = x) (M : AddSubgroup A) :
    ¬ IsCoatom M := by
  intro hM
  have hs : IsSimpleAddGroup (A ⧸ M) := by
    have : IsSimpleOrder (AddSubgroup (A ⧸ M)) := by
      have h1 : IsSimpleOrder (Set.Ici M) := Set.isSimpleOrder_Ici_iff_isCoatom.2 hM
      exact (QuotientAddGroup.comapMk'OrderIso M).isSimpleOrder
    have : Nontrivial (A ⧸ M) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact bot_ne_top (α := AddSubgroup (A ⧸ M)) (Subsingleton.elim _ _)
    exact ⟨fun H _ => IsSimpleOrder.eq_bot_or_eq_top H⟩
  have hp := AddCommGroup.is_simple_iff_prime_card.1 hs
  have : Nontrivial (A ⧸ M) := hs.toNontrivial
  obtain ⟨z, hz⟩ := exists_ne (0 : A ⧸ M)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨y, hy⟩ := hdiv _ hp x
  apply hz
  rw [← hy, QuotientAddGroup.mk_nsmul]
  exact card_nsmul_eq_zero'

/-- The Prüfer 2-group, inside Q/Z. -/
def pruefer : AddSubgroup (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) where
  carrier := {x | ∃ k : ℕ, (2 ^ k) • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    rw [nsmul_add, pow_add]
    conv_lhs => arg 1; rw [mul_comm, mul_nsmul', hi, nsmul_zero]
    rw [mul_nsmul', hj, nsmul_zero, add_zero]
  neg_mem' := by
    rintro a ⟨i, hi⟩
    exact ⟨i, by rw [neg_nsmul, hi, neg_zero]⟩

lemma pruefer_nontrivial : Nontrivial pruefer := by
  have h2 : (2 : ℕ) • ((1/2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨1, by norm_num⟩
  refine ⟨⟨⟨((1/2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)), 1, by simpa using h2⟩, 0, ?_⟩⟩
  intro h
  have h' := congrArg Subtype.val h
  simp only [ZeroMemClass.coe_zero] at h'
  rw [QuotientAddGroup.eq_zero_iff] at h'
  obtain ⟨k, hk⟩ := h'
  change k • (1 : ℚ) = 1/2 at hk
  rw [zsmul_one] at hk
  have : (2 * k : ℤ) = 1 := by
    have : (2 * k : ℚ) = 1 := by rw [hk]; norm_num
    exact_mod_cast this
  omega

lemma pruefer_divisible (p : ℕ) (hp : p.Prime) (x : pruefer) : ∃ y : pruefer, p • y = x := by
  obtain ⟨x, k, hk⟩ := x
  by_cases h2 : p = 2
  · subst h2
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    have e : (2 : ℕ) • ((q/2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = (q : ℚ ⧸ _) := by
      rw [← QuotientAddGroup.mk_nsmul]
      congr 1
      rw [nsmul_eq_mul]; push_cast; ring
    refine ⟨⟨((q/2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)), k + 1, ?_⟩, ?_⟩
    · rw [pow_succ, mul_nsmul', e, hk]
    · exact Subtype.ext e
  · have hc : Nat.Coprime p (2 ^ k) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hp Nat.prime_two).2 h2)
    have hb := Nat.gcd_eq_gcd_ab p (2 ^ k)
    rw [hc.gcd_eq_one] at hb
    have hk' : ((2 ^ k : ℕ) : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hk
    refine ⟨Nat.gcdA p (2 ^ k) • ⟨x, k, hk⟩, ?_⟩
    apply Subtype.ext
    show p • (Nat.gcdA p (2 ^ k) • x) = x
    rw [← natCast_zsmul, smul_smul]
    have e : (p : ℤ) * Nat.gcdA p (2 ^ k) = 1 - Nat.gcdB p (2 ^ k) * ((2 ^ k : ℕ) : ℤ) := by
      rw [Nat.cast_one] at hb
      linear_combination -hb
    rw [e, sub_zsmul, one_zsmul, mul_zsmul, hk', zsmul_zero, neg_zero, add_zero]

/-- `tech.choose-an-extremal-object.false-every-group-has-a-maximal-subgroup.witness` -/
theorem no_maximal_subgroup :
    (∀ M : AddSubgroup ℚ, ¬ IsCoatom M) ∧
    (∀ (G : Type*) [Group G] [Finite G] [Nontrivial G], ∃ M : Subgroup G, IsCoatom M) ∧
    (Nontrivial pruefer ∧ ∀ M : AddSubgroup pruefer, ¬ IsCoatom M) ∧
    (∀ n : ℕ, 1 ≤ n → AddSubgroup.zmultiples (1 / (n.factorial : ℚ)) <
      AddSubgroup.zmultiples (1 / ((n+1).factorial : ℚ))) ∧
    (∀ n : ℕ, AddSubgroup.zmultiples (1 / (n.factorial : ℚ)) ≠ ⊤) ∧
    (∀ x : ℚ, x ∈ AddSubgroup.zmultiples (1 / (x.den.factorial : ℚ))) ∧
    (¬ ∀ (G : Type) [AddGroup G] [Nontrivial G], ∃ M : AddSubgroup G, IsCoatom M) := by
  have hQ : ∀ M : AddSubgroup ℚ, ¬ IsCoatom M := by
    intro M
    apply no_coatom_of_divisible
    intro p hp x
    refine ⟨x / p, ?_⟩
    have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [nsmul_eq_mul]; field_simp
  have mem : ∀ (a : ℚ) (b : ℕ), a ∈ AddSubgroup.zmultiples (1 / (b : ℚ)) →
      ∃ k : ℤ, (k : ℚ) = a * b ∨ b = 0 := by
    intro a b h
    obtain ⟨k, hk⟩ := h
    by_cases hb : b = 0
    · exact ⟨0, Or.inr hb⟩
    refine ⟨k, Or.inl ?_⟩
    have : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    rw [← hk]; simp; field_simp
  have notMem : ∀ b c : ℕ, 0 < b → b < c → (1 / (c : ℚ)) ∉ AddSubgroup.zmultiples (1 / (b : ℚ)) := by
    intro b c hb hbc h
    obtain ⟨k, hk | hk⟩ := mem _ _ h
    · have hc : (c : ℚ) ≠ 0 := by
        have : 0 < c := by omega
        exact_mod_cast this.ne'
      have : (k * c : ℤ) = b := by
        have : (k : ℚ) * c = b := by rw [hk]; field_simp
        exact_mod_cast this
      have hd : (c : ℤ) ∣ (b : ℤ) := ⟨k, by rw [← this, mul_comm]⟩
      have := Nat.le_of_dvd hb (Int.natCast_dvd_natCast.1 hd)
      omega
    · omega
  have mono : ∀ (a b : ℕ), 0 < a → 0 < b → a ∣ b →
      AddSubgroup.zmultiples (1 / (a : ℚ)) ≤ AddSubgroup.zmultiples (1 / (b : ℚ)) := by
    intro a b ha hb hab
    rw [AddSubgroup.zmultiples_le]
    obtain ⟨d, rfl⟩ := hab
    have hd : d ≠ 0 := by rintro rfl; simp at hb
    refine ⟨d, ?_⟩
    have : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    simp; field_simp
  refine ⟨hQ, ?_, ⟨pruefer_nontrivial, fun M => no_coatom_of_divisible pruefer_divisible M⟩,
    ?_, ?_, ?_, ?_⟩
  · intro G _ _ _
    rcases eq_top_or_exists_le_coatom (⊥ : Subgroup G) with h | ⟨M, hM, _⟩
    · exact absurd h bot_ne_top
    · exact ⟨M, hM⟩
  · intro n hn
    refine lt_of_le_of_ne (mono _ _ n.factorial_pos (n+1).factorial_pos (Nat.factorial_dvd_factorial (by omega)))
      fun h => ?_
    have hlt : n.factorial < (n+1).factorial := (Nat.factorial_lt (by omega)).2 (by omega)
    apply notMem _ _ n.factorial_pos hlt
    rw [h]; exact AddSubgroup.mem_zmultiples _
  · intro n h
    have hlt : n.factorial < n.factorial + 1 := by omega
    apply notMem _ _ n.factorial_pos hlt
    rw [h]; trivial
  · intro x
    have hd : x.den ∣ x.den.factorial := Nat.dvd_factorial x.den_pos le_rfl
    apply mono _ _ x.den_pos x.den.factorial_pos hd
    refine ⟨x.num, ?_⟩
    show x.num • (1 / (x.den : ℚ)) = x
    rw [zsmul_eq_mul, mul_one_div, Rat.num_div_den]
  · intro h
    obtain ⟨M, hM⟩ := h ℚ
    exact hQ M hM

/-! ### Largest order -/

open Equiv in
/-- `tech.choose-an-extremal-object.false-largest-order-is-exponent.witness` -/
theorem largest_order :
    ((∀ x : Perm (Fin 3), orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3) ∧
      (∃ x : Perm (Fin 3), orderOf x = 1) ∧ (∃ x : Perm (Fin 3), orderOf x = 2) ∧
      (∃ x : Perm (Fin 3), orderOf x = 3) ∧ ¬ (2 ∣ 3)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 →
      ∃ m : G, (∀ y : G, orderOf y ≤ orderOf m) ∧ ∀ x : G, orderOf x ∣ orderOf m) ∧
    Nat.card (Perm (Fin 3)) = 6 ∧
    ((∀ x : alternatingGroup (Fin 4), orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3) ∧
      (∃ x : alternatingGroup (Fin 4), orderOf x = 2) ∧
      (∃ x : alternatingGroup (Fin 4), orderOf x = 3)) ∧
    ((∀ x : Perm (Fin 4), orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 4) ∧
      (∃ x : Perm (Fin 4), orderOf x = 1) ∧ (∃ x : Perm (Fin 4), orderOf x = 2) ∧
      (∃ x : Perm (Fin 4), orderOf x = 3) ∧ (∃ x : Perm (Fin 4), orderOf x = 4) ∧ ¬ (3 ∣ 4)) ∧
    (let a : Perm (Fin 3) := swap 0 2 * swap 0 1
     let b : Perm (Fin 3) := swap 0 1
     a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 0 ∧ a ^ (2 ^ 0) * b ^ 1 = swap 0 2 ∧
       orderOf (a ^ (2 ^ 0) * b ^ 1) = 2 ∧ 2 ^ 1 * 3 = 6 ∧ a * b ≠ b * a) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (m : G), (∀ y : G, orderOf y ≤ orderOf m) →
      ∀ x : G, orderOf x ∣ orderOf m) := by
  have o1 : ∀ {G : Type} [Group G] (x : G), x = 1 → orderOf x = 1 := fun x h => by
    rw [h, orderOf_one]
  have o2 : ∀ {G : Type} [Group G] (x : G), x ^ 2 = 1 → x ≠ 1 → orderOf x = 2 :=
    fun x h h' => orderOf_eq_prime h h'
  have o3 : ∀ {G : Type} [Group G] (x : G), x ^ 3 = 1 → x ≠ 1 → orderOf x = 3 :=
    fun x h h' => orderOf_eq_prime h h'
  have s3 : ∀ x : Perm (Fin 3), orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 := by
    intro x
    have : x = 1 ∨ (x ^ 2 = 1 ∧ x ≠ 1) ∨ (x ^ 3 = 1 ∧ x ≠ 1) := by revert x; decide
    rcases this with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl (o1 x h)
    · exact Or.inr (Or.inl (o2 x h h'))
    · exact Or.inr (Or.inr (o3 x h h'))
  have s2 : orderOf (swap 0 1 : Perm (Fin 3)) = 2 := o2 _ (by decide) (by decide)
  have s3c : orderOf (swap 0 2 * swap 0 1 : Perm (Fin 3)) = 3 := o3 _ (by decide) (by decide)
  refine ⟨⟨s3, ⟨1, orderOf_one⟩, ⟨_, s2⟩, ⟨_, s3c⟩, by decide⟩, ?_, ?_, ⟨?_, ?_, ?_⟩,
    ⟨?_, ⟨1, orderOf_one⟩, ?_, ?_, ?_, by decide⟩, ?_, ?_⟩
  · intro G _ _ h
    have hpos : 0 < Nat.card G := Nat.card_pos
    have comm : ∀ a b : G, a * b = b * a := by
      have : Nat.card G = 1 ∨ Nat.card G = 4 ∨ (Nat.card G).Prime := by
        have : Nat.card G = 1 ∨ Nat.card G = 4 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨
            Nat.card G = 5 := by omega
        rcases this with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        all_goals exact Or.inr (Or.inr (by rw [h]; norm_num))
      rcases this with h1 | h4 | hp
      · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h1).1
        intro a b; exact Subsingleton.elim _ _
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [h4]; rfl)).1.1
      · have : Fact (Nat.card G).Prime := ⟨hp⟩
        have : IsCyclic G := isCyclic_of_prime_card rfl
        exact (IsCyclic.commGroup (α := G)).mul_comm
    let _ : CommGroup G := { ‹Group G› with mul_comm := comm }
    obtain ⟨m, hm⟩ := Monoid.exists_orderOf_eq_exponent
      (Monoid.ExponentExists.of_finite (G := G))
    refine ⟨m, fun y => ?_, fun x => hm ▸ Monoid.order_dvd_exponent x⟩
    exact Nat.le_of_dvd (orderOf_pos m) (hm ▸ Monoid.order_dvd_exponent y)
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  · intro x
    have : x = 1 ∨ (x ^ 2 = 1 ∧ x ≠ 1) ∨ (x ^ 3 = 1 ∧ x ≠ 1) := by revert x; decide
    rcases this with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl (o1 x h)
    · exact Or.inr (Or.inl (o2 x h h'))
    · exact Or.inr (Or.inr (o3 x h h'))
  · exact ⟨⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.2 (by decide)⟩, o2 _ (by decide) (by decide)⟩
  · exact ⟨⟨swap 0 2 * swap 0 1, Perm.mem_alternatingGroup.2 (by decide)⟩, o3 _ (by decide) (by decide)⟩
  · intro x
    have : x = 1 ∨ (x ^ 2 = 1 ∧ x ≠ 1) ∨ (x ^ 3 = 1 ∧ x ≠ 1) ∨ (x ^ 4 = 1 ∧ x ^ 2 ≠ 1) := by
      revert x; decide
    rcases this with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl (o1 x h)
    · exact Or.inr (Or.inl (o2 x h h'))
    · exact Or.inr (Or.inr (Or.inl (o3 x h h')))
    · exact Or.inr (Or.inr (Or.inr (orderOf_eq_prime_pow (p := 2) (n := 1) h' h)))
  · exact ⟨swap 0 1, o2 _ (by decide) (by decide)⟩
  · exact ⟨swap 0 2 * swap 0 1, o3 _ (by decide) (by decide)⟩
  · exact ⟨swap 0 3 * swap 0 2 * swap 0 1,
      orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)⟩
  · intro a b
    have e : a ^ (2 ^ 0) * b ^ 1 = swap 0 2 := by decide
    refine ⟨by decide, by decide, by decide, e, ?_, by decide, by decide⟩
    rw [e]; exact o2 _ (by decide) (by decide)
  · intro h
    have := h (Perm (Fin 3)) (swap 0 2 * swap 0 1) (fun y => by
      rw [s3c]; rcases s3 y with h | h | h <;> omega) (swap 0 1)
    rw [s2, s3c] at this
    omega

/-! ### Injective and surjective endomorphisms -/

/-- `tech.compare-sizes-to-force-equality.false-injective-endomorphism-is-onto.witness` -/
theorem injective_endomorphism :
    (Function.Injective (fun x : ℤ => 2 * x) ∧ (∀ x y : ℤ, 2 * (x + y) = 2 * x + 2 * y) ∧
      (∀ x : ℤ, 2 * x ≠ 1)) ∧
    (let f : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
        nsmulAddMonoidHom 2
     Function.Surjective f ∧
      (f.ker : Set (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) =
        {0, ((1/2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))} ∧
      ((1/2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ≠ 0 ∧ ¬ Function.Injective f) ∧
    (∀ (G : Type*) [Group G] [Finite G] (f : G →* G),
      (Function.Injective f → Function.Surjective f) ∧
      (Function.Surjective f → Function.Injective f)) ∧
    (¬ ∀ (G : Type) [AddGroup G] (f : G →+ G), Function.Injective f → Function.Surjective f) ∧
    (¬ ∀ (G : Type) [AddCommGroup G] (f : G →+ G), Function.Surjective f → Function.Injective f) := by
  have inj : Function.Injective (fun x : ℤ => 2 * x) := fun a b h => by
    simp only at h; omega
  have half0 : ((1/2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff]
    rintro ⟨k, hk⟩
    change k • (1 : ℚ) = 1/2 at hk
    rw [zsmul_one] at hk
    have : (2 * k : ℤ) = 1 := by
      have : (2 * k : ℚ) = 1 := by rw [hk]; norm_num
      exact_mod_cast this
    omega
  have surj : Function.Surjective (nsmulAddMonoidHom 2 :
      ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
    intro z
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨((q/2 : ℚ) : ℚ ⧸ _), ?_⟩
    rw [nsmulAddMonoidHom_apply, ← QuotientAddGroup.mk_nsmul]
    congr 1
    rw [nsmul_eq_mul]; push_cast; ring
  have two0 : (2 : ℕ) • ((1/2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨1, by norm_num⟩
  have ninj : ¬ Function.Injective (nsmulAddMonoidHom 2 :
      ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
    intro h
    apply half0
    apply h
    rw [nsmulAddMonoidHom_apply, nsmulAddMonoidHom_apply, two0, nsmul_zero]
  refine ⟨⟨inj, fun x y => by ring, fun x => by omega⟩, ⟨surj, ?_, half0, ninj⟩,
    fun G _ _ f => ⟨Finite.injective_iff_surjective.1, Finite.injective_iff_surjective.2⟩, ?_,
    fun h => ninj (h _ _ surj)⟩
  · ext z
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hz
      obtain ⟨k, hk⟩ := hz
      change k • (1 : ℚ) = _ at hk
      rw [zsmul_one, nsmul_eq_mul] at hk
      push_cast at hk
      rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
      · left
        rw [QuotientAddGroup.eq_zero_iff]
        refine ⟨j, ?_⟩
        show j • (1 : ℚ) = _
        rw [zsmul_one]
        have : (k : ℚ) = j + j := by exact_mod_cast hj
        linarith
      · right
        rw [QuotientAddGroup.eq_iff_sub_mem]
        refine ⟨j, ?_⟩
        show j • (1 : ℚ) = _
        rw [zsmul_one]
        have : (k : ℚ) = 2 * j + 1 := by exact_mod_cast hj
        linarith
    · rintro (rfl | rfl)
      · rw [nsmul_zero]
      · exact two0
  · intro h
    obtain ⟨x, hx⟩ := h ℤ (AddMonoidHom.mulLeft 2) inj 1
    simp at hx
    omega

/-! ### Orders multiply -/

open Pointwise

lemma inj_iff_inf {G : Type*} [Group G] (H K : Subgroup G) :
    Function.Injective (fun p : H × K => (p.1 : G) * p.2) ↔ H ⊓ K = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro x hx
    have := @h (⟨x, hx.1⟩, ⟨x⁻¹, inv_mem hx.2⟩) (1, 1) (by simp)
    have := congrArg (fun p : H × K => (p.1 : G)) this
    simpa using this
  · intro h
    exact Subgroup.mul_injective_of_disjoint (disjoint_iff.2 h)

lemma full_of_trivial_inter {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    (hc : Nat.card H * Nat.card K = Nat.card G) (hi : H ⊓ K = ⊥) :
    (H : Set G) * (K : Set G) = Set.univ := by
  have hinj := (inj_iff_inf H K).2 hi
  have hb := (Nat.bijective_iff_injective_and_card _).2 ⟨hinj, by rw [Nat.card_prod, hc]⟩
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨⟨h, k⟩, e⟩ := hb.2 x
  exact e ▸ Set.mul_mem_mul h.2 k.2

/-- `tech.compare-sizes-to-force-equality.false-orders-multiply-so-the-product-is-everything.witness` -/
theorem orders_multiply :
    (let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
     let H := Subgroup.zpowers g
     (H : Set (Multiplicative (ZMod 4))) = {1, g} ∧
       Nat.card H * Nat.card H = Nat.card (Multiplicative (ZMod 4)) ∧
       (H : Set (Multiplicative (ZMod 4))) * (H : Set _) = (H : Set _) ∧
       (H : Set (Multiplicative (ZMod 4))) * (H : Set _) ≠ Set.univ) ∧
    (let V := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
     let H : Subgroup V := Subgroup.zpowers (Multiplicative.ofAdd 1, 1)
     Nat.card V = 4 ∧ Nat.card H = 2 ∧ (H : Set V) * (H : Set V) ≠ Set.univ) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G),
      Nat.card H * Nat.card K = Nat.card G → H ⊓ K = ⊥ →
      (H : Set G) * (K : Set G) = Set.univ) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G),
      Nat.card H * Nat.card K = Nat.card G → (H : Set G) * (K : Set G) ≠ Set.univ →
      2 ≤ Nat.card (H ⊓ K : Subgroup G) ∧ 2 ≤ Nat.card H ∧ 2 ≤ Nat.card K ∧
        4 ≤ Nat.card G) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      Function.Injective (fun p : H × K => (p.1 : G) * p.2) ↔ H ⊓ K = ⊥) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G),
      Nat.card H * Nat.card K = Nat.card G → (H : Set G) * (K : Set G) = Set.univ) := by
  have self : ∀ (G : Type) [Group G] (H : Subgroup G), H ≠ ⊤ → (H : Set G) * (H : Set G) ≠ Set.univ := by
    intro G _ H h e
    rw [coe_mul_coe] at e
    exact h (SetLike.coe_injective e)
  have z4 : let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
     let H := Subgroup.zpowers g
     (H : Set (Multiplicative (ZMod 4))) = {1, g} ∧
       Nat.card H * Nat.card H = Nat.card (Multiplicative (ZMod 4)) ∧
       (H : Set (Multiplicative (ZMod 4))) * (H : Set _) = (H : Set _) ∧
       (H : Set (Multiplicative (ZMod 4))) * (H : Set _) ≠ Set.univ := by
    intro g H
    have o : orderOf g = 2 := orderOf_eq_prime (by decide) (by decide)
    have c : Nat.card H = 2 := by rw [Nat.card_zpowers, o]
    have c4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by simp
    refine ⟨?_, by rw [c, c4], coe_mul_coe H, self _ H ?_⟩
    · ext x
      rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, o]
      simp [Finset.range_add_one, or_comm]
    · intro h; rw [h, Subgroup.card_top, c4] at c; omega
  refine ⟨z4, ?_, fun G _ _ H K => full_of_trivial_inter H K, ?_, fun G _ H K => inj_iff_inf H K, ?_⟩
  · intro V H
    have o : orderOf ((Multiplicative.ofAdd 1, 1) : V) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have c : Nat.card H = 2 := by rw [Nat.card_zpowers, o]
    have c4 : Nat.card V = 4 := by simp [V]
    refine ⟨c4, c, self _ H ?_⟩
    intro h; rw [h, Subgroup.card_top, c4] at c; omega
  · intro G _ _ H K hc hne
    have hi : H ⊓ K ≠ ⊥ := fun h => hne (full_of_trivial_inter H K hc h)
    have h1 : 2 ≤ Nat.card (H ⊓ K : Subgroup G) :=
      (Subgroup.one_lt_card_iff_ne_bot _).2 hi
    have h2 := h1.trans (Subgroup.card_le_of_le (inf_le_left : H ⊓ K ≤ H))
    have h3 := h1.trans (Subgroup.card_le_of_le (inf_le_right : H ⊓ K ≤ K))
    exact ⟨h1, h2, h3, hc ▸ Nat.mul_le_mul h2 h3⟩
  · intro h
    obtain ⟨_, hc, _, hne⟩ := z4
    exact hne (h _ _ _ hc)

/-! ### Parity for 3-cycles -/

open Equiv Equiv.Perm

/-- Number of cycles, fixed points counted. -/
noncomputable def cyc {α : Type*} (σ : Perm α) : ℕ := Nat.card (Quotient (SameCycle.setoid σ))

lemma cyc_add {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    cyc σ + σ.cycleType.sum = Fintype.card α + σ.cycleType.card := by
  classical
  have key : cyc σ = σ.cycleType.card + (Fintype.card α - σ.cycleType.sum) := by
    have hfix : Fintype.card α - σ.cycleType.sum = Fintype.card {x : α // σ x = x} := by
      rw [sum_cycleType, Fintype.card_subtype]
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => σ x = x)
      have : σ.supportFinset = Finset.univ.filter (fun x => ¬ σ x = x) := by
        ext x; simp [mem_supportFinset_iff]
      rw [this]
      rw [Finset.card_univ] at h
      omega
    have hcard : σ.cycleType.card = Fintype.card σ.cycleFactorsFinset := by
      rw [cycleType_def, Multiset.card_map, Fintype.card_coe]; rfl
    rw [hfix, hcard, ← Fintype.card_sum]
    unfold cyc
    rw [← Nat.card_eq_fintype_card]
    have mem : ∀ x : α, σ x ≠ x → σ.cycleOf x ∈ σ.cycleFactorsFinset := fun x hx =>
      cycleOf_mem_cycleFactorsFinset_iff.2 (mem_supportFinset_iff.2 hx)
    have fx : ∀ x y : α, SameCycle σ x y → (σ x = x ↔ σ y = y) := by
      intro x y h
      constructor
      · intro hx; rw [← h.eq_of_left hx]; exact hx
      · intro hy; rw [h.eq_of_right hy]; exact hy
    let f : Quotient (SameCycle.setoid σ) → σ.cycleFactorsFinset ⊕ {x : α // σ x = x} :=
      Quotient.lift (fun x => if hx : σ x = x then Sum.inr ⟨x, hx⟩ else
        Sum.inl ⟨σ.cycleOf x, mem x hx⟩) (by
        intro a b h
        replace h : SameCycle σ a b := h
        by_cases ha : σ a = a
        · have hb := (fx a b h).1 ha
          simp only [dif_pos ha, dif_pos hb]
          congr 2
          exact h.eq_of_left ha
        · have hb : ¬ σ b = b := fun hb => ha ((fx a b h).2 hb)
          simp only [dif_neg ha, dif_neg hb]
          congr 2
          exact h.cycleOf_eq)
    apply Nat.card_eq_of_bijective f
    constructor
    · rintro ⟨a⟩ ⟨b⟩ h
      apply Quotient.sound
      change SameCycle σ a b
      change (if hx : σ a = a then _ else _) = (if hx : σ b = b then _ else _) at h
      split_ifs at h with ha hb hb
      · have e : a = b := by simpa using h
        exact e ▸ SameCycle.refl _ _
      · have e : σ.cycleOf a = σ.cycleOf b := by simpa using h
        have : b ∈ (σ.cycleOf a).supportFinset := by
          rw [e, mem_supportFinset_cycleOf_iff]
          exact ⟨SameCycle.refl _ _, mem_supportFinset_iff.2 hb⟩
        exact (mem_supportFinset_cycleOf_iff.1 this).1
    · rintro (⟨c, hc⟩ | ⟨x, hx⟩)
      · have hc' := mem_cycleFactorsFinset_iff.1 hc
        obtain ⟨x, hx, _⟩ := hc'.1
        have hxs : x ∈ c.supportFinset := mem_supportFinset_iff.2 hx
        have hσ : σ x ≠ x := by rw [← hc'.2 x hxs]; exact hx
        refine ⟨Quotient.mk _ x, ?_⟩
        change (if h : σ x = x then _ else _) = _
        rw [dif_neg hσ]
        congr 1
        exact Subtype.ext (cycle_is_cycleOf hxs hc).symm
      · refine ⟨Quotient.mk _ x, ?_⟩
        change (if h : σ x = x then _ else _) = _
        rw [dif_pos hx]
  have hle : σ.cycleType.sum ≤ Fintype.card α := by
    rw [sum_cycleType]; exact Finset.card_le_univ _
  omega

lemma cyc_parity {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Perm α) (hτ : sign τ = 1) :
    cyc (σ * τ) % 2 = cyc σ % 2 := by
  have h : ∀ π : Perm α, sign π = (-1 : ℤˣ) ^ (Fintype.card α + cyc π) := by
    intro π
    rw [sign_of_cycleType]
    have := cyc_add π
    have e : π.cycleType.sum + π.cycleType.card + 2 * Fintype.card α
        = Fintype.card α + cyc π + 2 * π.cycleType.sum := by omega
    have := congrArg (fun n => (-1 : ℤˣ) ^ n) e
    simpa [pow_add, pow_mul] using this
  have e : sign (σ * τ) = sign σ := by rw [map_mul, hτ, mul_one]
  rw [h, h, pow_add, pow_add] at e
  have e' := mul_left_cancel e
  have m : ∀ n : ℕ, (-1 : ℤˣ) ^ n = (-1) ^ (n % 2) := fun n => by
    conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
    simp
  rw [m, m (cyc σ)] at e'
  have a := Nat.mod_lt (cyc (σ * τ)) two_pos
  have b := Nat.mod_lt (cyc σ) two_pos
  interval_cases h1 : cyc (σ * τ) % 2 <;> interval_cases h2 : cyc σ % 2 <;>
    first | rfl | exact absurd e' (by decide)

lemma pow_agree {α : Type*} (σ τ : Perm α) (A : Set α) (hA : ∀ x ∉ A, τ x = x) (x : α) :
    ∀ n : ℕ, (∀ i < n, ((σ * τ) ^ i) x ∉ A) → ((σ * τ) ^ n) x = (σ ^ n) x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hi
    have hn' := hi n (Nat.lt_succ_self _)
    have e := ih (fun i h => hi i (h.trans (Nat.lt_succ_self _)))
    rw [pow_succ', pow_succ' σ, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, hA _ hn', e]

/-- Multiplying by a permutation moving at most `n+1` points adds at most `n` cycles. -/
lemma cyc_le {α : Type*} [Finite α] (σ τ : Perm α) (A : Set α) (hA : ∀ x ∉ A, τ x = x)
    (hne : A.Nonempty) : cyc (σ * τ) + 1 ≤ cyc σ + A.ncard := by
  classical
  obtain ⟨a0, ha0⟩ := hne
  have agree : ∀ x, (∀ a ∈ A, ¬ SameCycle σ x a) → ∀ y, SameCycle σ x y →
      SameCycle (σ * τ) x y := by
    intro x hx y hy
    obtain ⟨n, hn⟩ := hy.exists_nat_pow_eq
    have : ∀ n : ℕ, ((σ * τ) ^ n) x = (σ ^ n) x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, Perm.mul_apply]
        rw [hA]
        intro hmem
        exact hx _ hmem (sameCycle_pow_right.2 (SameCycle.refl _ _))
    exact ⟨n, by rw [zpow_natCast, this, hn]⟩
  let Q := Quotient (SameCycle.setoid σ)
  let Q' := Quotient (SameCycle.setoid (σ * τ))
  let m : α → Q := Quotient.mk (SameCycle.setoid σ)
  let m' : α → Q' := Quotient.mk (SameCycle.setoid (σ * τ))
  let B : Set Q := m '' A
  let g : Q → Q' := fun q => m' q.out
  have cover : (Set.univ : Set Q') ⊆ g '' Bᶜ ∪ m' '' A := by
    rintro q' -
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q'
    by_cases h : ∃ a ∈ A, SameCycle (σ * τ) x a
    · obtain ⟨a, ha, hs⟩ := h
      exact Or.inr ⟨a, ha, (Quotient.sound hs).symm⟩
    · refine Or.inl ⟨m x, ?_, ?_⟩
      · rintro ⟨a, ha, e⟩
        have hs : SameCycle σ x a := (Quotient.exact e).symm
        -- a point of A on the old cycle of x gives one on the new cycle
        have : ∃ a ∈ A, SameCycle (σ * τ) x a := by
          obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
          by_contra hc
          have all : ∀ i, ((σ * τ) ^ i) x ∉ A := fun i hi =>
            hc ⟨_, hi, sameCycle_pow_right.2 (SameCycle.refl _ _)⟩
          apply all n
          rw [pow_agree σ τ A hA x n (fun i _ => all i), hn]
          exact ha
        exact h this
      · have hq : SameCycle σ x (m x).out := (Quotient.mk_out (s := SameCycle.setoid σ) x).symm
        have : ∀ a ∈ A, ¬ SameCycle σ x a := by
          intro a ha hs
          obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
          apply h
          by_contra hc
          have all : ∀ i, ((σ * τ) ^ i) x ∉ A := fun i hi =>
            hc ⟨_, hi, sameCycle_pow_right.2 (SameCycle.refl _ _)⟩
          apply all n
          rw [pow_agree σ τ A hA x n (fun i _ => all i), hn]
          exact ha
        exact (Quotient.sound (agree x this _ hq)).symm
  have h1 := Set.ncard_le_ncard cover (Set.toFinite _)
  rw [Set.ncard_univ] at h1
  have h2 := h1.trans (Set.ncard_union_le _ _)
  have h3 := Set.ncard_image_le (f := g) (s := Bᶜ) (Set.toFinite _)
  have h4 := Set.ncard_image_le (f := m') (s := A) (Set.toFinite _)
  have h5 := Set.ncard_add_ncard_compl B (Set.toFinite _) (Set.toFinite _)
  have h6 : 0 < B.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨m a0, a0, ha0, rfl⟩
  change cyc (σ * τ) ≤ _ at h2
  change _ = cyc σ at h5
  omega

lemma cyc_three {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Perm α) (hτ : τ.IsThreeCycle) :
    cyc (σ * τ) + 2 = cyc σ ∨ cyc (σ * τ) = cyc σ ∨ cyc (σ * τ) = cyc σ + 2 := by
  have h3 : τ.supportFinset.card = 3 := hτ.card_supportFinset
  have ne : (τ.supportFinset : Set α).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos]; omega
  have hA : ∀ x ∉ (τ.supportFinset : Set α), τ x = x := fun x hx => by
    simpa [mem_supportFinset_iff] using hx
  have hA' : ∀ x ∉ (τ.supportFinset : Set α), τ⁻¹ x = x := fun x hx => by
    rw [Perm.inv_eq_iff_eq]; exact (hA x hx).symm
  have u := cyc_le σ τ _ hA ne
  have l := cyc_le (σ * τ) τ⁻¹ _ hA' ne
  rw [mul_inv_cancel_right] at l
  rw [Set.ncard_coe_finset, h3] at u l
  have p := cyc_parity σ τ hτ.sign
  omega

/-- `tech.check-well-definedness.false-parity-for-conjugate-generators.witness` -/
theorem parity_three_cycles :
    (let a : Perm (Fin 3) := swap 0 2 * swap 0 1
     let b : Perm (Fin 3) := swap 0 1 * swap 0 2
     a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 0 ∧ b 0 = 2 ∧ b 2 = 1 ∧ b 1 = 0 ∧ b ^ 2 = a ∧
       a.IsThreeCycle ∧ b.IsThreeCycle ∧ a ^ 3 = 1) ∧
    (Subgroup.closure {σ : Perm (Fin 3) | σ.IsThreeCycle} = alternatingGroup (Fin 3) ∧
      Nat.card (alternatingGroup (Fin 3)) = 3) ∧
    (∀ n < 3, ∀ σ : Perm (Fin n), ¬ σ.IsThreeCycle) ∧
    (∀ x y : alternatingGroup (Fin 3), x * y = y * x) ∧
    (∃ x y : alternatingGroup (Fin 3), (x : Perm (Fin 3)).IsThreeCycle ∧
      (y : Perm (Fin 3)).IsThreeCycle ∧ ¬ IsConj x y) ∧
    (Nat.card {x : alternatingGroup (Fin 4) // (x : Perm (Fin 4)).IsThreeCycle} = 8 ∧
      ∃ x y : alternatingGroup (Fin 4), (x : Perm (Fin 4)).IsThreeCycle ∧
        (y : Perm (Fin 4)).IsThreeCycle ∧ ¬ IsConj x y ∧
        ∀ z : alternatingGroup (Fin 4), (z : Perm (Fin 4)).IsThreeCycle →
          IsConj x z ∨ IsConj y z) ∧
    (∀ n, 3 ≤ n → ∃ a b : Perm (Fin n), a.IsThreeCycle ∧ b.IsThreeCycle ∧ b ^ 2 = a ∧
      a ^ 3 = 1 ∧ sign a = 1) ∧
    (∀ n, 5 ≤ n → ∀ x y : alternatingGroup (Fin n), (x : Perm (Fin n)).IsThreeCycle →
      (y : Perm (Fin n)).IsThreeCycle → IsConj x y) ∧
    (∀ n (σ τ : Perm (Fin n)), τ.IsThreeCycle →
      cyc (σ * τ) + 2 = cyc σ ∨ cyc (σ * τ) = cyc σ ∨ cyc (σ * τ) = cyc σ + 2) ∧
    (∀ (G : Type*) [Group G] (S : Set G),
      (∀ v w : List (G × Bool), (∀ l ∈ v, l.1 ∈ S) → (∀ l ∈ w, l.1 ∈ S) →
        (v.map fun l => bif l.2 then l.1 else l.1⁻¹).prod =
          (w.map fun l => bif l.2 then l.1 else l.1⁻¹).prod →
        v.length % 2 = w.length % 2) ↔
      (∀ v : List (G × Bool), (∀ l ∈ v, l.1 ∈ S) →
        (v.map fun l => bif l.2 then l.1 else l.1⁻¹).prod = 1 → Even v.length)) ∧
    (∀ n, 3 ≤ n → ¬ ∃ f : alternatingGroup (Fin n) →* ℤˣ,
      ∀ x : alternatingGroup (Fin n), (x : Perm (Fin n)).IsThreeCycle → f x = -1) ∧
    (∀ n, 3 ≤ n → ¬ ∀ v w : List (Perm (Fin n)), (∀ x ∈ v, x.IsThreeCycle) →
      (∀ x ∈ w, x.IsThreeCycle) → v.prod = w.prod → v.length % 2 = w.length % 2) := by
  have gen : ∀ n, 3 ≤ n → ∃ a b : Perm (Fin n), a.IsThreeCycle ∧ b.IsThreeCycle ∧ b ^ 2 = a ∧
      a ^ 3 = 1 ∧ sign a = 1 := by
    intro n hn
    let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨1, by omega⟩
    let z : Fin n := ⟨2, by omega⟩
    have xy : x ≠ y := by simp [x, y, Fin.ext_iff]
    have xz : x ≠ z := by simp [x, z, Fin.ext_iff]
    have yz : y ≠ z := by simp [y, z, Fin.ext_iff]
    have ha : (swap x z * swap x y).IsThreeCycle := isThreeCycle_swap_mul_swap_same xz xy yz.symm
    have h3 : (swap x z * swap x y) ^ 3 = 1 := by
      rw [← ha.orderOf]; exact pow_orderOf_eq_one _
    refine ⟨_, (swap x z * swap x y)⁻¹, ha, ha.inv, ?_, h3, ha.sign⟩
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ]
    exact h3
  have concrete : (swap 0 2 * swap 0 1 : Perm (Fin 3)).IsThreeCycle ∧
      (swap 0 1 * swap 0 2 : Perm (Fin 3)).IsThreeCycle :=
    ⟨isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide),
      isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)⟩
  have comm3 : ∀ x y : alternatingGroup (Fin 3), x * y = y * x := by decide
  have refut : ∀ n, 3 ≤ n → ¬ ∀ v w : List (Perm (Fin n)), (∀ x ∈ v, x.IsThreeCycle) →
      (∀ x ∈ w, x.IsThreeCycle) → v.prod = w.prod → v.length % 2 = w.length % 2 := by
    intro n hn h
    obtain ⟨a, b, ha, hb, e, _, _⟩ := gen n hn
    have := h [a] [b, b] (by simpa using ha) (by simpa using hb) (by simp [← e, sq])
    simp at this
  refine ⟨?_, ⟨closure_three_cycles_eq_alternating, ?_⟩, ?_, comm3, ?_, ⟨?_, ?_⟩, gen, ?_,
    fun n σ τ h => cyc_three σ τ h, ?_, ?_, refut⟩
  · intro a b
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      concrete.1, concrete.2, by decide⟩
  · have h := two_mul_nat_card_alternatingGroup (α := Fin 3)
    rw [Nat.card_eq_fintype_card (α := Perm (Fin 3)), Fintype.card_perm, Fintype.card_fin] at h
    have : Nat.factorial 3 = 6 := rfl
    omega
  · intro n hn σ h
    have := h.card_supportFinset
    have := Finset.card_le_univ σ.supportFinset
    rw [Fintype.card_fin] at this
    omega
  · refine ⟨⟨_, concrete.1.mem_alternatingGroup⟩, ⟨_, concrete.2.mem_alternatingGroup⟩,
      concrete.1, concrete.2, ?_⟩
    intro h
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    rw [comm3 c, mul_inv_cancel_right] at hc
    have : (swap 0 2 * swap 0 1 : Perm (Fin 3)) = swap 0 1 * swap 0 2 := congrArg Subtype.val hc
    exact absurd this (by decide)
  · have e : ∀ x : alternatingGroup (Fin 4), (x : Perm (Fin 4)).IsThreeCycle ↔
        ((x : Perm (Fin 4)) ^ 3 = 1 ∧ (x : Perm (Fin 4)) ≠ 1) := by
      intro x
      constructor
      · intro h
        refine ⟨by rw [← h.orderOf]; exact pow_orderOf_eq_one _, fun h1 => ?_⟩
        have := h.orderOf
        rw [h1, orderOf_one] at this
        omega
      · rintro ⟨h3, h1⟩
        rw [← card_supportFinset_eq_three_iff]
        revert h3 h1
        have : ∀ p : Perm (Fin 4), p ^ 3 = 1 → p ≠ 1 → p.supportFinset.card = 3 := by decide
        exact this _
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide
  · have t1 : (swap 0 2 * swap 0 1 : Perm (Fin 4)).IsThreeCycle :=
      isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
    have t2 : (swap 0 1 * swap 0 2 : Perm (Fin 4)).IsThreeCycle :=
      isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
    refine ⟨⟨_, t1.mem_alternatingGroup⟩, ⟨_, t2.mem_alternatingGroup⟩, t1, t2, ?_, ?_⟩
    · rw [isConj_iff]
      rintro ⟨c, hc⟩
      have : (c : Perm (Fin 4)) * (swap 0 2 * swap 0 1) * (c : Perm (Fin 4))⁻¹
          = swap 0 1 * swap 0 2 := congrArg Subtype.val hc
      revert this
      clear hc
      revert c
      decide
    · intro z hz
      have h3 : (z : Perm (Fin 4)) ^ 3 = 1 := by rw [← hz.orderOf]; exact pow_orderOf_eq_one _
      have h1 : (z : Perm (Fin 4)) ≠ 1 := fun h => by
        have := hz.orderOf
        rw [h, orderOf_one] at this
        omega
      have key : ∀ z : alternatingGroup (Fin 4), (z : Perm (Fin 4)) ^ 3 = 1 →
          (z : Perm (Fin 4)) ≠ 1 →
          (∃ c : alternatingGroup (Fin 4), (c : Perm (Fin 4)) * (swap 0 2 * swap 0 1) * (c : Perm (Fin 4))⁻¹ = (z : Perm (Fin 4))) ∨
          (∃ c : alternatingGroup (Fin 4), (c : Perm (Fin 4)) * (swap 0 1 * swap 0 2) * (c : Perm (Fin 4))⁻¹ = (z : Perm (Fin 4))) := by
        decide
      rcases key z h3 h1 with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact Or.inl (isConj_iff.2 ⟨c, Subtype.ext hc⟩)
      · exact Or.inr (isConj_iff.2 ⟨c, Subtype.ext hc⟩)
  · intro n hn x y hx hy
    exact alternatingGroup.isThreeCycle_isConj (by simpa using hn) hx hy
  · intro G _ S
    constructor
    · intro h v hv e
      have := h v [] hv (by simp) (by simpa using e)
      exact Nat.even_iff.2 this
    · intro h v w hv hw e
      have key := h (v ++ (w.reverse.map fun l => (l.1, !l.2))) (by
        intro l hl
        rcases List.mem_append.1 hl with hl | hl
        · exact hv l hl
        · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
          exact hw l' (List.mem_reverse.1 hl')) (by
        have inv : ∀ w : List (G × Bool),
            ((w.reverse.map fun l => (l.1, !l.2)).map fun l => bif l.2 then l.1 else l.1⁻¹).prod
              = ((w.map fun l => bif l.2 then l.1 else l.1⁻¹).prod)⁻¹ := by
          intro w
          induction w with
          | nil => simp
          | cons a t ih =>
            simp only [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_cons,
              List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
            congr 1
            cases a.2 <;> simp
        rw [List.map_append, List.prod_append, inv, e, mul_inv_cancel])
      rw [List.length_append, List.length_map, List.length_reverse, Nat.even_iff] at key
      omega
  · rintro n hn ⟨f, hf⟩
    obtain ⟨a, b, ha, hb, e, _, _⟩ := gen n hn
    have h1 := hf ⟨a, ha.mem_alternatingGroup⟩ ha
    have h2 := hf ⟨b, hb.mem_alternatingGroup⟩ hb
    have : (⟨a, ha.mem_alternatingGroup⟩ : alternatingGroup (Fin n)) =
        ⟨b, hb.mem_alternatingGroup⟩ ^ 2 := Subtype.ext e.symm
    rw [this, map_pow, h2] at h1
    exact absurd h1 (by decide)

end Arche.Lessons.Sol.L8.B37
