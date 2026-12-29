import Mathlib
import Arche.Lessons.Astra.ZooA5AndS52.Five
import Arche.Lessons.Astra.ZooA5AndS51.Missing
import Arche.Lessons.Foundations.MixedSheet

/-!
Certificates for seven solutions and witnesses: subgroup orders of S5, subgroups of F20, sharp
transitivity of the affine group on pairs, two double coset computations, and two arguments about
sections of surjective homomorphisms.
-/

namespace Arche.Lessons.Sol.L8.B86

open Equiv Equiv.Perm Subgroup

/-! ### Sections and complements -/

lemma section_of_small {G Q : Type*} [Group G] [Group Q] [Finite G] (π : G →* Q) (H : Subgroup G)
    (hs : ∀ q, ∃ h ∈ H, π h = q) (hc : Nat.card H ≤ Nat.card Q) :
    ∃ s : Q →* G, ∀ q, π (s q) = q := by
  have hsur : Function.Surjective (π.comp H.subtype) := fun q => by
    obtain ⟨h, hh, e⟩ := hs q
    exact ⟨⟨h, hh⟩, e⟩
  have : Finite Q := Finite.of_surjective _ hsur
  have hb : Function.Bijective (π.comp H.subtype) :=
    (Nat.bijective_iff_surjective_and_card _).2
      ⟨hsur, le_antisymm hc (Nat.card_le_card_of_surjective _ hsur)⟩
  let e := MulEquiv.ofBijective _ hb
  exact ⟨H.subtype.comp e.symm.toMonoidHom, fun q => e.apply_symm_apply q⟩

lemma section_of_complement {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
    (hπ : Function.Surjective π) (H : Subgroup G) (hc : IsComplement' π.ker H) :
    ∃ s : Q →* G, ∀ q, π (s q) = q := by
  have hb : Function.Bijective (π.comp H.subtype) := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro h hh
      have : (h : G) ∈ π.ker ⊓ H := ⟨hh, h.2⟩
      rw [hc.disjoint.eq_bot] at this
      exact Subtype.ext this
    · intro q
      obtain ⟨g, rfl⟩ := hπ q
      obtain ⟨⟨⟨n, hn⟩, h⟩, e⟩ := hc.surjective g
      refine ⟨h, ?_⟩
      have hn' : π n = 1 := hn
      have e' : n * (h : G) = g := e
      change π h = π g
      rw [← e', map_mul, hn', one_mul]
  let e := MulEquiv.ofBijective _ hb
  exact ⟨H.subtype.comp e.symm.toMonoidHom, fun q => e.apply_symm_apply q⟩

lemma complement_of_section {G Q : Type*} [Group G] [Group Q] (π : G →* Q) (s : Q →* G)
    (hs : ∀ q, π (s q) = q) : IsComplement' π.ker s.range := by
  apply isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hx, q, rfl⟩
    have h1 : π (s q) = 1 := hx
    rw [hs] at h1
    simp [h1]
  · apply Set.eq_univ_of_forall
    intro g
    refine ⟨g * (s (π g))⁻¹, ?_, s (π g), ⟨_, rfl⟩, by simp⟩
    change π (g * (s (π g))⁻¹) = 1
    rw [map_mul, map_inv, hs, mul_inv_cancel]

lemma section_of_cyclic {G Q : Type*} [Group G] [Group Q] (π : G →* Q) (c : Q)
    (hc : ∀ q, q ∈ zpowers c) (g : G) (hg : π g = c) (ho : orderOf g = orderOf c) :
    ∃ s : Q →* G, ∀ q, π (s q) = q := by
  refine ⟨monoidHomOfForallMemZpowers hc (g' := g) (by rw [ho]), fun q => ?_⟩
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 (hc q)
  rw [map_zpow, monoidHomOfForallMemZpowers_apply_gen, map_zpow, hg]

/-! ### Groups of order at most seven -/

lemma small_split {G Q : Type*} [Group G] [Group Q] [Finite G] (h7 : Nat.card G ≤ 7)
    (π : G →* Q) (hπ : Function.Surjective π) (S : Set Q) (hS : closure S = ⊤)
    (hl : ∀ x ∈ S, ∃ g, π g = x ∧ orderOf g = orderOf x) :
    ∃ s : Q →* G, ∀ q, π (s q) = q := by
  by_cases hco : Nat.Coprime (Nat.card π.ker) π.ker.index
  · obtain ⟨H, hH⟩ := exists_right_complement'_of_coprime hco
    exact section_of_complement π hπ H hH
  have hQ : π.ker.index = Nat.card Q := by
    rw [index_ker, MonoidHom.range_eq_top.2 hπ, card_top]
  have hmul := π.ker.card_mul_index
  have : Finite Q := Finite.of_surjective π hπ
  have h1 : 0 < Nat.card π.ker := Nat.card_pos
  have h2 : 0 < Nat.card Q := Nat.card_pos
  rw [hQ] at hco hmul
  have h3 : Nat.card π.ker ≤ 7 := le_trans (Nat.le_of_dvd Nat.card_pos (card_subgroup_dvd_card _)) h7
  have h4 : Nat.card Q ≤ 7 := le_trans (Nat.card_le_card_of_surjective π hπ) h7
  have h22 : Nat.card π.ker = 2 ∧ Nat.card Q = 2 := by
    have h5 : Nat.card π.ker * Nat.card Q ≤ 7 := hmul ▸ h7
    revert hco h5
    generalize Nat.card π.ker = a at h1 h3 ⊢
    generalize Nat.card Q = b at h2 h4 ⊢
    intro hco h5
    interval_cases a <;> interval_cases b <;> first | omega | exact absurd (by decide) hco
  obtain ⟨x, hxS, hx1⟩ : ∃ x ∈ S, x ≠ 1 := by
    by_contra h
    push Not at h
    have : closure S = ⊥ := closure_eq_bot_iff.2 fun y hy => h y hy
    rw [hS] at this
    have : Nat.card (⊤ : Subgroup Q) = 1 := by rw [this, card_bot]
    rw [card_top, h22.2] at this
    omega
  obtain ⟨g, hg, ho⟩ := hl x hxS
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hx2 : orderOf x = 2 := orderOf_eq_prime (h22.2 ▸ pow_card_eq_one') hx1
  apply section_of_small π (zpowers g)
  · intro q
    have : zpowers x = ⊤ :=
      eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hx2, h22.2])
    obtain ⟨n, hn⟩ := mem_zpowers_iff.1 (this ▸ mem_top q : q ∈ zpowers x)
    exact ⟨g ^ n, zpow_mem (mem_zpowers g) n, by rw [map_zpow, hg, hn]⟩
  · rw [Nat.card_zpowers, ho, hx2, h22.2]

lemma small_no_complement {G : Type*} [Group G] [Finite G] (h7 : Nat.card G ≤ 7)
    (N : Subgroup G) [N.Normal] (hN : ∀ H : Subgroup G, ¬ IsComplement' N H) :
    IsCyclic G ∧ Nat.card G = 4 ∧ Nat.card N = 2 := by
  by_cases hco : Nat.Coprime (Nat.card N) N.index
  · obtain ⟨H, hH⟩ := exists_right_complement'_of_coprime hco
    exact absurd hH (hN H)
  have hmul := N.card_mul_index
  have h1 : 0 < Nat.card N := Nat.card_pos
  have h2 : 0 < N.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
  have h3 : Nat.card N ≤ 7 := le_trans (Nat.le_of_dvd Nat.card_pos (card_subgroup_dvd_card _)) h7
  have h4 : N.index ≤ 7 := le_trans (Nat.le_of_dvd Nat.card_pos N.index_dvd_card) h7
  have h22 : Nat.card N = 2 ∧ N.index = 2 := by
    have h5 : Nat.card N * N.index ≤ 7 := hmul ▸ h7
    revert hco h5
    generalize Nat.card N = a at h1 h3 ⊢
    generalize N.index = b at h2 h4 ⊢
    intro hco h5
    interval_cases a <;> interval_cases b <;> first | omega | exact absurd (by decide) hco
  have h4' : Nat.card G = 4 := by rw [← hmul, h22.1, h22.2]
  refine ⟨?_, h4', h22.1⟩
  by_contra hc
  obtain ⟨g, hg⟩ : ∃ g, g ∉ N := by
    by_contra h
    push Not at h
    have : N = ⊤ := eq_top_iff.2 fun x _ => h x
    have h6 := h22.2
    rw [this, index_top] at h6
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hg1 : g ≠ 1 := fun h => hg (h ▸ one_mem N)
  have hg2 : g ^ 2 = 1 := by
    have hd : orderOf g ∣ 2 ^ 2 := by
      have := orderOf_dvd_natCard g
      rwa [h4'] at this
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have : k ≠ 2 := fun hk2 => hc (isCyclic_of_orderOf_eq_card g (by rw [e, hk2, h4']; rfl))
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [e]
    have : k ≤ 1 := by omega
    exact pow_dvd_pow 2 this
  have ho : orderOf g = 2 := orderOf_eq_prime hg2 hg1
  apply hN (zpowers g)
  apply isComplement'_of_card_mul_and_disjoint
  · rw [Nat.card_zpowers, ho, h22.1, h4']
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hx, hz⟩
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hz
    obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := Int.even_or_odd n
    · have : g ^ (m + m) = 1 := by
        rw [← two_mul, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hg2, one_zpow]
      simp [this]
    · have : g ^ (2 * m + 1) = g := by
        rw [zpow_add_one, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hg2,
          one_zpow, one_mul]
      rw [this] at hx
      exact absurd hx hg

/-! ### Every element has a lift of the same order, order at most fifteen -/

lemma fifteen_split {G Q : Type*} [Group G] [Group Q] [Finite G] (h15 : Nat.card G ≤ 15)
    (π : G →* Q) (hπ : Function.Surjective π)
    (hl : ∀ x : Q, ∃ g, π g = x ∧ orderOf g = orderOf x) :
    ∃ s : Q →* G, ∀ q, π (s q) = q := by
  have : Finite Q := Finite.of_surjective π hπ
  by_cases hcyc : IsCyclic Q
  · obtain ⟨c, hc⟩ := hcyc.exists_generator
    obtain ⟨g, hg, ho⟩ := hl c
    exact section_of_cyclic π c hc g hg ho
  by_cases hco : Nat.Coprime (Nat.card π.ker) π.ker.index
  · obtain ⟨H, hH⟩ := exists_right_complement'_of_coprime hco
    exact section_of_complement π hπ H hH
  have hQ : π.ker.index = Nat.card Q := by
    rw [index_ker, MonoidHom.range_eq_top.2 hπ, card_top]
  have hmul := π.ker.card_mul_index
  have h1 : 0 < Nat.card π.ker := Nat.card_pos
  have h2 : 0 < Nat.card Q := Nat.card_pos
  rw [hQ] at hco hmul
  have h5 : Nat.card π.ker * Nat.card Q ≤ 15 := hmul ▸ h15
  have hQ1 : Nat.card Q ≠ 1 := fun h => by
    have := (Nat.card_eq_one_iff_unique.1 h).1
    exact hcyc inferInstance
  have hQp : ¬ (Nat.card Q).Prime := fun h => by
    have := Fact.mk h
    exact hcyc (isCyclic_of_prime_card rfl)
  have hcase : Nat.card π.ker = 2 ∧ (Nat.card Q = 4 ∨ Nat.card Q = 6) := by
    revert hco h5 hQ1 hQp
    generalize Nat.card π.ker = a at h1 ⊢
    generalize Nat.card Q = b at h2 ⊢
    intro hco h5 hQ1 hQp
    have ha1 : a ≠ 1 := fun h => hco (h ▸ Nat.coprime_one_left b)
    have ha : 2 ≤ a := by omega
    have hb : 2 ≤ b := by omega
    have hb7 : b ≤ 7 := by nlinarith
    have ha7 : a ≤ 7 := by nlinarith
    interval_cases a <;> interval_cases b <;>
      first
        | omega
        | exact absurd (by decide) hco
        | exact absurd Nat.prime_two hQp
        | exact absurd Nat.prime_three hQp
  obtain ⟨hN, hQ46⟩ := hcase
  obtain ⟨n, hn1, hnall⟩ : ∃ n : G, n ≠ 1 ∧ ∀ x ∈ π.ker, x = 1 ∨ x = n := by
    obtain ⟨⟨n, hn⟩, hne, hu⟩ := Nat.card_eq_two_iff' (1 : π.ker) |>.1 hN
    refine ⟨n, fun h => hne (Subtype.ext h), fun x hx => ?_⟩
    by_cases hx1 : x = 1
    · exact Or.inl hx1
    · exact Or.inr (congrArg Subtype.val (hu ⟨x, hx⟩ fun h => hx1 (congrArg Subtype.val h)))
  have hnker : n ∈ π.ker := by
    by_contra h
    have : π.ker = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rcases hnall x hx with e | e
      · exact e
      · exact absurd (e ▸ hx) h
    rw [this, card_bot] at hN
    omega
  have hn2 : n * n = 1 := by
    rcases hnall (n * n) (mul_mem hnker hnker) with e | e
    · exact e
    · exact absurd (by simpa using e) hn1
  have hcen : ∀ g : G, g * n = n * g := fun g => by
    have hm : g * n * g⁻¹ ∈ π.ker := (inferInstance : π.ker.Normal).conj_mem n hnker g
    rcases hnall _ hm with e | e
    · exact absurd (by simpa using conj_eq_one_iff.1 e) hn1
    · exact mul_inv_eq_iff_eq_mul.1 e
  -- a lift of an involution `q` can be moved by `n` without changing its square
  have hsq : ∀ g : G, π g ^ 2 = 1 → orderOf (π g) = 2 → g * g = 1 := by
    intro g _ ho
    obtain ⟨c, hc, hco'⟩ := hl (π g)
    have hc2 : c * c = 1 := by
      rw [← pow_two, ← ho, ← hco']
      exact pow_orderOf_eq_one c
    have hker : c⁻¹ * g ∈ π.ker := by
      change π (c⁻¹ * g) = 1
      rw [map_mul, map_inv, hc, inv_mul_cancel]
    rcases hnall _ hker with e | e
    · rw [inv_mul_eq_one] at e
      rw [← e, hc2]
    · have e' : g = c * n := by rw [← e, mul_inv_cancel_left]
      rw [e', show c * n * (c * n) = c * (n * c) * n by group, ← hcen c,
        show c * (c * n) * n = (c * c) * (n * n) by group, hc2, hn2, one_mul]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases hQ46 with h4 | h6
  · have hexp : ∀ q : Q, q ^ 2 = 1 := fun q => by
      have hd : orderOf q ∣ 2 ^ 2 := by
        have := orderOf_dvd_natCard q
        rwa [h4] at this
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      have : k ≠ 2 := fun hk2 => hcyc (isCyclic_of_orderOf_eq_card q (by rw [e, hk2, h4]; rfl))
      apply orderOf_dvd_iff_pow_eq_one.1
      rw [e]
      have : k ≤ 1 := by omega
      exact pow_dvd_pow 2 this
    have hsq' : ∀ g : G, π g ≠ 1 → g * g = 1 := fun g h =>
      hsq g (hexp _) (orderOf_eq_prime (hexp _) h)
    obtain ⟨x, hx⟩ : ∃ x : Q, x ≠ 1 := by
      have : 1 < Nat.card Q := by omega
      have := Finite.one_lt_card_iff_nontrivial.1 this
      exact exists_ne 1
    have hx2 : Nat.card (zpowers x) = 2 := by
      rw [Nat.card_zpowers, orderOf_eq_prime (hexp x) hx]
    obtain ⟨y, hy⟩ : ∃ y : Q, y ∉ zpowers x := by
      by_contra h
      push Not at h
      have : zpowers x = ⊤ := eq_top_iff.2 fun q _ => h q
      rw [this, card_top] at hx2
      omega
    have hy1 : y ≠ 1 := fun h => hy (h ▸ one_mem _)
    have hxy : x * y ≠ 1 := fun h => by
      apply hy
      rw [eq_inv_of_mul_eq_one_right h]
      exact inv_mem (mem_zpowers x)
    obtain ⟨a, ha⟩ := hπ x
    obtain ⟨b, hb⟩ := hπ y
    have haa := hsq' a (ha ▸ hx)
    have hbb := hsq' b (hb ▸ hy1)
    have habab := hsq' (a * b) (by rw [map_mul, ha, hb]; exact hxy)
    have hab : a * b = b * a := by
      have : (a * b)⁻¹ = a * b := inv_eq_of_mul_eq_one_right habab
      rw [← this, mul_inv_rev, inv_eq_of_mul_eq_one_right haa, inv_eq_of_mul_eq_one_right hbb]
    let H := closure ({a, b} : Set G)
    have haH : a ∈ H := subset_closure (by simp)
    have hbH : b ∈ H := subset_closure (by simp)
    have hsub : (H : Set G) ⊆ Set.range (fun i : Fin 4 => ![1, a, b, a * b] i) := by
      intro h hh
      induction hh using closure_induction_left with
      | one => exact ⟨0, rfl⟩
      | mul_left z hz w _ ih =>
        obtain ⟨i, rfl⟩ := ih
        rcases hz with rfl | rfl
        · fin_cases i
          · exact ⟨1, by simp⟩
          · exact ⟨0, by simp [haa]⟩
          · exact ⟨3, by simp⟩
          · exact ⟨2, by simp [← mul_assoc, haa]⟩
        · fin_cases i
          · exact ⟨2, by simp⟩
          · exact ⟨3, by simp [hab]⟩
          · exact ⟨0, by simp [hbb]⟩
          · exact ⟨1, by simp [hab, ← mul_assoc, hbb]⟩
      | inv_mul_cancel z hz w _ ih =>
        obtain ⟨i, rfl⟩ := ih
        have hz' : z⁻¹ = z := by
          rcases hz with rfl | rfl
          · exact inv_eq_of_mul_eq_one_right haa
          · exact inv_eq_of_mul_eq_one_right hbb
        rw [hz']
        rcases hz with rfl | rfl
        · fin_cases i
          · exact ⟨1, by simp⟩
          · exact ⟨0, by simp [haa]⟩
          · exact ⟨3, by simp⟩
          · exact ⟨2, by simp [← mul_assoc, haa]⟩
        · fin_cases i
          · exact ⟨2, by simp⟩
          · exact ⟨3, by simp [hab]⟩
          · exact ⟨0, by simp [hbb]⟩
          · exact ⟨1, by simp [hab, ← mul_assoc, hbb]⟩
    apply section_of_small π H
    · have htop : H.map π = ⊤ := by
        apply eq_top_of_card_eq
        have h2 : zpowers x ≤ H.map π := zpowers_le.2 ⟨a, haH, ha⟩
        have hyH : y ∈ H.map π := ⟨b, hbH, hb⟩
        have hd := card_dvd_of_le h2
        have hd4 := card_subgroup_dvd_card (H.map π)
        rw [hx2] at hd
        rw [h4] at hd4 ⊢
        have hlt : zpowers x ≠ H.map π := fun e => hy (e ▸ hyH)
        have : Nat.card (H.map π) ≠ 2 := fun e =>
          hlt (eq_of_le_of_card_ge h2 (by rw [e, hx2]))
        have := Nat.le_of_dvd (by norm_num) hd4
        have : 0 < Nat.card (H.map π) := Nat.card_pos
        omega
      intro q
      exact (htop ▸ mem_top q : q ∈ H.map π)
    · calc Nat.card H ≤ Nat.card (Set.range (fun i : Fin 4 => ![1, a, b, a * b] i)) :=
            Nat.card_mono (Set.finite_range _) hsub
        _ ≤ Nat.card (Fin 4) := Finite.card_range_le _
        _ = Nat.card Q := by rw [Nat.card_fin, h4]
  · obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := Q) 3 (by rw [h6]; decide)
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := Q) 2 (by rw [h6]; decide)
    have hidx : (zpowers c).index = 2 := by
      have := (zpowers c).card_mul_index
      rw [Nat.card_zpowers, hc, h6] at this
      omega
    have := normal_of_index_eq_two hidx
    have hconj : t * c * t⁻¹ ∈ zpowers c := this.conj_mem c (mem_zpowers c) t
    have htc : t * c * t⁻¹ = c⁻¹ := by
      have hfin : IsOfFinOrder c := isOfFinOrder_of_finite c
      classical
      rw [← hfin.mem_powers_iff_mem_zpowers, hfin.mem_powers_iff_mem_range_orderOf, hc] at hconj
      simp only [Finset.mem_image, Finset.mem_range] at hconj
      obtain ⟨k, hk, e⟩ := hconj
      interval_cases k
      · rw [pow_zero, eq_comm, conj_eq_one_iff] at e
        rw [e, orderOf_one] at hc
        omega
      · rw [pow_one] at e
        have hcomm : Commute c t := by
          have := eq_mul_inv_iff_mul_eq.1 e
          exact this
        have h6' : orderOf (c * t) = 6 := by
          rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hc, ht]; decide), hc, ht]
        exact absurd (isCyclic_of_orderOf_eq_card (c * t) (by rw [h6', h6])) hcyc
      · rw [← e]
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, show 2 + 1 = orderOf c by omega]
        exact pow_orderOf_eq_one c
    obtain ⟨C, hC, hCo⟩ := hl c
    obtain ⟨T, hT, hTo⟩ := hl t
    rw [hc] at hCo
    rw [ht] at hTo
    have hC3 : C ^ 3 = 1 := hCo ▸ pow_orderOf_eq_one C
    have hT2 : T * T = 1 := by rw [← pow_two, ← hTo]; exact pow_orderOf_eq_one T
    have htcn : t * c ∉ zpowers c := fun h => by
      have htm : t ∈ zpowers c := by
        have := mul_mem h (inv_mem (mem_zpowers c))
        simpa using this
      have := orderOf_dvd_of_mem_zpowers htm
      rw [ht, hc] at this
      omega
    have htc2 : (t * c) ^ 2 = 1 := by
      have e : t * c = c⁻¹ * t := by rw [← htc]; group
      have htt : t * t = 1 := by rw [← pow_two, ← ht]; exact pow_orderOf_eq_one t
      rw [pow_two]
      nth_rw 1 [e]
      rw [show c⁻¹ * t * (t * c) = c⁻¹ * (t * t) * c by group, htt]
      group
    have hTC : T * C * (T * C) = 1 := by
      have e : π (T * C) = t * c := by rw [map_mul, hT, hC]
      apply hsq (T * C)
      · rw [e, htc2]
      · rw [e]
        exact orderOf_eq_prime htc2 fun h => htcn (h ▸ one_mem _)
    have hTCi : T * C = C⁻¹ * T := by
      have h1 : T * C = (T * C)⁻¹ := (inv_eq_of_mul_eq_one_right hTC).symm
      rw [h1, mul_inv_rev, inv_eq_of_mul_eq_one_right hT2]
    let H := closure ({C, T} : Set G)
    let f : Fin 3 × Fin 2 → G := fun p => C ^ p.1.val * T ^ p.2.val
    have hCi : C⁻¹ = C ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hC3])
    have hTi : T⁻¹ = T := inv_eq_of_mul_eq_one_right hT2
    have hmulC : ∀ p, C * f p ∈ Set.range f := by
      rintro ⟨i, j⟩
      refine ⟨(i + 1, j), ?_⟩
      have : C ^ (i + 1).val = C * C ^ i.val := by
        rw [← pow_succ']
        fin_cases i
        · rfl
        · rfl
        · change C ^ 0 = C ^ 3
          rw [hC3, pow_zero]
      simp only [f, this, mul_assoc]
    have hTf : ∀ j : Fin 2, ∃ j' : Fin 2, T * T ^ j.val = T ^ j'.val := by
      intro j
      fin_cases j
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hT2]⟩
    have hmulT : ∀ p, T * f p ∈ Set.range f := by
      rintro ⟨i, j⟩
      obtain ⟨j', hj'⟩ := hTf j
      have h1 : T * C = C ^ 2 * T := by rw [hTCi, hCi]
      have h2 : T * C ^ 2 = C * T := by
        rw [pow_two, ← mul_assoc, h1, mul_assoc, h1, ← mul_assoc, ← pow_add,
          show 2 + 2 = 3 + 1 from rfl, pow_add, hC3, one_mul, pow_one]
      fin_cases i
      · exact ⟨(0, j'), by simp [f, hj']⟩
      · refine ⟨(2, j'), ?_⟩
        change C ^ 2 * T ^ j'.val = T * (C ^ 1 * T ^ j.val)
        rw [pow_one, ← mul_assoc, h1, mul_assoc, hj']
      · refine ⟨(1, j'), ?_⟩
        change C ^ 1 * T ^ j'.val = T * (C ^ 2 * T ^ j.val)
        rw [pow_one, ← mul_assoc, h2, mul_assoc, hj']
    have hsub : (H : Set G) ⊆ Set.range f := by
      intro h hh
      induction hh using closure_induction_left with
      | one => exact ⟨(0, 0), by simp [f]⟩
      | mul_left z hz w _ ih =>
        obtain ⟨p, rfl⟩ := ih
        rcases hz with rfl | rfl
        · exact hmulC p
        · exact hmulT p
      | inv_mul_cancel z hz w _ ih =>
        obtain ⟨p, rfl⟩ := ih
        rcases hz with rfl | rfl
        · rw [hCi, pow_two, mul_assoc]
          obtain ⟨p', hp'⟩ := hmulC p
          rw [← hp']
          exact hmulC p'
        · rw [hTi]
          exact hmulT p
    apply section_of_small π H
    · have htop : H.map π = ⊤ := by
        apply eq_top_of_card_eq
        have h3 := card_dvd_of_le (zpowers_le.2 (show c ∈ H.map π from
          ⟨C, subset_closure (by simp), hC⟩))
        have h2 := card_dvd_of_le (zpowers_le.2 (show t ∈ H.map π from
          ⟨T, subset_closure (by simp), hT⟩))
        have hd := card_subgroup_dvd_card (H.map π)
        rw [Nat.card_zpowers, hc] at h3
        rw [Nat.card_zpowers, ht] at h2
        rw [h6] at hd ⊢
        have := Nat.le_of_dvd (by norm_num) hd
        have : 0 < Nat.card (H.map π) := Nat.card_pos
        omega
      intro q
      exact (htop ▸ mem_top q : q ∈ H.map π)
    · calc Nat.card H ≤ Nat.card (Set.range f) := Nat.card_mono (Set.finite_range _) hsub
        _ ≤ Nat.card (Fin 3 × Fin 2) := Finite.card_range_le _
        _ = Nat.card Q := by rw [h6, Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-! ### The group of order sixteen -/

def invPow : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 4)) :=
  MonoidHom.mk' (fun j => if j.toAdd.val % 2 = 0 then 1 else MulEquiv.inv _) (by
    have h : ∀ a b x : Multiplicative (ZMod 4),
        (if (a * b).toAdd.val % 2 = 0 then (1 : MulAut (Multiplicative (ZMod 4)))
          else MulEquiv.inv _) x =
        ((if a.toAdd.val % 2 = 0 then (1 : MulAut (Multiplicative (ZMod 4))) else MulEquiv.inv _) *
          (if b.toAdd.val % 2 = 0 then (1 : MulAut (Multiplicative (ZMod 4)))
            else MulEquiv.inv _)) x := by decide
    exact fun a b => MulEquiv.ext (h a b))

abbrev M := SemidirectProduct (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) invPow

instance : Fintype M := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

def mA : M := SemidirectProduct.inl (Multiplicative.ofAdd 1)
def mB : M := SemidirectProduct.inr (Multiplicative.ofAdd 1)

def psi : M →* QuaternionGroup 2 :=
  MonoidHom.mk' (fun p => QuaternionGroup.a (n := 2) (p.left.toAdd : ZMod 4) *
    (QuaternionGroup.xa 0) ^ (p.right.toAdd : ZMod 4).val) (by decide)

def rels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 4, FreeGroup.of 1 ^ 4,
    FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0}

abbrev P := PresentedGroup rels
def pA : P := PresentedGroup.of 0
def pB : P := PresentedGroup.of 1

lemma presentation : ∃ e : P ≃* M, e pA = mA ∧ e pB = mB ∧
    Function.Bijective (fun p : Fin 4 × Fin 4 => pA ^ p.1.val * pB ^ p.2.val) := by
  have hrel : ∀ r ∈ rels, FreeGroup.lift ![mA, mB] r = 1 := by
    intro r hr
    rcases hr with rfl | rfl | rfl
    all_goals simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    all_goals decide
  let e := PresentedGroup.toGroup hrel
  have eA : e pA = mA := PresentedGroup.toGroup.of hrel
  have eB : e pB = mB := PresentedGroup.toGroup.of hrel
  have ha4 : pA ^ 4 = 1 := by
    have : PresentedGroup.mk rels (FreeGroup.of 0 ^ 4) = 1 :=
      PresentedGroup.one_of_mem (by simp [rels])
    rwa [map_pow] at this
  have hb4 : pB ^ 4 = 1 := by
    have : PresentedGroup.mk rels (FreeGroup.of 1 ^ 4) = 1 :=
      PresentedGroup.one_of_mem (by simp [rels])
    rwa [map_pow] at this
  have hba : pB * pA * pB⁻¹ * pA = 1 := by
    have : PresentedGroup.mk rels
        (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0) = 1 :=
      PresentedGroup.one_of_mem (by simp [rels])
    rwa [map_mul, map_mul, map_mul, map_inv] at this
  have hsc : SemiconjBy pB pA pA⁻¹ := by
    have h := eq_inv_of_mul_eq_one_left hba
    exact mul_inv_eq_iff_eq_mul.1 h
  let f : Fin 4 × Fin 4 → P := fun p => pA ^ p.1.val * pB ^ p.2.val
  have hfin : ∀ i j : ℕ, pA ^ i * pB ^ j ∈ Set.range f := fun i j =>
    ⟨(⟨i % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩),
      by simp only [f, ← pow_eq_pow_mod _ ha4, ← pow_eq_pow_mod _ hb4]⟩
  have hbj : ∀ j : ℕ, ∃ k : ℕ, pB ^ j * pA = pA ^ k * pB ^ j := by
    have hsc' : SemiconjBy pB pA⁻¹ pA := by simpa using hsc.inv_right
    have h2 : ∀ j : ℕ, SemiconjBy (pB ^ j) pA pA ∨ SemiconjBy (pB ^ j) pA pA⁻¹ := by
      intro j
      induction j with
      | zero => exact Or.inl (by simp)
      | succ j ih =>
        rw [pow_succ']
        rcases ih with h | h
        · exact Or.inr (hsc.mul_left h)
        · exact Or.inl (hsc'.mul_left h)
    intro j
    rcases h2 j with h | h
    · exact ⟨1, by rw [pow_one]; exact h⟩
    · refine ⟨3, ?_⟩
      have : pA⁻¹ = pA ^ 3 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', ha4])
      rw [← this]
      exact h
  have hA : ∀ x ∈ Set.range f, x * pA ∈ Set.range f := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain ⟨k, hk⟩ := hbj j.val
    have : f (i, j) * pA = pA ^ (i.val + k) * pB ^ j.val := by
      simp only [f, mul_assoc, hk, pow_add]
    exact this ▸ hfin _ _
  have hB : ∀ x ∈ Set.range f, x * pB ∈ Set.range f := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have : f (i, j) * pB = pA ^ i.val * pB ^ (j.val + 1) := by
      simp only [f, mul_assoc, pow_succ]
    exact this ▸ hfin _ _
  have hsur : Function.Surjective f := by
    intro x
    change x ∈ Set.range f
    have hx : x ∈ closure (Set.range (PresentedGroup.of (rels := rels))) := by
      rw [PresentedGroup.closure_range_of]; trivial
    have hgen : ∀ z ∈ Set.range (PresentedGroup.of (rels := rels)), z = pA ∨ z = pB := by
      rintro z ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    induction hx using closure_induction_right with
    | one => exact ⟨(0, 0), by simp [f]⟩
    | mul_right w _ z hz ih =>
      rcases hgen z hz with rfl | rfl
      · exact hA _ ih
      · exact hB _ ih
    | mul_inv_cancel w _ z hz ih =>
      rcases hgen z hz with rfl | rfl
      · rw [inv_eq_of_mul_eq_one_right (show pA * pA ^ 3 = 1 by rw [← pow_succ', ha4]),
          pow_succ, pow_two, ← mul_assoc, ← mul_assoc]
        exact hA _ (hA _ (hA _ ih))
      · rw [inv_eq_of_mul_eq_one_right (show pB * pB ^ 3 = 1 by rw [← pow_succ', hb4]),
          pow_succ, pow_two, ← mul_assoc, ← mul_assoc]
        exact hB _ (hB _ (hB _ ih))
  have hcomp : Function.Bijective (e ∘ f) := by
    have : e ∘ f = fun p : Fin 4 × Fin 4 => mA ^ p.1.val * mB ^ p.2.val := by
      funext p
      simp only [Function.comp, f, map_mul, map_pow, eA, eB]
    rw [this]
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide, by decide⟩
  have hf : Function.Bijective f :=
    ⟨fun a b h => hcomp.1 (congrArg e h), hsur⟩
  have he : Function.Bijective e := (Function.Bijective.of_comp_iff e hf).1 hcomp
  exact ⟨MulEquiv.ofBijective e he, eA, eB, hf⟩

abbrev D := DihedralGroup 4
abbrev Z : Subgroup D := center D
abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)
abbrev xZ : D ⧸ Z := QuotientGroup.mk (DihedralGroup.sr 0)
abbrev yZ : D ⧸ Z := QuotientGroup.mk (DihedralGroup.r 1 * DihedralGroup.sr 0)

def toV : D →* V4 :=
  MonoidHom.mk' (fun g => match g with
    | .r i => Multiplicative.ofAdd (((i : ZMod 4).val : ZMod 2), 0)
    | .sr i => Multiplicative.ofAdd (((i : ZMod 4).val : ZMod 2), 1)) (by decide)

lemma toV_ker : toV.ker = Z := by
  have h : ∀ g : D, toV g = 1 ↔ ∀ k : D, k * g = g * k := by decide
  ext g
  rw [MonoidHom.mem_ker, mem_center_iff]
  exact h g

noncomputable def quotientV : D ⧸ Z ≃* V4 :=
  (QuotientGroup.quotientMulEquivOfEq toV_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective toV (by unfold Function.Surjective; decide))

lemma quotientV_mk (g : D) : quotientV (QuotientGroup.mk g) = toV g := rfl

lemma mk_eq (g h : D) : (QuotientGroup.mk g : D ⧸ Z) = QuotientGroup.mk h ↔ toV g = toV h := by
  rw [← quotientV.injective.eq_iff]
  rfl

def vrels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 2, (FreeGroup.of 0 * FreeGroup.of 1) ^ 2}

lemma v4_presentation : ∃ e : PresentedGroup vrels ≃* V4,
    e (PresentedGroup.of 0) = Multiplicative.ofAdd (0, 1) ∧
    e (PresentedGroup.of 1) = Multiplicative.ofAdd (1, 1) := by
  let u : V4 := Multiplicative.ofAdd (0, 1)
  let v : V4 := Multiplicative.ofAdd (1, 1)
  have hrel : ∀ r ∈ vrels, FreeGroup.lift ![u, v] r = 1 := by
    intro r hr
    rcases hr with rfl | rfl | rfl
    all_goals simp only [map_mul, map_pow, FreeGroup.lift_apply_of]
    all_goals decide
  let e := PresentedGroup.toGroup hrel
  let a : PresentedGroup vrels := PresentedGroup.of 0
  let b : PresentedGroup vrels := PresentedGroup.of 1
  have eA : e a = u := PresentedGroup.toGroup.of hrel
  have eB : e b = v := PresentedGroup.toGroup.of hrel
  have ha : a * a = 1 := by
    have : PresentedGroup.mk vrels (FreeGroup.of 0 ^ 2) = 1 :=
      PresentedGroup.one_of_mem (by simp [vrels])
    rwa [map_pow, pow_two] at this
  have hb : b * b = 1 := by
    have : PresentedGroup.mk vrels (FreeGroup.of 1 ^ 2) = 1 :=
      PresentedGroup.one_of_mem (by simp [vrels])
    rwa [map_pow, pow_two] at this
  have hab : a * b * (a * b) = 1 := by
    have : PresentedGroup.mk vrels ((FreeGroup.of 0 * FreeGroup.of 1) ^ 2) = 1 :=
      PresentedGroup.one_of_mem (by simp [vrels])
    rwa [map_pow, map_mul, pow_two] at this
  have hc : a * b = b * a := by
    rw [← inv_eq_of_mul_eq_one_right hab, mul_inv_rev, inv_eq_of_mul_eq_one_right ha,
      inv_eq_of_mul_eq_one_right hb]
  have hsur : Function.Surjective e := by
    intro w
    have h : ∀ w : V4, w = 1 ∨ w = u ∨ w = v ∨ w = u * v := by decide
    rcases h w with rfl | rfl | rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨a, eA⟩
    · exact ⟨b, eB⟩
    · exact ⟨a * b, by rw [map_mul, eA, eB]⟩
  have hinj : Function.Injective e := by
    let f : Fin 4 → PresentedGroup vrels := ![1, a, b, a * b]
    have hA : ∀ i, f i * a ∈ Set.range f := by
      intro i
      fin_cases i
      · exact ⟨1, by simp [f]⟩
      · exact ⟨0, by simp [f, ha]⟩
      · exact ⟨3, by simp [f, hc]⟩
      · exact ⟨2, by simp [f, hc, mul_assoc, ha]⟩
    have hB : ∀ i, f i * b ∈ Set.range f := by
      intro i
      fin_cases i
      · exact ⟨2, by simp [f]⟩
      · exact ⟨3, by simp [f]⟩
      · exact ⟨0, by simp [f, hb]⟩
      · exact ⟨1, by simp [f, mul_assoc, hb]⟩
    have hfs : Function.Surjective f := by
      intro z
      change z ∈ Set.range f
      have hz : z ∈ closure (Set.range (PresentedGroup.of (rels := vrels))) := by
        rw [PresentedGroup.closure_range_of]; trivial
      have hgen : ∀ g ∈ Set.range (PresentedGroup.of (rels := vrels)), g = a ∨ g = b := by
        rintro g ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      induction hz using closure_induction_right with
      | one => exact ⟨0, rfl⟩
      | mul_right w _ g hg ih =>
        obtain ⟨i, rfl⟩ := ih
        rcases hgen g hg with rfl | rfl
        · exact hA i
        · exact hB i
      | mul_inv_cancel w _ g hg ih =>
        obtain ⟨i, rfl⟩ := ih
        rcases hgen g hg with rfl | rfl
        · rw [inv_eq_of_mul_eq_one_right ha]; exact hA i
        · rw [inv_eq_of_mul_eq_one_right hb]; exact hB i
    have hcomp : Function.Injective (e ∘ f) := by
      have : e ∘ f = ![1, u, v, u * v] := by
        funext i
        fin_cases i <;> simp [f, eA, eB]
      rw [this]
      decide
    intro x y h
    obtain ⟨i, rfl⟩ := hfs x
    obtain ⟨j, rfl⟩ := hfs y
    rw [hcomp h]
  exact ⟨MulEquiv.ofBijective e ⟨hinj, hsur⟩, eA, eB⟩

lemma splitObject :
    -- the object
    (Nat.card D = 8 ∧ orderOf (DihedralGroup.r 1 : D) = 4 ∧ orderOf (DihedralGroup.sr 0 : D) = 2 ∧
      (DihedralGroup.sr 0 : D) * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹ =
        (DihedralGroup.r 1)⁻¹ ∧
      (∀ g : D, g ∈ Z ↔ g = 1 ∨ g = DihedralGroup.r 2) ∧ Nat.card (D ⧸ Z) = 4 ∧
      (∀ q : D ⧸ Z, q ^ 2 = 1) ∧ Nonempty (D ⧸ Z ≃* V4) ∧
      xZ ≠ 1 ∧ yZ ≠ 1 ∧ xZ ≠ yZ ∧ Subgroup.closure ({xZ, yZ} : Set (D ⧸ Z)) = ⊤ ∧
      (∀ g : D, (QuotientGroup.mk g : D ⧸ Z) = xZ ↔
        g = DihedralGroup.sr 0 ∨ g = DihedralGroup.r 2 * DihedralGroup.sr 0) ∧
      (∀ g : D, (QuotientGroup.mk g : D ⧸ Z) = yZ ↔
        g = DihedralGroup.r 1 * DihedralGroup.sr 0 ∨
        g = DihedralGroup.r 3 * DihedralGroup.sr 0) ∧
      (∀ i : ZMod 4, orderOf (DihedralGroup.sr i : D) = 2) ∧
      orderOf xZ = 2 ∧ orderOf yZ = 2 ∧
      (∃ e : PresentedGroup vrels ≃* V4, e (PresentedGroup.of 0) = Multiplicative.ofAdd (0, 1) ∧
        e (PresentedGroup.of 1) = Multiplicative.ofAdd (1, 1)) ∧
      (∀ a b : Fin 2,
        let s' : D := DihedralGroup.r 1 ^ (2 * a.val) * DihedralGroup.sr 0
        let t' : D := DihedralGroup.r 1 ^ (2 * b.val + 1) * DihedralGroup.sr 0
        s' * t' = DihedralGroup.r 1 ^ (2 * (a.val : ℤ) - 2 * b.val - 1) ∧
        orderOf (s' * t') = 4 ∧ (s' * t') ^ 2 = DihedralGroup.r 2 ∧ (s' * t') ^ 2 ≠ 1) ∧
      (¬ ∃ s : D ⧸ Z →* D, ∀ q, QuotientGroup.mk' Z (s q) = q) ∧
      (∀ H : Subgroup D, ¬ IsComplement' Z H)) ∧
    -- the false claim, as stated, is false
    (¬ ∀ (G Q : Type) [Group G] [Group Q] (π : G →* Q), Function.Surjective π →
      ∀ S : Set Q, Subgroup.closure S = ⊤ → (∀ x ∈ S, ∃ g, π g = x ∧ orderOf g = orderOf x) →
      ∃ s : Q →* G, ∀ q, π (s q) = q) ∧
    -- no smaller witness
    (∀ (G Q : Type*) [Group G] [Group Q] [Finite G], Nat.card G ≤ 7 →
      ∀ π : G →* Q, Function.Surjective π → ∀ S : Set Q, Subgroup.closure S = ⊤ →
      (∀ x ∈ S, ∃ g, π g = x ∧ orderOf g = orderOf x) → ∃ s : Q →* G, ∀ q, π (s q) = q) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 7 → ∀ N : Subgroup G, N.Normal →
      (∀ H : Subgroup G, ¬ IsComplement' N H) →
      IsCyclic G ∧ Nat.card G = 4 ∧ Nat.card N = 2) ∧
    (∀ (G : Type*) [Group G], IsComplement' (⊥ : Subgroup G) ⊤ ∧ IsComplement' (⊤ : Subgroup G) ⊥) ∧
    (∀ p : ℕ, p = 5 ∨ p = 7 → ∀ H : Subgroup (Multiplicative (ZMod p)), H = ⊥ ∨ H = ⊤) ∧
    (∀ H K : Subgroup (Multiplicative (ZMod 6)), Nat.card H = 2 → Nat.card K = 3 →
      IsComplement' H K) ∧
    (∀ H K : Subgroup V4, Nat.card H = 2 → Nat.card K = 2 → H ≠ K → IsComplement' H K) ∧
    (∀ σ : Perm (Fin 3), σ.IsSwap → IsComplement' (alternatingGroup (Fin 3)) (zpowers σ)) ∧
    -- C4 over its subgroup of order 2
    (let N : Subgroup (Multiplicative (ZMod 4)) := zpowers (Multiplicative.ofAdd 2)
     Nat.card N = 2 ∧ Nat.card (Multiplicative (ZMod 4) ⧸ N) = 2 ∧
     (∀ H : Subgroup (Multiplicative (ZMod 4)), ¬ IsComplement' N H) ∧
     (∀ S : Set (Multiplicative (ZMod 4) ⧸ N), Subgroup.closure S = ⊤ →
        ∀ q : Multiplicative (ZMod 4) ⧸ N, q ≠ 1 → q ∈ S) ∧
     (∀ g : Multiplicative (ZMod 4), (QuotientGroup.mk g : _ ⧸ N) ≠ 1 ↔
        g = Multiplicative.ofAdd 1 ∨ g = Multiplicative.ofAdd 3) ∧
     orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 ∧
     orderOf (Multiplicative.ofAdd (3 : ZMod 4)) = 4) ∧
    -- testing every element would have caught the square
    ((∀ g : D, (QuotientGroup.mk g : D ⧸ Z) = QuotientGroup.mk (DihedralGroup.r 1) ↔
        g = DihedralGroup.r 1 ∨ g = DihedralGroup.r 3) ∧
      xZ * yZ = QuotientGroup.mk (DihedralGroup.r 1) ∧
      orderOf (DihedralGroup.r 1 : D) = 4 ∧ orderOf (DihedralGroup.r 3 : D) = 4 ∧
      orderOf (xZ * yZ) = 2) := by
  have r1 : orderOf (DihedralGroup.r 1 : D) = 4 := DihedralGroup.orderOf_r_one
  have r3 : orderOf (DihedralGroup.r 3 : D) = 4 := by
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := (DihedralGroup.r 3 : D))
      (by decide) (by decide)
    simpa using this
  have osr : ∀ i : ZMod 4, orderOf (DihedralGroup.sr i : D) = 2 := fun i =>
    DihedralGroup.orderOf_sr i
  have cardQ : Nat.card (D ⧸ Z) = 4 := by
    rw [Nat.card_congr quotientV.toEquiv, Nat.card_eq_fintype_card]; decide
  have sq : ∀ q : D ⧸ Z, q ^ 2 = 1 := fun q => by
    apply quotientV.injective
    rw [map_pow, map_one]
    have : ∀ v : V4, v ^ 2 = 1 := by decide
    exact this _
  have x1 : xZ ≠ 1 := by
    rw [ne_eq, ← QuotientGroup.mk_one, mk_eq]; decide
  have y1 : yZ ≠ 1 := by
    rw [ne_eq, ← QuotientGroup.mk_one, mk_eq]; decide
  have xy : xZ ≠ yZ := by rw [ne_eq, mk_eq]; decide
  have gen : Subgroup.closure ({xZ, yZ} : Set (D ⧸ Z)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    have h : ∀ v : V4, v = 1 ∨ v = toV (DihedralGroup.sr 0) ∨
        v = toV (DihedralGroup.r 1 * DihedralGroup.sr 0) ∨
        v = toV (DihedralGroup.sr 0) * toV (DihedralGroup.r 1 * DihedralGroup.sr 0) := by decide
    have hx : xZ ∈ Subgroup.closure ({xZ, yZ} : Set (D ⧸ Z)) := subset_closure (by simp)
    have hy : yZ ∈ Subgroup.closure ({xZ, yZ} : Set (D ⧸ Z)) := subset_closure (by simp)
    rcases h (quotientV q) with e | e | e | e
    · rw [quotientV.map_eq_one_iff.1 e]; exact one_mem _
    · rw [quotientV.injective (e.trans (quotientV_mk _).symm)]; exact hx
    · rw [quotientV.injective (e.trans (quotientV_mk _).symm)]; exact hy
    · have : q = xZ * yZ := quotientV.injective (by rw [e, map_mul quotientV]; rfl)
      rw [this]; exact mul_mem hx hy
  have lx : ∀ g : D, (QuotientGroup.mk g : D ⧸ Z) = xZ ↔
      g = DihedralGroup.sr 0 ∨ g = DihedralGroup.r 2 * DihedralGroup.sr 0 := by
    intro g; rw [mk_eq]; revert g; decide
  have ly : ∀ g : D, (QuotientGroup.mk g : D ⧸ Z) = yZ ↔
      g = DihedralGroup.r 1 * DihedralGroup.sr 0 ∨
      g = DihedralGroup.r 3 * DihedralGroup.sr 0 := by
    intro g; rw [mk_eq]; revert g; decide
  have ox : orderOf xZ = 2 := orderOf_eq_prime (sq _) x1
  have oy : orderOf yZ = 2 := orderOf_eq_prime (sq _) y1
  have nosec : ¬ ∃ s : D ⧸ Z →* D, ∀ q, QuotientGroup.mk' Z (s q) = q := by
    rintro ⟨s, hs⟩
    have h1 := (lx (s xZ)).1 (hs xZ)
    have h2 := (ly (s yZ)).1 (hs yZ)
    have h3 : (s xZ * s yZ) ^ 2 = 1 := by rw [← map_mul, ← map_pow, sq, map_one]
    revert h3
    rcases h1 with e | e <;> rcases h2 with e' | e' <;> rw [e, e'] <;> decide
  have nocomp : ∀ H : Subgroup D, ¬ IsComplement' Z H := by
    intro H hH
    apply nosec
    apply section_of_complement (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z) H
    rwa [QuotientGroup.ker_mk']
  refine ⟨⟨?_, r1, osr 0, by decide, ?_, cardQ, sq, ⟨quotientV⟩, x1, y1, xy, gen, lx, ly, osr,
    ox, oy, v4_presentation, ?_, nosec, nocomp⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [DihedralGroup.nat_card]
  · intro g
    have h : ∀ g : D, (∀ k : D, k * g = g * k) ↔ g = 1 ∨ g = DihedralGroup.r 2 := by decide
    rw [mem_center_iff]; exact h g
  · intro a b s' t'
    have h : ∀ a b : Fin 2,
        (DihedralGroup.r 1 ^ (2 * a.val) * DihedralGroup.sr 0 : D) *
          (DihedralGroup.r 1 ^ (2 * b.val + 1) * DihedralGroup.sr 0) =
          DihedralGroup.r 1 ^ (2 * (a.val : ℤ) - 2 * b.val - 1) := by decide
    have h' : ∀ a b : Fin 2,
        let w : D := (DihedralGroup.r 1 ^ (2 * a.val) * DihedralGroup.sr 0) *
          (DihedralGroup.r 1 ^ (2 * b.val + 1) * DihedralGroup.sr 0)
        w ^ 4 = 1 ∧ w ^ 2 = DihedralGroup.r 2 ∧ w ^ 2 ≠ 1 := by decide
    obtain ⟨h4, hsq, hne⟩ := h' a b
    refine ⟨h a b, ?_, hsq, hne⟩
    have key : ∀ w : D, w ^ 2 ≠ 1 → w ^ 4 = 1 → orderOf w = 4 := fun w h2 h4 => by
      have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := w) (by rwa [pow_one]) h4
      simpa using this
    exact key _ hne h4
  · intro h
    apply nosec
    apply h D (D ⧸ Z) (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z) {xZ, yZ} gen
    rintro q (rfl | rfl)
    · exact ⟨DihedralGroup.sr 0, rfl, by rw [osr, ox]⟩
    · refine ⟨DihedralGroup.r 1 * DihedralGroup.sr 0, rfl, ?_⟩
      rw [oy, show (DihedralGroup.r 1 * DihedralGroup.sr 0 : D) = DihedralGroup.sr 3 by decide, osr]
  · intro G Q _ _ _ h7 π hπ S hS hl
    exact small_split h7 π hπ S hS hl
  · intro G _ _ h7 N hN h
    exact small_no_complement h7 N h
  · intro G _
    exact ⟨isComplement'_bot_top, isComplement'_top_bot⟩
  · intro p hp H
    have : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨by
      change (Nat.card (ZMod p)).Prime
      rw [Nat.card_zmod]; rcases hp with rfl | rfl <;> norm_num⟩
    exact H.eq_bot_or_eq_top_of_prime_card
  · intro H K hH hK
    apply isComplement'_of_coprime
    · rw [hH, hK, Nat.card_eq_fintype_card]; rfl
    · rw [hH, hK]; decide
  · intro H K hH hK hne
    apply isComplement'_of_card_mul_and_disjoint
    · rw [hH, hK, Nat.card_eq_fintype_card]; rfl
    · rw [disjoint_iff]
      apply eq_bot_of_card_eq
      have hd := card_dvd_of_le (inf_le_left : H ⊓ K ≤ H)
      rw [hH] at hd
      rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
      · exact h
      · have e1 : H ⊓ K = H := eq_of_le_of_card_ge inf_le_left (by rw [h, hH])
        have : H ≤ K := e1 ▸ inf_le_right
        exact absurd (eq_of_le_of_card_ge this (by rw [hH, hK])) hne
  · intro σ hσ
    have ho : orderOf σ = 2 := hσ.orderOf
    have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
    apply isComplement'_of_coprime
    · rw [hA, Nat.card_zpowers, ho, Nat.card_perm, Nat.card_fin]; rfl
    · rw [hA, Nat.card_zpowers, ho]; decide
  · intro N
    have o2 : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have cN : Nat.card N = 2 := by rw [Nat.card_zpowers, o2]
    have cQ : Nat.card (Multiplicative (ZMod 4) ⧸ N) = 2 := by
      have := N.card_mul_index
      rw [cN, Nat.card_eq_fintype_card (α := Multiplicative (ZMod 4))] at this
      change N.index = 2
      have h4 : Fintype.card (Multiplicative (ZMod 4)) = 4 := rfl
      omega
    have o1 : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
      have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := Multiplicative.ofAdd (1 : ZMod 4))
        (by decide) (by decide)
      simpa using this
    have o3 : orderOf (Multiplicative.ofAdd (3 : ZMod 4)) = 4 := by
      have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := Multiplicative.ofAdd (3 : ZMod 4))
        (by decide) (by decide)
      simpa using this
    have memN : ∀ g : Multiplicative (ZMod 4), g ∈ N ↔ g = 1 ∨ g = Multiplicative.ofAdd 2 := by
      intro g
      constructor
      · intro hg
        obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hg
        rw [← zpow_mod_orderOf, o2]
        rcases Int.emod_two_eq_zero_or_one n with h | h <;> rw [show ((2 : ℕ) : ℤ) = 2 from rfl, h]
        · exact Or.inl (zpow_zero _)
        · exact Or.inr (zpow_one _)
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
    refine ⟨cN, cQ, ?_, ?_, ?_, o1, o3⟩
    · intro H hH
      have hc := hH.card_mul_card
      rw [cN, Nat.card_eq_fintype_card (α := Multiplicative (ZMod 4))] at hc
      have h4 : Fintype.card (Multiplicative (ZMod 4)) = 4 := rfl
      have hH2 : Nat.card H = 2 := by omega
      have h : ∀ x : H, x ^ 2 = 1 := fun x => by rw [← hH2]; exact pow_card_eq_one'
      have : H = N := by
        apply eq_of_le_of_card_ge
        · intro x hx
          have hx2 : x ^ 2 = 1 := congrArg Subtype.val (h ⟨x, hx⟩)
          have k : ∀ x : Multiplicative (ZMod 4), x ^ 2 = 1 →
              x = 1 ∨ x = Multiplicative.ofAdd 2 := by decide
          exact (memN x).2 (k x hx2)
        · rw [cN, hH2]
      have := hH.disjoint.eq_bot
      rw [‹H = N›, inf_idem] at this
      rw [this, card_bot] at cN
      omega
    · intro S hS q hq
      by_contra hqS
      have : Subgroup.closure S = ⊥ := by
        rw [Subgroup.closure_eq_bot_iff]
        intro y hy
        by_contra hy1
        obtain ⟨z, _, hz⟩ := (Nat.card_eq_two_iff' (1 : Multiplicative (ZMod 4) ⧸ N)).1 cQ
        exact hqS ((hz y hy1).trans (hz q hq).symm ▸ hy)
      rw [hS] at this
      have h1 : q ∈ (⊥ : Subgroup (Multiplicative (ZMod 4) ⧸ N)) := this ▸ mem_top q
      exact hq h1
    · intro g
      rw [ne_eq, QuotientGroup.eq_one_iff, memN]
      revert g
      decide
  · refine ⟨fun g => ?_, ?_, r1, r3, ?_⟩
    · rw [mk_eq]; revert g; decide
    · change QuotientGroup.mk (DihedralGroup.sr 0 * (DihedralGroup.r 1 * DihedralGroup.sr 0)) = _
      rw [mk_eq]; decide
    · apply orderOf_eq_prime (sq _)
      change QuotientGroup.mk (DihedralGroup.sr 0 * (DihedralGroup.r 1 * DihedralGroup.sr 0)) ≠
        (QuotientGroup.mk 1 : D ⧸ Z)
      rw [ne_eq, mk_eq]; decide

lemma splitEveryElement :
    (∃ e : P ≃* M, e pA = mA ∧ e pB = mB ∧
      Function.Bijective (fun p : Fin 4 × Fin 4 => pA ^ p.1.val * pB ^ p.2.val)) ∧
    Nat.card M = 16 ∧
    (mA ^ 4 = 1 ∧ mB ^ 4 = 1 ∧ mB * mA * mB⁻¹ = mA⁻¹ ∧
      mA ^ 2 ∈ center M ∧ mB ^ 2 ∈ center M) ∧
    (let n : M := mA ^ 2 * mB ^ 2
     orderOf n = 2 ∧ zpowers n ≤ center M ∧ Nat.card (zpowers n) = 2 ∧
     (∀ g : M, g ∈ zpowers n ↔ g = 1 ∨ g = n) ∧
     (∀ x : M, (∃ y, y ^ 2 = x) ↔ x = 1 ∨ x = mA ^ 2 ∨ x = mB ^ 2) ∧
     Nat.card {g : M // g ≠ 1 ∧ g ≠ mA ^ 2 ∧ g ≠ mB ^ 2 ∧ g ≠ n} = 12 ∧
     (∀ g : M, g ≠ 1 → g ≠ mA ^ 2 → g ≠ mB ^ 2 → g ≠ n →
        orderOf g = 4 ∧ g ^ 2 ≠ 1 ∧ g ^ 2 ≠ n) ∧
     -- the quotient by N, through a surjection onto Q8 with kernel N
     Function.Surjective psi ∧ psi.ker = zpowers n ∧ (zpowers n).Normal ∧
     Nat.card (QuaternionGroup 2) = 8 ∧
     psi (mA ^ 2) = psi (mB ^ 2) ∧ orderOf (psi (mA ^ 2)) = 2 ∧
     (∀ g : M, psi g = psi (mA ^ 2) → (g = mA ^ 2 ∨ g = mB ^ 2) ∧ orderOf g = 2) ∧
     (∀ g : M, psi g ≠ 1 → psi g ≠ psi (mA ^ 2) → orderOf (psi g) = 4 ∧ orderOf g = 4) ∧
     Nat.card {q : QuaternionGroup 2 // orderOf q = 2} = 1 ∧
     Nat.card {q : QuaternionGroup 2 // orderOf q = 4} = 6 ∧
     (∀ q : QuaternionGroup 2, ∃ g, psi g = q ∧ orderOf g = orderOf q) ∧
     (∀ H : Subgroup M, IsComplement' (zpowers n) H → H.index = 2) ∧
     (∀ H : Subgroup M, ¬ IsComplement' (zpowers n) H) ∧
     (¬ ∃ s : QuaternionGroup 2 →* M, ∀ q, psi (s q) = q)) ∧
    -- conjugates and squares of the normal forms, and the quotient itself
    ((∀ i j : Fin 4, mB ^ j.val * mA ^ i.val * (mB ^ j.val)⁻¹ =
        mA ^ ((-1 : ℤ) ^ j.val * i.val)) ∧
      (∀ i j : Fin 4, (mA ^ i.val * mB ^ j.val) ^ 2 =
        if j.val % 2 = 0 then mA ^ (2 * i.val) else mB ^ 2) ∧
      (∀ [(zpowers (mA ^ 2 * mB ^ 2)).Normal],
        Nonempty (M ⧸ zpowers (mA ^ 2 * mB ^ 2) ≃* QuaternionGroup 2))) ∧
    -- the other groups of order eight
    (Nat.card {x : Multiplicative (ZMod 8) // orderOf x = 4} = 2 ∧
     Nat.card {x : Multiplicative (ZMod 4 × ZMod 2) // x ^ 2 = 1 ∧ x ≠ 1} = 3 ∧
     Nat.card {x : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) // x ^ 2 = 1 ∧ x ≠ 1} = 7 ∧
     Nat.card {x : D // x ^ 2 = 1 ∧ x ≠ 1} = 5) ∧
    -- the claim with every element of the quotient is false
    (¬ ∀ (G Q : Type) [Group G] [Group Q] (π : G →* Q), Function.Surjective π →
      (∀ x : Q, ∃ g, π g = x ∧ orderOf g = orderOf x) → ∃ s : Q →* G, ∀ q, π (s q) = q) ∧
    -- its hypothesis is stronger than the one on a generating set
    (∀ (G Q : Type*) [Group G] [Group Q] (π : G →* Q),
      (∀ x : Q, ∃ g, π g = x ∧ orderOf g = orderOf x) →
      ∀ S : Set Q, ∀ x ∈ S, ∃ g, π g = x ∧ orderOf g = orderOf x) ∧
    -- no witness of order below sixteen
    (∀ (G Q : Type*) [Group G] [Group Q] [Finite G], Nat.card G ≤ 15 →
      ∀ π : G →* Q, Function.Surjective π →
      (∀ x : Q, ∃ g, π g = x ∧ orderOf g = orderOf x) → ∃ s : Q →* G, ∀ q, π (s q) = q) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have o2 : ∀ {G : Type} [Group G] (g : G), g ^ 2 = 1 → g ≠ 1 → orderOf g = 2 :=
    fun g h h1 => orderOf_eq_prime h h1
  have o4 : ∀ {G : Type} [Group G] (g : G), g ^ 4 = 1 → g ^ 2 ≠ 1 → orderOf g = 4 := by
    intro G _ g h4 h2
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := g) (by simpa using h2) (by simpa using h4)
    simpa using this
  have cardM : Nat.card M = 16 := by rw [Nat.card_eq_fintype_card]; decide
  let n : M := mA ^ 2 * mB ^ 2
  have on : orderOf n = 2 := o2 n (by decide) (by decide)
  have memn : ∀ g : M, g ∈ zpowers n ↔ g = 1 ∨ g = n := by
    intro g
    constructor
    · intro hg
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hg
      rw [← zpow_mod_orderOf, on]
      rcases Int.emod_two_eq_zero_or_one k with h | h <;> rw [show ((2 : ℕ) : ℤ) = 2 from rfl, h]
      · exact Or.inl (zpow_zero _)
      · exact Or.inr (zpow_one _)
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  have cen : ∀ z : M, (∀ g : M, g * z = z * g) → z ∈ center M := fun z h => mem_center_iff.2 h
  have nc : zpowers n ≤ center M := zpowers_le.2 (cen n (by decide))
  have ncard : Nat.card (zpowers n) = 2 := by rw [Nat.card_zpowers, on]
  have sur : Function.Surjective psi := by unfold Function.Surjective; decide
  have ker : psi.ker = zpowers n := by
    have h : ∀ g : M, psi g = 1 ↔ g = 1 ∨ g = n := by decide
    ext g
    rw [MonoidHom.mem_ker, memn]; exact h g
  have big' : ∀ g : M, g = 1 ∨ g = mA ^ 2 ∨ g = mB ^ 2 ∨ g = n ∨
      (g ^ 4 = 1 ∧ g ^ 2 ≠ 1 ∧ g ^ 2 ≠ n) := by decide
  have big : ∀ g : M, g ≠ 1 → g ≠ mA ^ 2 → g ≠ mB ^ 2 → g ≠ n →
      g ^ 4 = 1 ∧ g ^ 2 ≠ 1 ∧ g ^ 2 ≠ n := fun g h1 h2 h3 h4 =>
    ((((big' g).resolve_left h1).resolve_left h2).resolve_left h3).resolve_left h4
  have qa : ∀ g : M, psi g = psi (mA ^ 2) → (g = mA ^ 2 ∨ g = mB ^ 2) ∧ g ^ 2 = 1 ∧ g ≠ 1 := by
    decide
  have qb : ∀ g : M, psi g ≠ 1 → psi g ≠ psi (mA ^ 2) →
      (psi g) ^ 4 = 1 ∧ (psi g) ^ 2 ≠ 1 ∧ g ^ 4 = 1 ∧ g ^ 2 ≠ 1 := by decide
  have oa : orderOf (psi (mA ^ 2)) = 2 := o2 _ (by decide) (by decide)
  have lift : ∀ q : QuaternionGroup 2, ∃ g, psi g = q ∧ orderOf g = orderOf q := by
    intro q
    obtain ⟨g, rfl⟩ := sur q
    by_cases h1 : psi g = 1
    · exact ⟨1, by rw [map_one, h1], by rw [h1, orderOf_one, orderOf_one]⟩
    by_cases h2 : psi g = psi (mA ^ 2)
    · refine ⟨g, rfl, ?_⟩
      have := qa g h2
      rw [h2, oa, o2 g this.2.1 this.2.2]
    · have := qb g h1 h2
      exact ⟨g, rfl, by rw [o4 g this.2.2.1 this.2.2.2, o4 _ this.1 this.2.1]⟩
  have idx : ∀ H : Subgroup M, IsComplement' (zpowers n) H → H.index = 2 := by
    intro H hH
    have h1 := hH.card_mul_card
    rw [ncard, cardM] at h1
    have h2 := H.card_mul_index
    rw [cardM, show Nat.card H = 8 by omega] at h2
    omega
  have nocomp : ∀ H : Subgroup M, ¬ IsComplement' (zpowers n) H := by
    intro H hH
    have h2 := idx H hH
    have ha := Subgroup.sq_mem_of_index_two h2 mA
    have hb := Subgroup.sq_mem_of_index_two h2 mB
    have : n ∈ zpowers n ⊓ H := ⟨mem_zpowers n, mul_mem ha hb⟩
    rw [hH.disjoint.eq_bot, mem_bot] at this
    rw [this, orderOf_one] at on
    omega
  have nosec : ¬ ∃ s : QuaternionGroup 2 →* M, ∀ q, psi (s q) = q := by
    rintro ⟨s, hs⟩
    exact nocomp s.range (ker ▸ complement_of_section psi s hs)
  have forms : (∀ i j : Fin 4, mB ^ j.val * mA ^ i.val * (mB ^ j.val)⁻¹ =
        mA ^ ((-1 : ℤ) ^ j.val * i.val)) ∧
      (∀ i j : Fin 4, (mA ^ i.val * mB ^ j.val) ^ 2 =
        if j.val % 2 = 0 then mA ^ (2 * i.val) else mB ^ 2) ∧
      (∀ [(zpowers (mA ^ 2 * mB ^ 2)).Normal],
        Nonempty (M ⧸ zpowers (mA ^ 2 * mB ^ 2) ≃* QuaternionGroup 2)) :=
    ⟨by decide, by decide, fun {_} =>
      ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective psi sur)⟩⟩
  refine ⟨presentation, cardM, ⟨by decide, by decide, by decide, cen _ (by decide),
      cen _ (by decide)⟩, ?_, forms, ?_, ?_, fun G Q _ _ π h S x _ => h x, ?_⟩
  · intro n'
    refine ⟨on, nc, ncard, memn, ?_, ?_, ?_, sur, ker, ker ▸ inferInstance, ?_, by decide, oa,
      ?_, ?_, ?_, ?_, lift, idx, nocomp, nosec⟩
    · have h : ∀ x : M, (∃ y : M, y ^ 2 = x) ↔ x = 1 ∨ x = mA ^ 2 ∨ x = mB ^ 2 := by decide
      exact h
    · rw [Nat.card_eq_fintype_card]; decide
    · intro g h1 h2 h3 h4
      have := big g h1 h2 h3 h4
      exact ⟨o4 g this.1 this.2.1, this.2.1, this.2.2⟩
    · rw [Nat.card_eq_fintype_card]; decide
    · intro g hg
      have := qa g hg
      exact ⟨this.1, o2 g this.2.1 this.2.2⟩
    · intro g h1 h2
      have := qb g h1 h2
      exact ⟨o4 _ this.1 this.2.1, o4 g this.2.2.1 this.2.2.2⟩
    · rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun q : QuaternionGroup 2 =>
        q ^ 2 = 1 ∧ q ≠ 1) (fun q => orderOf_eq_prime_iff)), Nat.card_eq_fintype_card]
      decide
    · rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun q : QuaternionGroup 2 =>
        q ^ 4 = 1 ∧ q ^ 2 ≠ 1) (fun q => ⟨fun h => ⟨h ▸ pow_orderOf_eq_one q, fun e => by
          have := orderOf_dvd_of_pow_eq_one e
          rw [h] at this
          omega⟩, fun h => o4 q h.1 h.2⟩)), Nat.card_eq_fintype_card]
      decide
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun q : Multiplicative (ZMod 8) =>
        q ^ 4 = 1 ∧ q ^ 2 ≠ 1) (fun q => ⟨fun h => ⟨h ▸ pow_orderOf_eq_one q, fun e => by
          have := orderOf_dvd_of_pow_eq_one e
          rw [h] at this
          omega⟩, fun h => o4 q h.1 h.2⟩)), Nat.card_eq_fintype_card]
      decide
    all_goals rw [Nat.card_eq_fintype_card]; decide
  · intro h
    exact nosec (h M (QuaternionGroup 2) psi sur lift)
  · intro G Q _ _ _ h15 π hπ hl
    exact fifteen_split h15 π hπ hl

/-- Atom `tech.split-with-a-section.false-generators-lift-to-their-orders.witness`: the object, the
false claim, no smaller witness, the step that breaks, and the group of order sixteen. -/
theorem splitWitness :
    (
    -- the object
    (Nat.card D = 8 ∧ orderOf (DihedralGroup.r 1 : D) = 4 ∧ orderOf (DihedralGroup.sr 0 : D) = 2 ∧
      (DihedralGroup.sr 0 : D) * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹ =
        (DihedralGroup.r 1)⁻¹ ∧
      (∀ g : D, g ∈ Z ↔ g = 1 ∨ g = DihedralGroup.r 2) ∧ Nat.card (D ⧸ Z) = 4 ∧
      (∀ q : D ⧸ Z, q ^ 2 = 1) ∧ Nonempty (D ⧸ Z ≃* V4) ∧
      xZ ≠ 1 ∧ yZ ≠ 1 ∧ xZ ≠ yZ ∧ Subgroup.closure ({xZ, yZ} : Set (D ⧸ Z)) = ⊤ ∧
      (∀ g : D, (QuotientGroup.mk g : D ⧸ Z) = xZ ↔
        g = DihedralGroup.sr 0 ∨ g = DihedralGroup.r 2 * DihedralGroup.sr 0) ∧
      (∀ g : D, (QuotientGroup.mk g : D ⧸ Z) = yZ ↔
        g = DihedralGroup.r 1 * DihedralGroup.sr 0 ∨
        g = DihedralGroup.r 3 * DihedralGroup.sr 0) ∧
      (∀ i : ZMod 4, orderOf (DihedralGroup.sr i : D) = 2) ∧
      orderOf xZ = 2 ∧ orderOf yZ = 2 ∧
      (∃ e : PresentedGroup vrels ≃* V4, e (PresentedGroup.of 0) = Multiplicative.ofAdd (0, 1) ∧
        e (PresentedGroup.of 1) = Multiplicative.ofAdd (1, 1)) ∧
      (∀ a b : Fin 2,
        let s' : D := DihedralGroup.r 1 ^ (2 * a.val) * DihedralGroup.sr 0
        let t' : D := DihedralGroup.r 1 ^ (2 * b.val + 1) * DihedralGroup.sr 0
        s' * t' = DihedralGroup.r 1 ^ (2 * (a.val : ℤ) - 2 * b.val - 1) ∧
        orderOf (s' * t') = 4 ∧ (s' * t') ^ 2 = DihedralGroup.r 2 ∧ (s' * t') ^ 2 ≠ 1) ∧
      (¬ ∃ s : D ⧸ Z →* D, ∀ q, QuotientGroup.mk' Z (s q) = q) ∧
      (∀ H : Subgroup D, ¬ IsComplement' Z H)) ∧
    -- the false claim, as stated, is false
    (¬ ∀ (G Q : Type) [Group G] [Group Q] (π : G →* Q), Function.Surjective π →
      ∀ S : Set Q, Subgroup.closure S = ⊤ → (∀ x ∈ S, ∃ g, π g = x ∧ orderOf g = orderOf x) →
      ∃ s : Q →* G, ∀ q, π (s q) = q) ∧
    -- no smaller witness
    (∀ (G Q : Type*) [Group G] [Group Q] [Finite G], Nat.card G ≤ 7 →
      ∀ π : G →* Q, Function.Surjective π → ∀ S : Set Q, Subgroup.closure S = ⊤ →
      (∀ x ∈ S, ∃ g, π g = x ∧ orderOf g = orderOf x) → ∃ s : Q →* G, ∀ q, π (s q) = q) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 7 → ∀ N : Subgroup G, N.Normal →
      (∀ H : Subgroup G, ¬ IsComplement' N H) →
      IsCyclic G ∧ Nat.card G = 4 ∧ Nat.card N = 2) ∧
    (∀ (G : Type*) [Group G], IsComplement' (⊥ : Subgroup G) ⊤ ∧ IsComplement' (⊤ : Subgroup G) ⊥) ∧
    (∀ p : ℕ, p = 5 ∨ p = 7 → ∀ H : Subgroup (Multiplicative (ZMod p)), H = ⊥ ∨ H = ⊤) ∧
    (∀ H K : Subgroup (Multiplicative (ZMod 6)), Nat.card H = 2 → Nat.card K = 3 →
      IsComplement' H K) ∧
    (∀ H K : Subgroup V4, Nat.card H = 2 → Nat.card K = 2 → H ≠ K → IsComplement' H K) ∧
    (∀ σ : Perm (Fin 3), σ.IsSwap → IsComplement' (alternatingGroup (Fin 3)) (zpowers σ)) ∧
    -- C4 over its subgroup of order 2
    (let N : Subgroup (Multiplicative (ZMod 4)) := zpowers (Multiplicative.ofAdd 2)
     Nat.card N = 2 ∧ Nat.card (Multiplicative (ZMod 4) ⧸ N) = 2 ∧
     (∀ H : Subgroup (Multiplicative (ZMod 4)), ¬ IsComplement' N H) ∧
     (∀ S : Set (Multiplicative (ZMod 4) ⧸ N), Subgroup.closure S = ⊤ →
        ∀ q : Multiplicative (ZMod 4) ⧸ N, q ≠ 1 → q ∈ S) ∧
     (∀ g : Multiplicative (ZMod 4), (QuotientGroup.mk g : _ ⧸ N) ≠ 1 ↔
        g = Multiplicative.ofAdd 1 ∨ g = Multiplicative.ofAdd 3) ∧
     orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 ∧
     orderOf (Multiplicative.ofAdd (3 : ZMod 4)) = 4) ∧
    -- testing every element would have caught the square
    ((∀ g : D, (QuotientGroup.mk g : D ⧸ Z) = QuotientGroup.mk (DihedralGroup.r 1) ↔
        g = DihedralGroup.r 1 ∨ g = DihedralGroup.r 3) ∧
      xZ * yZ = QuotientGroup.mk (DihedralGroup.r 1) ∧
      orderOf (DihedralGroup.r 1 : D) = 4 ∧ orderOf (DihedralGroup.r 3 : D) = 4 ∧
      orderOf (xZ * yZ) = 2)) ∧
    (
    (∃ e : P ≃* M, e pA = mA ∧ e pB = mB ∧
      Function.Bijective (fun p : Fin 4 × Fin 4 => pA ^ p.1.val * pB ^ p.2.val)) ∧
    Nat.card M = 16 ∧
    (mA ^ 4 = 1 ∧ mB ^ 4 = 1 ∧ mB * mA * mB⁻¹ = mA⁻¹ ∧
      mA ^ 2 ∈ center M ∧ mB ^ 2 ∈ center M) ∧
    (let n : M := mA ^ 2 * mB ^ 2
     orderOf n = 2 ∧ zpowers n ≤ center M ∧ Nat.card (zpowers n) = 2 ∧
     (∀ g : M, g ∈ zpowers n ↔ g = 1 ∨ g = n) ∧
     (∀ x : M, (∃ y, y ^ 2 = x) ↔ x = 1 ∨ x = mA ^ 2 ∨ x = mB ^ 2) ∧
     Nat.card {g : M // g ≠ 1 ∧ g ≠ mA ^ 2 ∧ g ≠ mB ^ 2 ∧ g ≠ n} = 12 ∧
     (∀ g : M, g ≠ 1 → g ≠ mA ^ 2 → g ≠ mB ^ 2 → g ≠ n →
        orderOf g = 4 ∧ g ^ 2 ≠ 1 ∧ g ^ 2 ≠ n) ∧
     -- the quotient by N, through a surjection onto Q8 with kernel N
     Function.Surjective psi ∧ psi.ker = zpowers n ∧ (zpowers n).Normal ∧
     Nat.card (QuaternionGroup 2) = 8 ∧
     psi (mA ^ 2) = psi (mB ^ 2) ∧ orderOf (psi (mA ^ 2)) = 2 ∧
     (∀ g : M, psi g = psi (mA ^ 2) → (g = mA ^ 2 ∨ g = mB ^ 2) ∧ orderOf g = 2) ∧
     (∀ g : M, psi g ≠ 1 → psi g ≠ psi (mA ^ 2) → orderOf (psi g) = 4 ∧ orderOf g = 4) ∧
     Nat.card {q : QuaternionGroup 2 // orderOf q = 2} = 1 ∧
     Nat.card {q : QuaternionGroup 2 // orderOf q = 4} = 6 ∧
     (∀ q : QuaternionGroup 2, ∃ g, psi g = q ∧ orderOf g = orderOf q) ∧
     (∀ H : Subgroup M, IsComplement' (zpowers n) H → H.index = 2) ∧
     (∀ H : Subgroup M, ¬ IsComplement' (zpowers n) H) ∧
     (¬ ∃ s : QuaternionGroup 2 →* M, ∀ q, psi (s q) = q)) ∧
    -- conjugates and squares of the normal forms, and the quotient itself
    ((∀ i j : Fin 4, mB ^ j.val * mA ^ i.val * (mB ^ j.val)⁻¹ =
        mA ^ ((-1 : ℤ) ^ j.val * i.val)) ∧
      (∀ i j : Fin 4, (mA ^ i.val * mB ^ j.val) ^ 2 =
        if j.val % 2 = 0 then mA ^ (2 * i.val) else mB ^ 2) ∧
      (∀ [(zpowers (mA ^ 2 * mB ^ 2)).Normal],
        Nonempty (M ⧸ zpowers (mA ^ 2 * mB ^ 2) ≃* QuaternionGroup 2))) ∧
    -- the other groups of order eight
    (Nat.card {x : Multiplicative (ZMod 8) // orderOf x = 4} = 2 ∧
     Nat.card {x : Multiplicative (ZMod 4 × ZMod 2) // x ^ 2 = 1 ∧ x ≠ 1} = 3 ∧
     Nat.card {x : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) // x ^ 2 = 1 ∧ x ≠ 1} = 7 ∧
     Nat.card {x : D // x ^ 2 = 1 ∧ x ≠ 1} = 5) ∧
    -- the claim with every element of the quotient is false
    (¬ ∀ (G Q : Type) [Group G] [Group Q] (π : G →* Q), Function.Surjective π →
      (∀ x : Q, ∃ g, π g = x ∧ orderOf g = orderOf x) → ∃ s : Q →* G, ∀ q, π (s q) = q) ∧
    -- its hypothesis is stronger than the one on a generating set
    (∀ (G Q : Type*) [Group G] [Group Q] (π : G →* Q),
      (∀ x : Q, ∃ g, π g = x ∧ orderOf g = orderOf x) →
      ∀ S : Set Q, ∀ x ∈ S, ∃ g, π g = x ∧ orderOf g = orderOf x) ∧
    -- no witness of order below sixteen
    (∀ (G Q : Type*) [Group G] [Group Q] [Finite G], Nat.card G ≤ 15 →
      ∀ π : G →* Q, Function.Surjective π →
      (∀ x : Q, ∃ g, π g = x ∧ orderOf g = orderOf x) → ∃ s : Q →* G, ∀ q, π (s q) = q)) := ⟨splitObject, splitEveryElement⟩

/-! ### The units modulo 16 -/

abbrev U16 := (ZMod 16)ˣ
abbrev U8 := (ZMod 8)ˣ
def rho : U16 →* U8 := ZMod.unitsMap (by norm_num : 8 ∣ 16)
def u3 : U16 := ⟨3, 11, by decide, by decide⟩
def u7 : U16 := ⟨7, 7, by decide, by decide⟩
def u9 : U16 := ⟨9, 9, by decide, by decide⟩
def u11 : U16 := ⟨11, 3, by decide, by decide⟩
def u15 : U16 := ⟨15, 15, by decide, by decide⟩
def v3 : U8 := ⟨3, 3, by decide, by decide⟩
def v5 : U8 := ⟨5, 5, by decide, by decide⟩
def v7 : U8 := ⟨7, 7, by decide, by decide⟩

lemma u8_cases : ∀ w : U8, w = 1 ∨ w = v3 ∨ w = v5 ∨ w = v7 := by decide

lemma u8_universal {H : Type*} [Group H] (u v : H) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (huv : u * v = v * u) : ∃! f : U8 →* H, f v3 = u ∧ f v7 = v := by
  classical
  have h35 : (v3 = 1) = False := by simp; decide
  have h51 : (v5 = 1) = False := by simp; decide
  have h71 : (v7 = 1) = False := by simp; decide
  have h53 : (v5 = v3) = False := by simp; decide
  have h73 : (v7 = v3) = False := by simp; decide
  have h75 : (v7 = v5) = False := by simp; decide
  let g : U8 → H := fun w =>
    if w = 1 then 1 else if w = v3 then u else if w = v7 then v else u * v
  have g1 : g 1 = 1 := if_pos rfl
  have g3 : g v3 = u := by simp only [g, h35, if_true, if_false]
  have g7 : g v7 = v := by simp only [g, h71, h73, if_true, if_false]
  have g5 : g v5 = u * v := by
    have h57 : (v5 = v7) = False := by simp; decide
    simp only [g, h51, h53, h57, if_false]
  have uu : u * u = 1 := by rwa [← pow_two]
  have vv : v * v = 1 := by rwa [← pow_two]
  have t : ∀ a b : U8, g (a * b) = g a * g b := by
    have m33 : v3 * v3 = 1 := by decide
    have m35 : v3 * v5 = v7 := by decide
    have m37 : v3 * v7 = v5 := by decide
    have m53 : v5 * v3 = v7 := by decide
    have m55 : v5 * v5 = 1 := by decide
    have m57 : v5 * v7 = v3 := by decide
    have m73 : v7 * v3 = v5 := by decide
    have m75 : v7 * v5 = v3 := by decide
    have m77 : v7 * v7 = 1 := by decide
    have e1 : u * (u * v) = v := by rw [← mul_assoc, uu, one_mul]
    have e2 : u * v * u = v := by rw [huv, mul_assoc, uu, mul_one]
    have e3 : u * v * (u * v) = 1 := by rw [← mul_assoc, e2, vv]
    have e4 : u * v * v = u := by rw [mul_assoc, vv, mul_one]
    have e5 : v * (u * v) = u := by rw [← mul_assoc, ← huv, e4]
    intro a b
    rcases u8_cases a with rfl | rfl | rfl | rfl <;>
      rcases u8_cases b with rfl | rfl | rfl | rfl <;>
      simp only [one_mul, mul_one, m33, m35, m37, m53, m55, m57, m73, m75, m77, g1, g3, g5, g7,
        uu, vv, e1, e2, e3, e4, e5, huv.symm]
  refine ⟨MonoidHom.mk' g t, ⟨g3, g7⟩, fun f ⟨f3, f7⟩ => MonoidHom.ext fun w => ?_⟩
  have m37 : v3 * v7 = v5 := by decide
  change f w = g w
  rcases u8_cases w with rfl | rfl | rfl | rfl
  · rw [map_one, g1]
  · rw [f3, g3]
  · rw [g5, ← m37, map_mul, f3, f7]
  · rw [f7, g7]

/-- Atom `x.tech.split-with-a-section.03.solution`. -/
theorem unitsSixteen :
    -- step 1 is correct
    (Function.Surjective rho ∧ (∀ g : U16, rho g = 1 ↔ g = 1 ∨ g = u9) ∧
      (∀ g : U16, (g : ZMod 16) = 1 ∨ (g : ZMod 16) = 3 ∨ (g : ZMod 16) = 5 ∨
        (g : ZMod 16) = 7 → ((rho g : U8) : ZMod 8).val = (g : ZMod 16).val) ∧
      (∀ g : U16, rho g = 1 ↔ (g : ZMod 16).val % 8 = 1)) ∧
    -- step 2 is correct
    ((∀ w : U8, w = 1 ∨ w = v3 ∨ w = v5 ∨ w = v7) ∧ orderOf v3 = 2 ∧ orderOf v7 = 2 ∧
      v3 * v7 = v5 ∧ (∀ a b : U8, a * b = b * a) ∧
      IsComplement' (zpowers v3) (zpowers v7) ∧
      (∀ (H : Type) [Group H] (u v : H), u ^ 2 = 1 → v ^ 2 = 1 → u * v = v * u →
        ∃! f : U8 →* H, f v3 = u ∧ f v7 = v)) ∧
    -- step 3 is a choice of lifts
    (rho u3 = v3 ∧ rho u7 = v7) ∧
    -- step 4 is wrong: the relations hold modulo 8 but not in U(16)
    (rho (u3 ^ 2) = 1 ∧ rho (u7 ^ 2) = 1 ∧ u3 * u7 = u7 * u3 ∧ u3 ^ 2 = u9 ∧ u3 ^ 2 ≠ 1 ∧
      u7 ^ 2 = 1) ∧
    -- no other lift of 3 repairs it
    ((∀ g : U16, rho g = v3 ↔ g = u3 ∨ g = u11) ∧ u11 ^ 2 = u9 ∧ u3 ^ 2 = u9) ∧
    (¬ ∃ s : U8 →* U16, ∀ q, rho (s q) = q) ∧ (∀ H : Subgroup U16, ¬ IsComplement' rho.ker H) ∧
    -- the inference of step 5 from a section is correct
    (∀ s : U8 →* U16, (∀ q, rho (s q) = q) →
      Function.Bijective (fun p : rho.ker × U8 => (p.1 : U16) * s p.2)) ∧
    -- the conclusion of the argument is false
    (orderOf u3 = 4 ∧ u3 ^ 2 = u9 ∧ u3 ^ 3 = u11 ∧ u3 ^ 4 = 1 ∧
      (∃ e : Multiplicative (ZMod 4) × Multiplicative (ZMod 2) ≃* U16,
        e (Multiplicative.ofAdd 1, 1) = u3 ∧ e (1, Multiplicative.ofAdd 1) = u15) ∧
      (∀ x : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), orderOf x ≠ 4) ∧
      ¬ Nonempty (U16 ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))) := by
  have o3 : orderOf u3 = 4 := by
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := u3) (by decide) (by decide)
    simpa using this
  have sur : Function.Surjective rho := by unfold Function.Surjective; decide
  have nosec : ¬ ∃ s : U8 →* U16, ∀ q, rho (s q) = q := by
    rintro ⟨s, hs⟩
    have h : ∀ g : U16, rho g = v3 → g ^ 2 ≠ 1 := by decide
    apply h (s v3) (hs v3)
    have : v3 ^ 2 = 1 := by decide
    rw [← map_pow, this, map_one]
  have ov3 : orderOf v3 = 2 := orderOf_eq_prime (by decide) (by decide)
  have ov7 : orderOf v7 = 2 := orderOf_eq_prime (by decide) (by decide)
  have no4 : ∀ x : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), orderOf x ≠ 4 := by
    intro x h
    have h2 : ∀ x : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
    have := orderOf_dvd_of_pow_eq_one (h2 x)
    rw [h] at this
    omega
  refine ⟨⟨sur, by decide, by decide, by decide⟩,
    ⟨u8_cases, ov3, ov7, by decide, mul_comm, ?_, fun H _ u v hu hv huv =>
      u8_universal u v hu hv huv⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide, mul_comm _ _, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, nosec, ?_, ?_, o3, by decide, by decide, by decide, ?_,
    no4, ?_⟩
  · apply isComplement'_of_card_mul_and_disjoint
    · rw [Nat.card_zpowers, Nat.card_zpowers, ov3, ov7, Nat.card_eq_fintype_card]; rfl
    · rw [disjoint_iff_inf_le]
      rintro w ⟨h1, h2⟩
      have m : ∀ (a : U8), orderOf a = 2 → ∀ w, w ∈ zpowers a → w = 1 ∨ w = a := by
        intro a ha w hw
        obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hw
        rw [← zpow_mod_orderOf, ha]
        rcases Int.emod_two_eq_zero_or_one k with h | h <;>
          rw [show ((2 : ℕ) : ℤ) = 2 from rfl, h]
        · exact Or.inl (zpow_zero _)
        · exact Or.inr (zpow_one _)
      rcases m v3 ov3 w h1 with rfl | rfl
      · exact one_mem _
      · rcases m v7 ov7 v3 h2 with h | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
  · intro H hH
    exact nosec (section_of_complement rho sur H hH)
  · intro s hs
    have hc := complement_of_section rho s hs
    constructor
    · rintro ⟨k, q⟩ ⟨k', q'⟩ h
      have hk : ∀ k : rho.ker, rho k = 1 := fun k => k.2
      have hq : q = q' := by
        have := congrArg rho h
        simpa only [map_mul, hk, hs, one_mul] using this
      subst hq
      exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
    · intro g
      refine ⟨(⟨g * (s (rho g))⁻¹, ?_⟩, rho g), by simp⟩
      change rho (g * (s (rho g))⁻¹) = 1
      rw [map_mul, map_inv, hs, mul_inv_cancel]
  · let f : Multiplicative (ZMod 4) × Multiplicative (ZMod 2) →* U16 :=
      MonoidHom.mk' (fun p => u3 ^ (p.1.toAdd : ZMod 4).val * u15 ^ (p.2.toAdd : ZMod 2).val)
        (by decide)
    have hf : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide, by decide⟩
    exact ⟨MulEquiv.ofBijective f hf, show f (Multiplicative.ofAdd 1, 1) = u3 by decide,
      show f (1, Multiplicative.ofAdd 1) = u15 by decide⟩
  · rintro ⟨e⟩
    exact no4 (e u3) ((MulEquiv.orderOf_eq e u3).trans o3)

/-! ### Double cosets -/

section Double
variable {G : Type*} [Group G]

def dc (H K : Subgroup G) (g : G) : Set G := {z | ∃ h ∈ H, ∃ k ∈ K, z = h * g * k}

abbrev conjK (K : Subgroup G) (g : G) : Subgroup G := K.map (MulAut.conj g).toMonoidHom

lemma mem_conjK (K : Subgroup G) (g x : G) : x ∈ conjK K g ↔ g⁻¹ * x * g ∈ K := by
  rw [conjK, mem_map_equiv]
  rfl

lemma fibre_iff (H K : Subgroup G) (g h k h1 k1 : G) (hh : h ∈ H) (hk : k ∈ K)
    (hh1 : h1 ∈ H) (hk1 : k1 ∈ K) :
    h1 * g * k1 = h * g * k ↔ ∃ x ∈ H ⊓ conjK K g, h1 = h * x ∧ k1 = g⁻¹ * x⁻¹ * g * k := by
  constructor
  · intro e
    have e1 : h⁻¹ * h1 = g * (k * k1⁻¹) * g⁻¹ := by
      calc h⁻¹ * h1 = h⁻¹ * (h1 * g * k1) * k1⁻¹ * g⁻¹ := by group
        _ = g * (k * k1⁻¹) * g⁻¹ := by rw [e]; group
    refine ⟨h⁻¹ * h1, mem_inf.2 ⟨mul_mem (inv_mem hh) hh1, ?_⟩, by group, ?_⟩
    · apply (mem_conjK _ _ _).2
      rw [e1, show g⁻¹ * (g * (k * k1⁻¹) * g⁻¹) * g = k * k1⁻¹ by group]
      exact mul_mem hk (inv_mem hk1)
    · rw [e1]; group
  · rintro ⟨x, _, rfl, rfl⟩
    group

lemma fibre_card (H K : Subgroup G) (g h k : G) (hh : h ∈ H) (hk : k ∈ K) :
    Nat.card {p : H × K // (p.1 : G) * g * p.2 = h * g * k} =
      Nat.card (H ⊓ conjK K g : Subgroup G) := by
  symm
  have mem : ∀ x ∈ H ⊓ conjK K g, h * x ∈ H ∧ g⁻¹ * x⁻¹ * g * k ∈ K := by
    intro x hx
    refine ⟨mul_mem hh hx.1, mul_mem ?_ hk⟩
    have := inv_mem ((mem_conjK _ _ _).1 hx.2)
    simpa [mul_assoc] using this
  refine Nat.card_congr (Equiv.ofBijective
    (fun x => ⟨(⟨h * x.1, (mem x.1 x.2).1⟩, ⟨g⁻¹ * x.1⁻¹ * g * k, (mem x.1 x.2).2⟩),
      (fibre_iff H K g h k _ _ hh hk (mem x.1 x.2).1 (mem x.1 x.2).2).2 ⟨x.1, x.2, rfl, rfl⟩⟩) ?_)
  constructor
  · intro x y e
    have := congrArg (fun p => (p.1.1 : G)) e
    exact Subtype.ext (mul_left_cancel this)
  · rintro ⟨⟨⟨h1, hh1⟩, ⟨k1, hk1⟩⟩, e⟩
    obtain ⟨x, hx, e1, e2⟩ := (fibre_iff H K g h k h1 k1 hh hk hh1 hk1).1 e
    refine ⟨⟨x, hx⟩, ?_⟩
    exact Subtype.ext (Prod.ext (Subtype.ext e1.symm) (Subtype.ext e2.symm))

lemma dc_card [Finite G] (H K : Subgroup G) (g : G) :
    (dc H K g).ncard * Nat.card (H ⊓ conjK K g : Subgroup G) = Nat.card H * Nat.card K := by
  let f : H × K → dc H K g := fun p => ⟨p.1 * g * p.2, p.1, p.1.2, p.2, p.2.2, rfl⟩
  have e : ∀ z : dc H K g, {p // f p = z} ≃ (H ⊓ conjK K g : Subgroup G) := by
    intro z
    apply Classical.choice
    obtain ⟨z, h, hh, k, hk, rfl⟩ := z
    have c := fibre_card H K g h k hh hk
    have c' : Nat.card {p // f p = ⟨h * g * k, h, hh, k, hk, rfl⟩} =
        Nat.card (H ⊓ conjK K g : Subgroup G) :=
      (Nat.card_congr (Equiv.subtypeEquivRight fun p => Subtype.ext_iff)).trans c
    exact Finite.card_eq.1 c'
  rw [← Nat.card_prod, ← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaEquivProdOfEquiv e).symm.trans (Equiv.sigmaFiberEquiv f))

end Double

lemma comm_small (G : Type*) [Group G] [Finite G] (h : Nat.card G < 6) (a b : G) :
    a * b = b * a := by
  have h0 : 0 < Nat.card G := Nat.card_pos
  have cyc : IsCyclic G → a * b = b * a := fun _ => by
    let := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  interval_cases hc : Nat.card G
  · have := (Nat.card_eq_one_iff_unique.1 hc).1
    exact congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact cyc (isCyclic_of_prime_card hc)
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact cyc (isCyclic_of_prime_card hc)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (G := G) (by rw [hc]; rfl)
    exact mul_comm a b
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact cyc (isCyclic_of_prime_card hc)

lemma dc_formula {G : Type*} [Group G] [Finite G] (H K : Subgroup G) (g : G) :
    (dc H K g).ncard = Nat.card H * Nat.card K / Nat.card (H ⊓ conjK K g : Subgroup G) :=
  (Nat.div_eq_of_eq_mul_left Nat.card_pos (dc_card H K g).symm).symm

lemma dc_abelian {G : Type*} [Group G] [Finite G] (H K : Subgroup G) (g : G)
    (h : ∀ a b : G, a * b = b * a) : conjK K g = K ∧
    (dc H K g).ncard = Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup G) := by
  have e : conjK K g = K := by
    ext x
    rw [mem_conjK, h g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨e, ?_⟩
  have := dc_formula H K g
  rwa [e] at this

abbrev S3 := Perm (Fin 3)

/-- Atom `tech.count-two-ways.false-double-coset-size.witness`. -/
theorem doubleCosetWitness :
    -- the object
    (let H : Subgroup S3 := zpowers (swap 0 1)
     let g : S3 := swap 0 2
     Nat.card S3 = 6 ∧ (¬ ∀ a b : S3, a * b = b * a) ∧ Nat.card H = 2 ∧
     Nat.card (H ⊓ H : Subgroup S3) = 2 ∧
     Nat.card H * Nat.card H / Nat.card (H ⊓ H : Subgroup S3) = 2 ∧
     dc H H g = {swap 0 2, swap 0 1 * swap 0 2, swap 0 2 * swap 0 1,
        swap 0 1 * swap 0 2 * swap 0 1} ∧
     swap 0 1 * swap 0 2 = (c[0, 2, 1] : S3) ∧ swap 0 2 * swap 0 1 = (c[0, 1, 2] : S3) ∧
     swap 0 1 * swap 0 2 * swap 0 1 = (swap 1 2 : S3) ∧ (dc H H g).ncard = 4 ∧
     -- the step that breaks, in the witness
     conjK H g = zpowers (swap 1 2) ∧ H ⊓ conjK H g = ⊥ ∧
     Nat.card H * Nat.card H / Nat.card (H ⊓ conjK H g : Subgroup S3) = 4) ∧
    -- the false claim, as stated
    (¬ ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G) (g : G),
        (dc H K g).ncard = Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup G)) ∧
    -- no smaller witness
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G) (g : G), (∀ a b : G, a * b = b * a) →
        conjK K g = K ∧
        (dc H K g).ncard = Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup G)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ (H K : Subgroup G) (g : G),
        (dc H K g).ncard = Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup G)) ∧
    -- the size of the fibres, in every finite group
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G) (g : G),
        (∀ h ∈ H, ∀ k ∈ K, ∀ h' ∈ H, ∀ k' ∈ K, h' * g * k' = h * g * k →
          h⁻¹ * h' = g * (k * k'⁻¹) * g⁻¹ ∧ h⁻¹ * h' ∈ H ⊓ conjK K g) ∧
        (∀ z ∈ dc H K g, Nat.card {p : H × K // (p.1 : G) * g * p.2 = z} =
          Nat.card (H ⊓ conjK K g : Subgroup G)) ∧
        (dc H K g).ncard =
          Nat.card H * Nat.card K / Nat.card (H ⊓ conjK K g : Subgroup G)) := by
  let H : Subgroup S3 := zpowers (swap 0 1)
  let g : S3 := swap 0 2
  have o : orderOf (swap 0 1 : S3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have memH : ∀ x : S3, x ∈ H ↔ x = 1 ∨ x = swap 0 1 := by
    intro x
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
      rw [← zpow_mod_orderOf, o]
      rcases Int.emod_two_eq_zero_or_one k with h | h <;> rw [show ((2 : ℕ) : ℤ) = 2 from rfl, h]
      · exact Or.inl (zpow_zero _)
      · exact Or.inr (zpow_one _)
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  have cH : Nat.card H = 2 := by rw [Nat.card_zpowers, o]
  have set : dc H H g = {swap 0 2, swap 0 1 * swap 0 2, swap 0 2 * swap 0 1,
      swap 0 1 * swap 0 2 * swap 0 1} := by
    ext z
    simp only [dc, Set.mem_setOf_eq, memH, Set.mem_insert_iff, Set.mem_singleton_iff, g]
    constructor
    · rintro ⟨h, (rfl | rfl), k, (rfl | rfl), rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp⟩
      · exact ⟨_, Or.inr rfl, 1, Or.inl rfl, by simp⟩
      · exact ⟨1, Or.inl rfl, _, Or.inr rfl, by simp⟩
      · exact ⟨_, Or.inr rfl, _, Or.inr rfl, rfl⟩
  have four : (dc H H g).ncard = 4 := by
    rw [set, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have conj : conjK H g = zpowers (swap 1 2) := by
    change (zpowers (swap 0 1 : S3)).map _ = _
    rw [MonoidHom.map_zpowers]
    exact congrArg zpowers (show g * swap 0 1 * g⁻¹ = swap 1 2 by decide)
  have bot : H ⊓ conjK H g = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    have h3 := (memH _).1 ((mem_conjK _ _ _).1 h2)
    rcases (memH x).1 h1 with rfl | rfl
    · exact one_mem _
    · exfalso
      revert h3
      decide
  have cS : Nat.card S3 = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  refine ⟨?_, ?_, fun G _ _ H K g h => dc_abelian H K g h,
    fun G _ _ hc H K g => (dc_abelian H K g (comm_small G hc)).2, ?_⟩
  · refine ⟨cS, by decide, cH, by rw [inf_idem, cH], by rw [inf_idem, cH], set, by decide,
      by decide, by decide, four, conj, bot, ?_⟩
    change Nat.card H * Nat.card H / Nat.card (H ⊓ conjK H g : Subgroup S3) = 4
    rw [bot, card_bot, cH]
  · intro h
    have := h S3 H H g
    rw [four, inf_idem, cH] at this
    omega
  · intro G _ _ H K g
    refine ⟨fun h hh k hk h' hh' k' hk' e => ?_, fun z hz => ?_, dc_formula H K g⟩
    · obtain ⟨x, hx, e1, e2⟩ := (fibre_iff H K g h k h' k' hh hk hh' hk').1 e
      have ex : h⁻¹ * h' = x := by rw [e1, inv_mul_cancel_left]
      exact ⟨by rw [ex, e2]; group, ex ▸ hx⟩
    · obtain ⟨h, hh, k, hk, rfl⟩ := hz
      exact fibre_card H K g h k hh hk

abbrev S4 := Perm (Fin 4)
abbrev K4 : Subgroup S4 := MulAction.stabilizer S4 (3 : Fin 4)

/-- Atom `x.tech.count-two-ways.09.solution`. -/
theorem stabiliserDoubleCosets :
    Nat.card S4 = 24 ∧ (∀ σ : S4, σ ∈ K4 ↔ σ 3 = 3) ∧ Nat.card K4 = 6 ∧
    Nat.card (K4 × K4) = 36 ∧
    -- step 1: the fibres
    (∀ g : S4, ∀ k ∈ K4, ∀ k' ∈ K4, ∀ k1 ∈ K4, ∀ k1' ∈ K4,
      (k1 * g * k1' = k * g * k' ↔
        ∃ x ∈ K4 ⊓ conjK K4 g, k1 = k * x ∧ k1' = g⁻¹ * x⁻¹ * g * k')) ∧
    (∀ g : S4, ∀ z ∈ dc K4 K4 g,
      Nat.card {p : K4 × K4 // (p.1 : S4) * g * p.2 = z} =
        Nat.card (K4 ⊓ conjK K4 g : Subgroup S4)) ∧
    (∀ g : S4, (dc K4 K4 g).ncard = 36 / Nat.card (K4 ⊓ conjK K4 g : Subgroup S4)) ∧
    -- step 2
    (∀ g ∈ K4, dc K4 K4 g = (K4 : Set S4) ∧ (dc K4 K4 g).ncard = 6) ∧
    (∀ g ∉ K4, g 3 ≠ 3 ∧ conjK K4 g = MulAction.stabilizer S4 (g 3) ∧
      (∀ σ : S4, σ ∈ K4 ⊓ conjK K4 g ↔ σ 3 = 3 ∧ σ (g 3) = g 3) ∧
      Nat.card (K4 ⊓ conjK K4 g : Subgroup S4) = 2 ∧ (dc K4 K4 g).ncard = 18) ∧
    -- two double cosets, of sizes 6 and 18
    (∃ A B : Set S4, A ≠ B ∧ A.ncard = 6 ∧ B.ncard = 18 ∧
      Set.range (fun g => dc K4 K4 g) = {A, B}) ∧
    (Set.range (fun g => dc K4 K4 g)).ncard = 2 := by
  have cS : Nat.card S4 = 24 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have cK : Nat.card K4 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have memK : ∀ σ : S4, σ ∈ K4 ↔ σ 3 = 3 := fun σ => Iff.rfl
  have size : ∀ g : S4, (dc K4 K4 g).ncard =
      36 / Nat.card (K4 ⊓ conjK K4 g : Subgroup S4) := by
    intro g
    have := dc_card K4 K4 g
    rw [cK] at this
    exact (Nat.div_eq_of_eq_mul_left Nat.card_pos this.symm).symm
  have inK : ∀ g ∈ K4, dc K4 K4 g = (K4 : Set S4) ∧ (dc K4 K4 g).ncard = 6 := by
    intro g hg
    have e : dc K4 K4 g = (K4 : Set S4) := by
      ext z
      constructor
      · rintro ⟨h, hh, k, hk, rfl⟩
        exact mul_mem (mul_mem hh hg) hk
      · intro hz
        exact ⟨z * g⁻¹, mul_mem hz (inv_mem hg), 1, one_mem _, by group⟩
    refine ⟨e, ?_⟩
    rw [e, ← Nat.card_coe_set_eq]
    exact cK
  have out : ∀ g ∉ K4, g 3 ≠ 3 ∧ conjK K4 g = MulAction.stabilizer S4 (g 3) ∧
      (∀ σ : S4, σ ∈ K4 ⊓ conjK K4 g ↔ σ 3 = 3 ∧ σ (g 3) = g 3) ∧
      Nat.card (K4 ⊓ conjK K4 g : Subgroup S4) = 2 ∧ (dc K4 K4 g).ncard = 18 := by
    intro g hg
    have h3 : g 3 ≠ 3 := hg
    have ec : conjK K4 g = MulAction.stabilizer S4 (g 3) :=
      (MulAction.stabilizer_smul_eq_stabilizer_map_conj g (3 : Fin 4)).symm
    have m : ∀ σ : S4, σ ∈ K4 ⊓ conjK K4 g ↔ σ 3 = 3 ∧ σ (g 3) = g 3 := by
      intro σ
      rw [ec]
      exact Iff.rfl
    have c2 : Nat.card (K4 ⊓ conjK K4 g : Subgroup S4) = 2 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight m), Nat.card_eq_fintype_card]
      have : ∀ j : Fin 4, j ≠ 3 → Fintype.card {σ : S4 // σ 3 = 3 ∧ σ j = j} = 2 := by decide
      exact this _ h3
    exact ⟨h3, ec, m, c2, by rw [size, c2]⟩
  obtain ⟨g0, hg0⟩ : ∃ g : S4, g ∉ K4 := ⟨swap 0 3, by rw [memK]; decide⟩
  have compl : ∀ g ∉ K4, dc K4 K4 g = (K4 : Set S4)ᶜ := by
    intro g hg
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro z ⟨h, hh, k, hk, rfl⟩ hz
      apply hg
      have := mul_mem (mul_mem (inv_mem hh) hz) (inv_mem hk)
      simpa [mul_assoc] using this
    · rw [(out g hg).2.2.2.2, Set.ncard_compl, cS, ← Nat.card_coe_set_eq]
      change 24 - Nat.card K4 ≤ 18
      omega
  have two : ∃ A B : Set S4, A ≠ B ∧ A.ncard = 6 ∧ B.ncard = 18 ∧
      Set.range (fun g => dc K4 K4 g) = {A, B} := by
    have hA := inK 1 (one_mem _)
    have hB := out g0 hg0
    refine ⟨dc K4 K4 1, dc K4 K4 g0, fun e => ?_, hA.2, hB.2.2.2.2, ?_⟩
    · have := congrArg Set.ncard e
      rw [hA.2, hB.2.2.2.2] at this
      omega
    · ext s
      constructor
      · rintro ⟨g, rfl⟩
        by_cases hg : g ∈ K4
        · exact Or.inl ((inK g hg).1.trans hA.1.symm)
        · exact Or.inr ((compl g hg).trans (compl g0 hg0).symm)
      · rintro (rfl | rfl)
        · exact ⟨1, rfl⟩
        · exact ⟨g0, rfl⟩
  refine ⟨cS, memK, cK, by rw [Nat.card_prod, cK], ?_, ?_, size, inK, out, two, ?_⟩
  · intro g k hk k' hk' k1 hk1 k1' hk1'
    exact fibre_iff K4 K4 g k k' k1 k1' hk hk' hk1 hk1'
  · rintro g z ⟨h, hh, k, hk, rfl⟩
    exact fibre_card K4 K4 g h k hh hk
  · obtain ⟨A, B, h, _, _, e⟩ := two
    rw [e, Set.ncard_pair h]

set_option maxRecDepth 20000

/-! ### The affine group of the line over `ZMod p` -/

def aff (p : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) (k : ZMod p) : Perm (ZMod p) where
  toFun x := c * x + k
  invFun y := (c⁻¹ : (ZMod p)ˣ) * (y - k)
  left_inv x := by
    change ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * ((c : ZMod p) * x + k - k) = x
    rw [add_sub_cancel_right, Units.inv_mul_cancel_left]
  right_inv y := by
    change (c : ZMod p) * (((c⁻¹ : (ZMod p)ˣ) : ZMod p) * (y - k)) + k = y
    rw [Units.mul_inv_cancel_left, sub_add_cancel]

lemma aff_apply (p : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) (k x : ZMod p) :
    aff p c k x = c * x + k := rfl

/-- The group of the maps `x ↦ c x + k` with `c ≠ 0`. -/
def F (p : ℕ) [Fact p.Prime] : Subgroup (Perm (ZMod p)) where
  carrier := Set.range (fun z : (ZMod p)ˣ × ZMod p => aff p z.1 z.2)
  one_mem' := ⟨(1, 0), by ext x; simp [aff_apply]⟩
  mul_mem' := by
    rintro _ _ ⟨⟨c, k⟩, rfl⟩ ⟨⟨c', k'⟩, rfl⟩
    refine ⟨(c * c', c * k' + k), ?_⟩
    ext x
    simp [aff_apply, Perm.mul_apply]; ring
  inv_mem' := by
    rintro _ ⟨⟨c, k⟩, rfl⟩
    refine ⟨(c⁻¹, -((c⁻¹ : (ZMod p)ˣ) * k)), ?_⟩
    ext x
    change _ = (c⁻¹ : (ZMod p)ˣ) * (x - k)
    simp only [aff_apply]; ring

lemma mem_F (p : ℕ) [Fact p.Prime] (f : Perm (ZMod p)) :
    f ∈ F p ↔ ∃ c k : ZMod p, c ≠ 0 ∧ ∀ x, f x = c * x + k := by
  constructor
  · rintro ⟨⟨c, k⟩, rfl⟩
    exact ⟨c, k, c.ne_zero, fun _ => rfl⟩
  · rintro ⟨c, k, hc, h⟩
    exact ⟨(Units.mk0 c hc, k), Equiv.ext fun x => (h x).symm⟩

lemma sharp (p : ℕ) [Fact p.Prime] (x1 x2 y1 y2 : ZMod p) (hx : x1 ≠ x2) (hy : y1 ≠ y2) :
    (∀ c k : ZMod p, (c * x1 + k = y1 ∧ c * x2 + k = y2) ↔
      c = (y1 - y2) * (x1 - x2)⁻¹ ∧ k = y1 - c * x1) ∧
    (y1 - y2) * (x1 - x2)⁻¹ ≠ 0 ∧
    ∃! f : Perm (ZMod p), f ∈ F p ∧ f x1 = y1 ∧ f x2 = y2 := by
  have hx' : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have h1 : ∀ c k : ZMod p, (c * x1 + k = y1 ∧ c * x2 + k = y2) ↔
      c = (y1 - y2) * (x1 - x2)⁻¹ ∧ k = y1 - c * x1 := by
    intro c k
    constructor
    · rintro ⟨e1, e2⟩
      refine ⟨?_, by rw [← e1]; ring⟩
      rw [← e1, ← e2, show c * x1 + k - (c * x2 + k) = c * (x1 - x2) by ring,
        mul_inv_cancel_right₀ hx']
    · rintro ⟨e1, e2⟩
      have hc : c * (x1 - x2) = y1 - y2 := by rw [e1, inv_mul_cancel_right₀ hx']
      exact ⟨by rw [e2]; ring, by rw [e2]; linear_combination -hc⟩
  have h2 : (y1 - y2) * (x1 - x2)⁻¹ ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 hy) (inv_ne_zero hx')
  refine ⟨h1, h2, ?_⟩
  set c := (y1 - y2) * (x1 - x2)⁻¹ with hc
  have e := (h1 c (y1 - c * x1)).2 ⟨rfl, rfl⟩
  refine ⟨aff p (Units.mk0 c h2) (y1 - c * x1), ⟨⟨(_, _), rfl⟩, e.1, e.2⟩, ?_⟩
  rintro f ⟨hf, f1, f2⟩
  obtain ⟨c', k', _, h⟩ := (mem_F p f).1 hf
  obtain ⟨ec, ek⟩ := (h1 c' k').1 ⟨(h x1).symm.trans f1, (h x2).symm.trans f2⟩
  ext x
  rw [h, ek, ec]
  rfl

/-- Atom `x.grp.zoo.small-nonabelian-semidirect-products.12.solution`. -/
theorem affineSharplyTransitive :
    (∀ f : Perm (ZMod 5), f ∈ F 5 ↔ ∃ c k : ZMod 5, c ≠ 0 ∧ ∀ x, f x = c * x + k) ∧
    (∀ x1 x2 y1 y2 : ZMod 5, x1 ≠ x2 → y1 ≠ y2 →
      (∀ c k : ZMod 5, (c * x1 + k = y1 ∧ c * x2 + k = y2) ↔
        c = (y1 - y2) * (x1 - x2)⁻¹ ∧ k = y1 - c * x1) ∧
      (y1 - y2) * (x1 - x2)⁻¹ ≠ 0 ∧
      ∃! f : Perm (ZMod 5), f ∈ F 5 ∧ f x1 = y1 ∧ f x2 = y2) ∧
    -- the action on ordered pairs of distinct elements
    Nat.card {z : ZMod 5 × ZMod 5 // z.1 ≠ z.2} = 5 * 4 ∧
    (∀ P Q : {z : ZMod 5 × ZMod 5 // z.1 ≠ z.2},
      ∃ f ∈ F 5, f P.1.1 = Q.1.1 ∧ f P.1.2 = Q.1.2) ∧
    (∀ P : {z : ZMod 5 × ZMod 5 // z.1 ≠ z.2}, ∀ f ∈ F 5,
      f P.1.1 = P.1.1 → f P.1.2 = P.1.2 → f = 1) ∧
    Nat.card (F 5) = 20 ∧
    -- every prime
    (∀ (p : ℕ) [Fact p.Prime], Nat.card (F p) = p * (p - 1) ∧
      (∀ f : Perm (ZMod p), f ∈ F p ↔ ∃ c k : ZMod p, c ≠ 0 ∧ ∀ x, f x = c * x + k) ∧
      (∀ x1 x2 y1 y2 : ZMod p, x1 ≠ x2 → y1 ≠ y2 →
        ∃! f : Perm (ZMod p), f ∈ F p ∧ f x1 = y1 ∧ f x2 = y2)) := by
  have pairs : ∀ (p : ℕ) [Fact p.Prime],
      Nat.card {z : ZMod p × ZMod p // z.1 ≠ z.2} = p * (p - 1) := by
    intro p _
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : (Finset.univ.filter fun z : ZMod p × ZMod p => z.1 ≠ z.2) = Finset.univ.offDiag := by
      ext z; simp
    rw [this, Finset.offDiag_card, Finset.card_univ, ZMod.card, Nat.mul_sub_one]
  have card : ∀ (p : ℕ) [Fact p.Prime], Nat.card (F p) = p * (p - 1) := by
    intro p _
    rw [← pairs p]
    have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
    have hf : ∀ f : F p, (f : Perm (ZMod p)) 0 ≠ (f : Perm (ZMod p)) 1 :=
      fun f h => h01 ((f : Perm (ZMod p)).injective h)
    refine Nat.card_congr (Equiv.ofBijective (fun f : F p =>
      (⟨((f : Perm (ZMod p)) 0, (f : Perm (ZMod p)) 1), hf f⟩ :
        {z : ZMod p × ZMod p // z.1 ≠ z.2})) ⟨?_, ?_⟩)
    · intro f g e
      have e' := congrArg Subtype.val e
      have e1 : (f : Perm (ZMod p)) 0 = (g : Perm (ZMod p)) 0 := congrArg Prod.fst e'
      have e2 : (f : Perm (ZMod p)) 1 = (g : Perm (ZMod p)) 1 := congrArg Prod.snd e'
      have u := (sharp p 0 1 _ _ h01 (hf f)).2.2
      exact Subtype.ext (u.unique ⟨f.2, rfl, rfl⟩ ⟨g.2, e1.symm, e2.symm⟩)
    · rintro ⟨⟨y1, y2⟩, hy⟩
      obtain ⟨f, ⟨hfm, f1, f2⟩, _⟩ := (sharp p 0 1 y1 y2 h01 hy).2.2
      exact ⟨⟨f, hfm⟩, Subtype.ext (Prod.ext f1 f2)⟩
  refine ⟨mem_F 5, fun x1 x2 y1 y2 hx hy => sharp 5 x1 x2 y1 y2 hx hy, pairs 5, ?_, ?_, card 5,
    fun p _ => ⟨card p, mem_F p, fun x1 x2 y1 y2 hx hy => (sharp p x1 x2 y1 y2 hx hy).2.2⟩⟩
  · intro P Q
    obtain ⟨f, ⟨hfm, f1, f2⟩, _⟩ := (sharp 5 _ _ _ _ P.2 Q.2).2.2
    exact ⟨f, hfm, f1, f2⟩
  · intro P f hf e1 e2
    have u := (sharp 5 _ _ _ _ P.2 P.2).2.2
    exact u.unique ⟨hf, e1, e2⟩ ⟨one_mem _, rfl, rfl⟩

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

def mk5 (c : (ZMod 5)ˣ) (k : ZMod 5) : F 5 := ⟨aff 5 c k, (c, k), rfl⟩

lemma mk5_surj (g : F 5) : ∃ c k, g = mk5 c k := by
  obtain ⟨_, ⟨c, k⟩, rfl⟩ := g
  exact ⟨c, k, rfl⟩

def dih : DihedralGroup 5 →* F 5 :=
  MonoidHom.mk' (fun d => match d with
    | .r i => mk5 1 i
    | .sr i => mk5 (-1) (-(i : ZMod 5))) (by decide)

/-- Atom `x.grp.zoo.small-nonabelian-semidirect-products.06.solution`. -/
theorem affineFiveSubgroups :
    (∀ f : Perm (ZMod 5), f ∈ F 5 ↔ ∃ c k : ZMod 5, c ≠ 0 ∧ ∀ x, f x = c * x + k) ∧
    Nat.card (F 5) = 20 ∧
    -- (a) true: the ten maps x ↦ ±x + k
    (∃ T : Subgroup (F 5), Nat.card T = 10 ∧
      (∀ g : F 5, g ∈ T ↔ ∃ k : ZMod 5,
        (∀ x, (g : Perm (ZMod 5)) x = x + k) ∨ (∀ x, (g : Perm (ZMod 5)) x = -x + k)) ∧
      (∃ r s : F 5, r ∈ T ∧ s ∈ T ∧ (∀ x, (r : Perm (ZMod 5)) x = x + 1) ∧
        (∀ x, (s : Perm (ZMod 5)) x = -x) ∧ orderOf r = 5 ∧ orderOf s = 2 ∧ s * r * s⁻¹ = r⁻¹) ∧
      Nonempty (T ≃* DihedralGroup 5)) ∧
    -- (b) false
    (¬ ∃ H : Subgroup (F 5), Nonempty (H ≃* Multiplicative (ZMod 10))) ∧
    (∀ n : ℕ, (∃ g : F 5, orderOf g = n) ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 5) ∧
    -- (c) false
    (¬ ∃ H : Subgroup (F 5), Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
    (Nat.card {a : Multiplicative (ZMod 2 × ZMod 2) // a ^ 2 = 1 ∧ a ≠ 1} = 3 ∧
      ∀ a b : Multiplicative (ZMod 2 × ZMod 2), a ≠ 1 → b ≠ 1 → a ≠ b →
        a * b ≠ 1 ∧ a * b ≠ a ∧ a * b ≠ b) ∧
    (∀ g : F 5, orderOf g = 2 ↔ ∃ k : ZMod 5, ∀ x, (g : Perm (ZMod 5)) x = -x + k) ∧
    (∀ (g h : F 5) (k k' : ZMod 5), (∀ x, (g : Perm (ZMod 5)) x = -x + k) →
      (∀ x, (h : Perm (ZMod 5)) x = -x + k') →
      (∀ x, ((g * h : F 5) : Perm (ZMod 5)) x = x + (k - k')) ∧ (k ≠ k' → orderOf (g * h) = 5)) ∧
    (∀ H : Subgroup (F 5), Nat.card H = 4 → ∀ g h : F 5, g ∈ H → h ∈ H →
      orderOf g = 2 → orderOf h = 2 → g = h) ∧
    (∀ H K : Subgroup (F 5), Nat.card H = 4 → Nat.card K = 4 →
      ∃ g : F 5, K = H.map (MulAut.conj g).toMonoidHom) ∧
    (∃ m : F 5, (∀ x, (m : Perm (ZMod 5)) x = 2 * x) ∧ Nat.card (zpowers m) = 4) ∧
    (∀ H : Subgroup (F 5), Nat.card H = 4 → IsCyclic H) := by
  have c20 : Nat.card (F 5) = 20 := (affineSharplyTransitive).2.2.2.2.2.1
  have r5 : orderOf (mk5 1 1) = 5 := orderOf_eq_prime (by decide) (by decide)
  have s2 : orderOf (mk5 (-1) 0) = 2 := orderOf_eq_prime (by decide) (by decide)
  have inj : Function.Injective dih := by unfold Function.Injective; decide
  have neg : ∀ c : (ZMod 5)ˣ, ∀ k, (mk5 c k) ^ 2 = 1 → mk5 c k ≠ 1 → c = -1 := by decide
  have ord2 : ∀ g : F 5, orderOf g = 2 ↔ ∃ k : ZMod 5, ∀ x, (g : Perm (ZMod 5)) x = -x + k := by
    intro g
    rw [orderOf_eq_prime_iff]
    obtain ⟨c, k, rfl⟩ := mk5_surj g
    constructor
    · rintro ⟨h1, h2⟩
      have := neg c k h1 h2
      subst this
      exact ⟨k, fun x => by change (-1 : ZMod 5) * x + k = _; ring⟩
    · rintro ⟨k', h⟩
      have h' : ∀ k' : ZMod 5, ∀ c : (ZMod 5)ˣ, ∀ k : ZMod 5,
          (∀ x, (c : ZMod 5) * x + k = -x + k') → (mk5 c k) ^ 2 = 1 ∧ mk5 c k ≠ 1 := by decide
      exact h' k' c k h
  have prod : ∀ (g h : F 5) (k k' : ZMod 5), (∀ x, (g : Perm (ZMod 5)) x = -x + k) →
      (∀ x, (h : Perm (ZMod 5)) x = -x + k') →
      (∀ x, ((g * h : F 5) : Perm (ZMod 5)) x = x + (k - k')) ∧
      (k ≠ k' → orderOf (g * h) = 5) := by
    intro g h k k' hg hh
    have e : ∀ x, ((g * h : F 5) : Perm (ZMod 5)) x = x + (k - k') := by
      intro x
      change (g : Perm (ZMod 5)) ((h : Perm (ZMod 5)) x) = _
      rw [hh, hg]; ring
    refine ⟨e, fun hne => ?_⟩
    have egh : g * h = mk5 1 (k - k') := Subtype.ext (Equiv.ext fun x => by
      rw [e]
      change x + (k - k') = ((1 : (ZMod 5)ˣ) : ZMod 5) * x + (k - k')
      rw [Units.val_one, one_mul])
    have t : ∀ d : ZMod 5, d ≠ 0 → (mk5 1 d) ^ 5 = 1 ∧ mk5 1 d ≠ 1 := by decide
    rw [egh]
    obtain ⟨h1, h2⟩ := t _ (sub_ne_zero.2 hne)
    exact orderOf_eq_prime h1 h2
  have no2 : ∀ H : Subgroup (F 5), Nat.card H = 4 → ∀ g h : F 5, g ∈ H → h ∈ H →
      orderOf g = 2 → orderOf h = 2 → g = h := by
    intro H hH g h hg hh og oh
    obtain ⟨k, ek⟩ := (ord2 g).1 og
    obtain ⟨k', ek'⟩ := (ord2 h).1 oh
    by_cases hk : k = k'
    · exact Subtype.ext (Equiv.ext fun x => by rw [ek, ek', hk])
    · have o5 := (prod g h k k' ek ek').2 hk
      have := orderOf_dvd_natCard (⟨g * h, mul_mem hg hh⟩ : H)
      rw [orderOf_mk, o5, hH] at this
      omega
  have m4 : orderOf (mk5 (Units.mk0 2 (by decide)) 0) = 4 := by
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := mk5 (Units.mk0 2 (by decide)) 0)
      (by decide) (by decide)
    simpa using this
  have conj : ∀ H K : Subgroup (F 5), Nat.card H = 4 → Nat.card K = 4 →
      ∃ g : F 5, K = H.map (MulAut.conj g).toMonoidHom := by
    intro H K hH hK
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hf : (Nat.card (F 5)).factorization 2 = 2 := by
      rw [c20, show 20 = 2 ^ 2 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 5)]
    let P : Sylow 2 (F 5) := Sylow.ofCard H (by rw [hH, hf]; rfl)
    let Q : Sylow 2 (F 5) := Sylow.ofCard K (by rw [hK, hf]; rfl)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (F 5) P Q
    refine ⟨g, ?_⟩
    have := congrArg (fun S : Sylow 2 (F 5) => (S : Subgroup (F 5))) hg
    exact this.symm
  refine ⟨mem_F 5, c20, ?_, ?_, ?_, ?_, ⟨by rw [Nat.card_eq_fintype_card]; decide, fun a b h1 h2 h3 => by
      have h : ∀ a b : Multiplicative (ZMod 2 × ZMod 2), a = 1 ∨ b = 1 ∨ a = b ∨
          (a * b ≠ 1 ∧ a * b ≠ a ∧ a * b ≠ b) := by decide
      exact (((h a b).resolve_left h1).resolve_left h2).resolve_left h3⟩,
    ord2, prod, no2, conj, ?_, ?_⟩
  · refine ⟨dih.range, ?_, ?_, ?_, ⟨(MonoidHom.ofInjective inj).symm⟩⟩
    · rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, DihedralGroup.nat_card]
    · intro g
      obtain ⟨c, k, rfl⟩ := mk5_surj g
      have h : ∀ c : (ZMod 5)ˣ, ∀ k : ZMod 5, (∃ d, dih d = mk5 c k) ↔
          ∃ j : ZMod 5, (∀ x, (c : ZMod 5) * x + k = x + j) ∨
            (∀ x, (c : ZMod 5) * x + k = -x + j) := by decide
      exact h c k
    · refine ⟨mk5 1 1, mk5 (-1) 0, ⟨DihedralGroup.r 1, rfl⟩, ⟨DihedralGroup.sr 0, ?_⟩, ?_, ?_, r5,
        s2, by decide⟩
      · decide
      · intro x
        change ((1 : (ZMod 5)ˣ) : ZMod 5) * x + 1 = x + 1
        rw [Units.val_one, one_mul]
      · intro x
        change ((-1 : (ZMod 5)ˣ) : ZMod 5) * x + 0 = -x
        rw [Units.val_neg, Units.val_one]; ring
  · rintro ⟨H, ⟨e⟩⟩
    have o10 : orderOf ((e.symm (Multiplicative.ofAdd 1) : H) : F 5) = 10 := by
      rw [orderOf_coe, MulEquiv.orderOf_eq, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have h : ∀ c : (ZMod 5)ˣ, ∀ k : ZMod 5, (mk5 c k) ^ 4 = 1 ∨ (mk5 c k) ^ 5 = 1 := by decide
    obtain ⟨c, k, ec⟩ := mk5_surj ((e.symm (Multiplicative.ofAdd 1) : H) : F 5)
    rw [ec] at o10
    rcases h c k with h | h
    all_goals
      have := orderOf_dvd_of_pow_eq_one h
      rw [o10] at this
      omega
  · intro n
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨c, k, rfl⟩ := mk5_surj g
      have h : ∀ c : (ZMod 5)ˣ, ∀ k : ZMod 5, (mk5 c k) ^ 4 = 1 ∨ (mk5 c k) ^ 5 = 1 := by decide
      rcases h c k with h | h
      · have hd : orderOf (mk5 c k) ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one h
        obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
        rw [e]
        interval_cases j <;> simp
      · have hd := orderOf_dvd_of_pow_eq_one h
        rcases (Nat.dvd_prime Nat.prime_five).1 hd with e | e <;> simp [e]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, orderOf_one⟩
      · exact ⟨_, s2⟩
      · exact ⟨_, m4⟩
      · exact ⟨_, r5⟩
  · rintro ⟨H, ⟨e⟩⟩
    have hH : Nat.card H = 4 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; rfl
    have o : ∀ v : Multiplicative (ZMod 2 × ZMod 2), v ^ 2 = 1 → v ≠ 1 →
        orderOf ((e.symm v : H) : F 5) = 2 := by
      intro v h1 h2
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [orderOf_coe, MulEquiv.orderOf_eq]
      exact orderOf_eq_prime h1 h2
    have := no2 H hH _ _ (e.symm (Multiplicative.ofAdd (1, 0))).2
      (e.symm (Multiplicative.ofAdd (0, 1))).2 (o _ (by decide) (by decide))
      (o _ (by decide) (by decide))
    have := e.symm.injective (Subtype.ext this)
    exact absurd this (by decide)
  · refine ⟨mk5 (Units.mk0 2 (by decide)) 0, fun x => ?_, by rw [Nat.card_zpowers, m4]⟩
    change (2 : ZMod 5) * x + 0 = 2 * x
    rw [add_zero]
  · intro H hH
    obtain ⟨g, hg⟩ := conj (zpowers (mk5 (Units.mk0 2 (by decide)) 0)) H
      (by rw [Nat.card_zpowers, m4]) hH
    rw [MonoidHom.map_zpowers] at hg
    rw [hg]
    infer_instance

/-! ### Subgroup orders of S5 -/

abbrev S5 := Perm (Fin 5)
abbrev A5 := alternatingGroup (Fin 5)

/-- A finite set of products that is closed under multiplication is the subgroup generated. -/
lemma card_two (a b : S5) (m n N : ℕ) (hm : 0 < m) (hn : 0 < n)
    (S : Finset S5) (hS : S = (Finset.univ : Finset (Fin m × Fin n)).image
      (fun p => a ^ p.1.val * b ^ p.2.val))
    (ha : a ∈ S) (hb : b ∈ S) (h1 : (1 : S5) ∈ S) (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (hN : S.card = N) : Nat.card (Subgroup.closure ({a, b} : Set S5)) = N := by
  have e : (Subgroup.closure ({a, b} : Set S5) : Set S5) = S := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx' : x ∈ (Subgroup.closure ({a, b} : Set S5)).toSubmonoid := hx
      rw [Subgroup.closure_toSubmonoid_of_isOfFinOrder (fun _ _ => isOfFinOrder_of_finite _)] at hx'
      have : Submonoid.closure ({a, b} : Set S5) ≤
          { carrier := (S : Set S5), one_mem' := h1,
            mul_mem' := fun {u v} hu hv => hmul u hu v hv } := by
        rw [Submonoid.closure_le]
        rintro y (rfl | rfl)
        · exact ha
        · exact hb
      exact this hx'
    · intro x hx
      rw [hS] at hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hx
      exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
        (pow_mem (Subgroup.subset_closure (by simp)) _)
  change Nat.card (Subgroup.closure ({a, b} : Set S5) : Set S5) = N
  rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset, hN]

/-- Atom `x.grp.zoo.a5-and-s5.12.solution`. -/
theorem symmetricFiveSubgroupOrders :
    Nat.card S5 = 120 ∧
    -- the answer
    (∀ d : ℕ, d ∣ 120 → ((∃ H : Subgroup S5, Nat.card H = d) ↔ d ≠ 15 ∧ d ≠ 30 ∧ d ≠ 40)) ∧
    (∀ d : ℕ, d ∣ 120 → d ≠ 15 → d ≠ 30 → d ≠ 40 →
      d ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12, 20, 24, 60, 120} : Finset ℕ)) ∧
    -- the listed subgroups
    Nat.card (⊥ : Subgroup S5) = 1 ∧
    Nat.card (zpowers (swap 0 1 : S5)) = 2 ∧
    Nat.card (zpowers (c[0, 1, 2] : S5)) = 3 ∧
    Nat.card (zpowers (c[0, 1, 2, 3] : S5)) = 4 ∧
    Nat.card (zpowers (c[0, 1, 2, 3, 4] : S5)) = 5 ∧
    Nat.card (zpowers (c[0, 1, 2] * swap 3 4 : S5)) = 6 ∧
    (let Q : Subgroup S5 := Subgroup.closure {c[0, 1, 2, 3], swap 0 2}
     Nat.card Q = 8 ∧ Q ≤ MulAction.stabilizer S5 (4 : Fin 5)) ∧
    (let T : Subgroup S5 := Subgroup.closure {c[0, 1, 2, 3, 4], swap 1 4 * swap 2 3}
     Nat.card T = 10 ∧ Nonempty (T ≃* DihedralGroup 5)) ∧
    Nat.card (MulAction.stabilizer S5 (4 : Fin 5) ⊓ A5 : Subgroup S5) = 12 ∧
    Nat.card (Subgroup.closure ({c[0, 1, 2, 3, 4], c[1, 2, 4, 3]} : Set S5)) = 20 ∧
    Nat.card (MulAction.stabilizer S5 (4 : Fin 5)) = 24 ∧
    Nat.card A5 = 60 ∧ Nat.card (⊤ : Subgroup S5) = 120 ∧
    -- no order 15
    (∀ (G : Type) [Group G] [Finite G], Nat.card G = 15 → IsCyclic G) ∧
    (∀ g : S5, orderOf g ≤ 6) ∧
    (∀ H : Subgroup S5, Nat.card H ≠ 15) ∧
    -- no order 30
    (∀ H : Subgroup S5, (A5.subgroupOf H).index = 1 ∨ (A5.subgroupOf H).index = 2) ∧
    (∀ H : Subgroup S5, Nat.card H = 30 →
      Nat.card (H ⊓ A5 : Subgroup S5) = 30 ∨ Nat.card (H ⊓ A5 : Subgroup S5) = 15) ∧
    (∀ K : Subgroup A5, Nat.card K ≠ 15 ∧ Nat.card K ≠ 30) ∧
    (∀ H : Subgroup S5, Nat.card H ≠ 30) ∧
    -- no order 40
    (∀ K : Subgroup S5, K.Normal ↔ K = ⊥ ∨ K = A5 ∨ K = ⊤) ∧
    (∀ H : Subgroup S5, Nat.card H = 40 → H.index = 3 ∧
      (MulAction.toPermHom S5 (S5 ⧸ H)).ker ≤ H ∧
      Nat.card (MulAction.toPermHom S5 (S5 ⧸ H)).range ≤ 6 ∧
      20 ≤ Nat.card (MulAction.toPermHom S5 (S5 ⧸ H)).ker ∧
      ((MulAction.toPermHom S5 (S5 ⧸ H)).ker = A5 ∨
        (MulAction.toPermHom S5 (S5 ⧸ H)).ker = ⊤)) ∧
    (∀ H : Subgroup S5, Nat.card H ≠ 40) := by
  have c120 : Nat.card S5 = 120 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have c60 : Nat.card A5 = 60 := by rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have normal : ∀ K : Subgroup S5, K.Normal ↔ K = ⊥ ∨ K = A5 ∨ K = ⊤ :=
    Arche.Lessons.Astra.ZooA5AndS52.Five.certificate.1
  have miss : ∀ K : Subgroup A5, Nat.card K ≠ 15 ∧ Nat.card K ≠ 30 := fun K =>
    have h := Arche.Lessons.Astra.ZooA5AndS51.Missing.elements.2.2 K
    ⟨h.1, h.2.2⟩
  have c15 : ∀ (G : Type) [Group G] [Finite G], Nat.card G = 15 → IsCyclic G :=
    fun G _ _ h => Arche.Lessons.Foundations.MixedSheet.cyclicAtCardinalityFifteen h
  have ords : ∀ g : S5, orderOf g ≤ 6 := by
    intro g
    have h : ∀ g : S5, g ^ 4 = 1 ∨ g ^ 5 = 1 ∨ g ^ 6 = 1 := by decide
    rcases h g with h | h | h
    · exact le_trans (orderOf_le_of_pow_eq_one (by norm_num) h) (by norm_num)
    · exact le_trans (orderOf_le_of_pow_eq_one (by norm_num) h) (by norm_num)
    · exact orderOf_le_of_pow_eq_one (by norm_num) h
  have n15 : ∀ H : Subgroup S5, Nat.card H ≠ 15 := by
    intro H h
    have := c15 H h
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    have := ords g
    rw [orderOf_coe, hg, h] at this
    omega
  have idx : ∀ H : Subgroup S5, (A5.subgroupOf H).index = 1 ∨ (A5.subgroupOf H).index = 2 := by
    intro H
    have h2 : A5.index = 2 := alternatingGroup.index_eq_two
    have : A5.relIndex H ∣ 2 := h2 ▸ Subgroup.relIndex_dvd_index_of_normal A5 H
    exact (Nat.dvd_prime Nat.prime_two).1 this
  have half : ∀ H : Subgroup S5, Nat.card H = 30 →
      Nat.card (H ⊓ A5 : Subgroup S5) = 30 ∨ Nat.card (H ⊓ A5 : Subgroup S5) = 15 := by
    intro H h
    have m := (A5.subgroupOf H).card_mul_index
    have e : Nat.card (A5.subgroupOf H) = Nat.card (H ⊓ A5 : Subgroup S5) := by
      rw [← Subgroup.inf_subgroupOf_left]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    rw [e, h] at m
    rcases idx H with i | i <;> rw [i] at m <;> omega
  have n30 : ∀ H : Subgroup S5, Nat.card H ≠ 30 := by
    intro H h
    have e : Nat.card ((H ⊓ A5).subgroupOf A5) = Nat.card (H ⊓ A5 : Subgroup S5) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
    obtain ⟨m1, m2⟩ := miss ((H ⊓ A5).subgroupOf A5)
    rcases half H h with k | k
    · exact m2 (e.trans k)
    · exact m1 (e.trans k)
  have forty : ∀ H : Subgroup S5, Nat.card H = 40 → H.index = 3 ∧
      (MulAction.toPermHom S5 (S5 ⧸ H)).ker ≤ H ∧
      Nat.card (MulAction.toPermHom S5 (S5 ⧸ H)).range ≤ 6 ∧
      20 ≤ Nat.card (MulAction.toPermHom S5 (S5 ⧸ H)).ker ∧
      ((MulAction.toPermHom S5 (S5 ⧸ H)).ker = A5 ∨
        (MulAction.toPermHom S5 (S5 ⧸ H)).ker = ⊤) := by
    intro H h
    have i3 : H.index = 3 := by
      have m := H.card_mul_index
      rw [h, c120] at m
      omega
    set f := MulAction.toPermHom S5 (S5 ⧸ H) with hf
    have le : f.ker ≤ H := by
      rw [hf, ← Subgroup.normalCore_eq_ker]
      exact Subgroup.normalCore_le H
    have r6 : Nat.card f.range ≤ 6 := by
      have : Nat.card (Perm (S5 ⧸ H)) = 6 := by
        rw [Nat.card_perm, show Nat.card (S5 ⧸ H) = 3 from i3]; rfl
      exact this ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
    have k20 : 20 ≤ Nat.card f.ker := by
      have m := f.ker.card_mul_index
      rw [Subgroup.index_ker, c120] at m
      by_contra hk
      have : Nat.card f.ker * Nat.card f.range ≤ 19 * 6 := Nat.mul_le_mul (by omega) r6
      omega
    refine ⟨i3, le, r6, k20, ?_⟩
    rcases (normal f.ker).1 inferInstance with e | e | e
    · rw [e, Subgroup.card_bot] at k20
      omega
    · exact Or.inl e
    · exact Or.inr e
  have n40 : ∀ H : Subgroup S5, Nat.card H ≠ 40 := by
    intro H h
    obtain ⟨_, le, _, _, k⟩ := forty H h
    have := Subgroup.card_le_of_le le
    rcases k with e | e
    · rw [e, c60, h] at this; omega
    · rw [e, Subgroup.card_top, c120, h] at this; omega
  have o2 : Nat.card (zpowers (swap 0 1 : S5)) = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have o3 : Nat.card (zpowers (c[0, 1, 2] : S5)) = 3 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have o4 : Nat.card (zpowers (c[0, 1, 2, 3] : S5)) = 4 := by
    rw [Nat.card_zpowers]
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := (c[0, 1, 2, 3] : S5))
      (by decide) (by decide)
    simpa using this
  have o5 : Nat.card (zpowers (c[0, 1, 2, 3, 4] : S5)) = 5 := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have o6 : Nat.card (zpowers (c[0, 1, 2] * swap 3 4 : S5)) = 6 := by
    rw [Nat.card_zpowers, orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm h0 => ?_⟩
    interval_cases m <;> decide
  have q8 : Nat.card (Subgroup.closure ({c[0, 1, 2, 3], swap 0 2} : Set S5)) = 8 :=
    card_two _ _ 4 2 8 (by norm_num) (by norm_num) _ rfl (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have q10 : Nat.card (Subgroup.closure
      ({c[0, 1, 2, 3, 4], swap 1 4 * swap 2 3} : Set S5)) = 10 :=
    card_two _ _ 5 2 10 (by norm_num) (by norm_num) _ rfl (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have q20 : Nat.card (Subgroup.closure ({c[0, 1, 2, 3, 4], c[1, 2, 4, 3]} : Set S5)) = 20 :=
    card_two _ _ 5 4 20 (by norm_num) (by norm_num) _ rfl (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have dih5 : Nonempty (Subgroup.closure
      ({c[0, 1, 2, 3, 4], swap 1 4 * swap 2 3} : Set S5) ≃* DihedralGroup 5) := by
    let a : S5 := c[0, 1, 2, 3, 4]
    let b : S5 := swap 1 4 * swap 2 3
    let φ : DihedralGroup 5 →* S5 :=
      MonoidHom.mk' (fun d => match d with
        | .r i => a ^ (i : ZMod 5).val
        | .sr i => b * a ^ (i : ZMod 5).val) (by decide)
    have inj : Function.Injective φ := by unfold Function.Injective; decide
    have ha : a ∈ Subgroup.closure ({a, b} : Set S5) := Subgroup.subset_closure (by simp)
    have hb : b ∈ Subgroup.closure ({a, b} : Set S5) := Subgroup.subset_closure (by simp)
    have le : φ.range ≤ Subgroup.closure ({a, b} : Set S5) := by
      rintro _ ⟨d, rfl⟩
      cases d with
      | r i => exact pow_mem ha _
      | sr i => exact mul_mem hb (pow_mem ha _)
    have e : φ.range = Subgroup.closure ({a, b} : Set S5) := by
      apply Subgroup.eq_of_le_of_card_ge le
      rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, DihedralGroup.nat_card]
      exact q10.le
    exact ⟨(MulEquiv.subgroupCongr e.symm).trans (MonoidHom.ofInjective inj).symm⟩
  have s24 : Nat.card (MulAction.stabilizer S5 (4 : Fin 5)) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  have a12 : Nat.card (MulAction.stabilizer S5 (4 : Fin 5) ⊓ A5 : Subgroup S5) = 12 := by
    have m : ∀ σ : S5, σ ∈ MulAction.stabilizer S5 (4 : Fin 5) ⊓ A5 ↔ σ 4 = 4 ∧ sign σ = 1 :=
      fun σ => Iff.rfl
    rw [Nat.card_congr (Equiv.subtypeEquivRight m), Nat.card_eq_fintype_card]
    decide
  have ex : ∀ d : ℕ, d ∣ 120 → d ≠ 15 → d ≠ 30 → d ≠ 40 →
      d ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12, 20, 24, 60, 120} : Finset ℕ) := by
    intro d hd h1 h2 h3
    have : d ∈ Nat.divisors 120 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
    have key : ∀ d ∈ Nat.divisors 120, d ≠ 15 → d ≠ 30 → d ≠ 40 →
        d ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12, 20, 24, 60, 120} : Finset ℕ) := by decide
    exact key d this h1 h2 h3
  refine ⟨c120, ?_, ex, Subgroup.card_bot, o2, o3, o4, o5, o6, ⟨q8, ?_⟩, ⟨q10, dih5⟩, a12, q20,
    s24, c60, by rw [Subgroup.card_top, c120], c15, ords, n15, idx, half, miss, n30, normal,
    forty, n40⟩
  · intro d hd
    constructor
    · rintro ⟨H, rfl⟩
      exact ⟨n15 H, n30 H, n40 H⟩
    · rintro ⟨h1, h2, h3⟩
      have := ex d hd h1 h2 h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⊥, Subgroup.card_bot⟩
      · exact ⟨_, o2⟩
      · exact ⟨_, o3⟩
      · exact ⟨_, o4⟩
      · exact ⟨_, o5⟩
      · exact ⟨_, o6⟩
      · exact ⟨_, q8⟩
      · exact ⟨_, q10⟩
      · exact ⟨_, a12⟩
      · exact ⟨_, q20⟩
      · exact ⟨_, s24⟩
      · exact ⟨_, c60⟩
      · exact ⟨⊤, by rw [Subgroup.card_top, c120]⟩
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · change (c[0, 1, 2, 3] : S5) 4 = 4
      decide
    · change (swap 0 2 : S5) 4 = 4
      decide

end Arche.Lessons.Sol.L8.B86
