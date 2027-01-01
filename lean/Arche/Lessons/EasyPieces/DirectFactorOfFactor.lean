import Mathlib

/-! Certificate of `x.grp.products.internal-direct-product.15.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.DirectFactorOfFactor

open scoped Pointwise

universe u

/-- A group `G` is the internal direct product of two subgroups `H` and `K` if
both are normal, they intersect trivially, and together they generate `G`. -/
def IsInternalDirectProduct {G : Type*} [Group G] (H K : Subgroup G) : Prop :=
  H.Normal ∧ K.Normal ∧ H ⊓ K = ⊥ ∧ H ⊔ K = ⊤

/-- A subgroup is a direct factor if it has an internal direct complement. -/
def IsDirectFactor {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ K : Subgroup G, IsInternalDirectProduct H K

/-- The dihedral group of order `8`. -/
abbrev D4 : Type := DihedralGroup 4

/-- The rotation generator `r` of order `4`. -/
def d4r : D4 := DihedralGroup.r 1

/-- The reflection generator `s` of order `2`. -/
def d4s : D4 := DihedralGroup.sr 0

/-- The element `r^2`. -/
def d4r2 : D4 := d4r ^ 2

/-- The set `{e, r^2, s, r^2 s}`. -/
def Vset : Set D4 := {x | x = 1 ∨ x = d4r2 ∨ x = d4s ∨ x = d4r2 * d4s}

/-- The set `{e, s}`. -/
def Tset : Set D4 := {x | x = 1 ∨ x = d4s}

lemma Vset_mul_mem : ∀ x y : D4, x ∈ Vset → y ∈ Vset → x * y ∈ Vset := by
  intro x y hx hy
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    simp only [Vset, Set.mem_ofPred_eq] <;> decide

lemma Vset_inv_mem : ∀ x : D4, x ∈ Vset → x⁻¹ ∈ Vset := by
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp only [Vset, Set.mem_ofPred_eq] <;> decide

lemma Tset_mul_mem : ∀ x y : D4, x ∈ Tset → y ∈ Tset → x * y ∈ Tset := by
  intro x y hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp only [Tset, Set.mem_ofPred_eq] <;> decide

lemma Tset_inv_mem : ∀ x : D4, x ∈ Tset → x⁻¹ ∈ Tset := by
  intro x hx
  rcases hx with rfl | rfl <;> simp only [Tset, Set.mem_ofPred_eq] <;> decide

/-- `V = {e, r^2, s, r^2 s}` as a subgroup of `D4`. -/
def V : Subgroup D4 where
  carrier := Vset
  one_mem' := by simp [Vset]
  mul_mem' := fun {x y} hx hy => Vset_mul_mem x y hx hy
  inv_mem' := fun {x} hx => Vset_inv_mem x hx

/-- `T = {e, s}` as a subgroup of `D4`. -/
def T : Subgroup D4 where
  carrier := Tset
  one_mem' := by simp [Tset]
  mul_mem' := fun {x y} hx hy => Tset_mul_mem x y hx hy
  inv_mem' := fun {x} hx => Tset_inv_mem x hx


/-- If `G` is the internal direct product of `H` and `K`, then any normal
subgroup of `H` is normal in `G`. -/
lemma normal_of_normal_in_direct_factor {G : Type u} [Group G] {H K N : Subgroup G}
    (hH : H.Normal) (hK : K.Normal) (hdis : H ⊓ K = ⊥) (hsup : H ⊔ K = ⊤)
    (hNH : N ≤ H) (hNn : (N.subgroupOf H).Normal) : N.Normal := by
  haveI : H.Normal := hH
  haveI : K.Normal := hK
  have hdisj : Disjoint H K := disjoint_iff.mpr hdis
  constructor
  intro n hn g
  have hg : g ∈ H ⊔ K := by
    rw [hsup]
    exact Subgroup.mem_top g
  rw [Subgroup.mem_sup_of_normal_right] at hg
  obtain ⟨h, hh, k, hk, rfl⟩ := hg
  have hkn : k * n = n * k :=
    (Subgroup.commute_of_normal_of_disjoint H K hH hK hdisj n k (hNH hn) hk).eq.symm
  have hc : h * n * h⁻¹ ∈ N := by
    have hconj := hNn.conj_mem (⟨n, hNH hn⟩ : H)
      (by simpa [Subgroup.mem_subgroupOf] using hn) (⟨h, hh⟩ : H)
    simpa [Subgroup.mem_subgroupOf] using hconj
  have heq : h * k * n * (h * k)⁻¹ = h * n * h⁻¹ := by
    rw [mul_inv_rev]
    calc h * k * n * (k⁻¹ * h⁻¹) = h * (k * n) * k⁻¹ * h⁻¹ := by group
      _ = h * (n * k) * k⁻¹ * h⁻¹ := by rw [hkn]
      _ = h * n * h⁻¹ := by group
  rwa [heq]


/-- Part (a): if `G` is the internal direct product of `H` and `K`, and `H` is the
internal direct product of `A` and `B`, then `G` is the internal direct product of
`A` and `BK`. -/
lemma part_a {G : Type u} [Group G] {H K A B : Subgroup G}
    (hHK : IsInternalDirectProduct H K)
    (hAH : A ≤ H) (hBH : B ≤ H)
    (hAn : (A.subgroupOf H).Normal) (hBn : (B.subgroupOf H).Normal)
    (hAB : A ⊓ B = ⊥) (hsupAB : A ⊔ B = H) :
    IsInternalDirectProduct A (B ⊔ K) ∧ IsDirectFactor A := by
  obtain ⟨hHn, hKn, hdis, hsup⟩ := hHK
  have hAnG : A.Normal :=
    normal_of_normal_in_direct_factor hHn hKn hdis hsup hAH hAn
  have hBnG : B.Normal :=
    normal_of_normal_in_direct_factor hHn hKn hdis hsup hBH hBn
  haveI : A.Normal := hAnG
  haveI : B.Normal := hBnG
  haveI : K.Normal := hKn
  have hBKnormal : (B ⊔ K).Normal := inferInstance
  have hsupA : A ⊔ (B ⊔ K) = ⊤ := by
    rw [← sup_assoc, hsupAB, hsup]
  have hdisA : A ⊓ (B ⊔ K) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    rw [Subgroup.mem_inf] at hx
    obtain ⟨hxA, hxBK⟩ := hx
    rw [Subgroup.mem_sup_of_normal_right] at hxBK
    obtain ⟨b, hbB, k, hkK, rfl⟩ := hxBK
    have hbH : b ∈ H := hBH hbB
    have hxH : b * k ∈ H := hAH hxA
    have hkH : k ∈ H := by
      have hkb : k = b⁻¹ * (b * k) := by group
      rw [hkb]
      exact H.mul_mem (H.inv_mem hbH) hxH
    have hkbot : k ∈ (⊥ : Subgroup G) := by
      rw [← hdis]
      exact ⟨hkH, hkK⟩
    have hk1 : k = 1 := by simpa using hkbot
    have hbA : b ∈ A := by simpa [hk1] using hxA
    have hbAB : b ∈ A ⊓ B := ⟨hbA, hbB⟩
    rw [hAB] at hbAB
    have hb1 : b = 1 := by simpa using hbAB
    rw [hk1, hb1, mul_one]
  exact ⟨⟨hAnG, hBKnormal, hdisA, hsupA⟩,
    ⟨B ⊔ K, ⟨hAnG, hBKnormal, hdisA, hsupA⟩⟩⟩

/-! ### Helper lemmas for part (b) -/

lemma d4r2_eq_r2 : d4r2 = DihedralGroup.r (2 : ZMod 4) := by
  simp [d4r2, d4r]

lemma mem_V_iff (x : D4) :
    x ∈ V ↔ x = 1 ∨ x = d4r2 ∨ x = d4s ∨ x = d4r2 * d4s := Iff.rfl

lemma mem_T_iff (x : D4) : x ∈ T ↔ x = 1 ∨ x = d4s := Iff.rfl

lemma d4r_not_mem_V : d4r ∉ V := by
  rw [mem_V_iff]
  decide

lemma T_le_V' : T ≤ V := by
  intro x hx
  rw [mem_T_iff] at hx
  rcases hx with rfl | rfl
  · exact V.one_mem
  · exact (mem_V_iff d4s).2 (Or.inr (Or.inr (Or.inl rfl)))

lemma V_index_two : V.index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨d4r, fun b => ?_⟩
  rcases b with i | i
  · fin_cases i <;> rw [mem_V_iff, mem_V_iff] <;> decide
  · fin_cases i <;> rw [mem_V_iff, mem_V_iff] <;> decide

lemma V_comm' : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x := by
  intro x hx y hy
  rw [mem_V_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;> decide

lemma T_normal_in_V' : (T.subgroupOf V).Normal := by
  letI : IsMulCommutative V :=
    IsMulCommutative.of_comm (fun a b => Subtype.ext (V_comm' a a.2 b b.2))
  exact Subgroup.normal_of_isMulCommutative (T.subgroupOf V)

lemma rsr_eq_r2s : d4r * d4s * d4r⁻¹ = d4r2 * d4s := by decide

lemma r2s_not_mem_T : d4r2 * d4s ∉ T := by
  rw [mem_T_iff]
  decide

lemma d4s_mem_T : d4s ∈ T := Or.inr rfl

lemma T_not_normal' : ¬ T.Normal := by
  intro hT
  have hmem : d4r * d4s * d4r⁻¹ ∈ T := hT.conj_mem d4s d4s_mem_T d4r
  rw [rsr_eq_r2s] at hmem
  exact r2s_not_mem_T hmem

lemma V_ne_top' : V ≠ ⊤ := by
  intro h
  have : d4r ∈ V := by rw [h]; exact Subgroup.mem_top d4r
  exact d4r_not_mem_V this

lemma r2_mem_normal_card_two {N : Subgroup D4} (hN : N.Normal) (hcard : Nat.card N = 2) :
    d4r2 ∈ N := by
  have hcardiff := (Nat.card_eq_two_iff' (1 : N)).mp hcard
  obtain ⟨ysub, hyne_sub, hyuniq⟩ := hcardiff
  have hyne : (ysub : D4) ≠ 1 := fun h => hyne_sub (Subtype.ext h)
  have hcenter : (ysub : D4) ∈ Subgroup.center D4 := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hconj : g * (ysub : D4) * g⁻¹ ∈ N := hN.conj_mem (ysub : D4) ysub.2 g
    by_cases h1 : g * (ysub : D4) * g⁻¹ = 1
    · exfalso
      have : (ysub : D4) = 1 := by
        have hgy : g * (ysub : D4) = g * 1 := by
          calc g * (ysub : D4) = (g * (ysub : D4) * g⁻¹) * g := by group
            _ = 1 * g := by rw [h1]
            _ = g * 1 := by group
        exact mul_left_cancel hgy
      exact hyne this
    · have hconj_eq : g * (ysub : D4) * g⁻¹ = (ysub : D4) := by
        have hsub : (⟨g * (ysub : D4) * g⁻¹, hconj⟩ : N) ≠ 1 :=
          fun hs => h1 (congrArg Subtype.val hs)
        exact congrArg Subtype.val (hyuniq ⟨g * (ysub : D4) * g⁻¹, hconj⟩ hsub)
      calc g * (ysub : D4) = (g * (ysub : D4) * g⁻¹) * g := by group
        _ = (ysub : D4) * g := by rw [hconj_eq]
  have hcenter_eq : Subgroup.center D4 =
      Subgroup.zpowers (DihedralGroup.r (4 / 2 : ℕ)) :=
    DihedralGroup.center_eq_closure_of_even_ne_two (by decide : Even 4) (by decide : 4 ≠ 2)
  have hy_zpow : (ysub : D4) ∈ Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4)) := by
    rw [hcenter_eq] at hcenter
    simpa using hcenter
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy_zpow
  have hord2 : orderOf (DihedralGroup.r (2 : ZMod 4)) = 2 := by
    apply orderOf_eq_prime (p := 2)
    · decide
    · decide
  have hk' : (DihedralGroup.r (2 : ZMod 4)) ^ (k % 2) = (ysub : D4) := by
    have hmod :
        (DihedralGroup.r (2 : ZMod 4)) ^
          (k % (orderOf (DihedralGroup.r (2 : ZMod 4)) : ℤ)) = (ysub : D4) := by
      rw [zpow_mod_orderOf, hk]
    rwa [hord2] at hmod
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · rw [h0] at hk'
    simp at hk'
    exact absurd hk'.symm hyne
  · rw [h1] at hk'
    have hy_eq : (ysub : D4) = DihedralGroup.r (2 : ZMod 4) := by
      simpa using hk'.symm
    rw [d4r2_eq_r2, ← hy_eq]
    exact ysub.2

lemma r2_mem_of_card_four {H : Subgroup D4} (hcard : Nat.card H = 4) : d4r2 ∈ H := by
  have h8 : Nat.card D4 = 8 := by
    rw [DihedralGroup.nat_card]
  have hidx : H.index = 2 := by
    have h := H.card_mul_index
    rw [hcard, h8] at h
    omega
  exact H.sq_mem_of_index_two hidx d4r

lemma d4s_ne_one : d4s ≠ 1 := by decide

lemma not_direct_decomp :
    ¬ ∃ H K : Subgroup D4, IsInternalDirectProduct H K ∧ H ≠ ⊤ ∧ K ≠ ⊤ := by
  rintro ⟨H, K, ⟨hHn, hKn, hdis, hsup⟩, hHtop, hKtop⟩
  haveI : H.Normal := hHn
  haveI : K.Normal := hKn
  have hdisj : Disjoint H K := disjoint_iff.mpr hdis
  let f : H × K → D4 := fun p => (p.1 : D4) * (p.2 : D4)
  have hf_inj : Function.Injective f := by
    rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
    simp only [f] at heq
    have hmem : (h₂ : D4)⁻¹ * (h₁ : D4) ∈ H ⊓ K := by
      constructor
      · exact H.mul_mem (H.inv_mem h₂.2) h₁.2
      · have : (h₂ : D4)⁻¹ * (h₁ : D4) = (k₂ : D4) * (k₁ : D4)⁻¹ := by
          calc (h₂ : D4)⁻¹ * (h₁ : D4)
              = (h₂ : D4)⁻¹ * ((h₁ : D4) * (k₁ : D4)) * (k₁ : D4)⁻¹ := by group
            _ = (h₂ : D4)⁻¹ * ((h₂ : D4) * (k₂ : D4)) * (k₁ : D4)⁻¹ := by rw [heq]
            _ = (k₂ : D4) * (k₁ : D4)⁻¹ := by group
        rw [this]
        exact K.mul_mem k₂.2 (K.inv_mem k₁.2)
    have huniq : ∀ x ∈ H ⊓ K, x = 1 := by
      intro x hx
      rw [hdis] at hx
      simpa using hx
    have hh : (h₂ : D4)⁻¹ * (h₁ : D4) = 1 := huniq _ hmem
    have hh12 : (h₁ : D4) = (h₂ : D4) := by
      have := congrArg (fun t => (h₂ : D4) * t) hh
      simpa using this
    have hk12 : (k₁ : D4) = (k₂ : D4) := by
      have := heq
      rw [hh12] at this
      exact mul_left_cancel this
    have hsub1 : (⟨h₁, h₁.2⟩ : H) = ⟨h₂, h₂.2⟩ := Subtype.ext hh12
    have hsub2 : (⟨k₁, k₁.2⟩ : K) = ⟨k₂, k₂.2⟩ := Subtype.ext hk12
    exact Prod.ext hsub1 hsub2
  have hf_surj : Function.Surjective f := by
    intro x
    have hx : x ∈ H ⊔ K := by rw [hsup]; exact Subgroup.mem_top x
    rw [Subgroup.mem_sup_of_normal_right] at hx
    obtain ⟨h, hh, k, hk, rfl⟩ := hx
    exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩
  have hcardprod : Nat.card D4 = Nat.card H * Nat.card K := by
    have hequiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    rw [← Nat.card_congr hequiv, Nat.card_prod]
  have h8 : Nat.card D4 = 8 := by
    rw [DihedralGroup.nat_card]
  have hHpos : 0 < Nat.card H := by
    haveI : Nonempty H := ⟨⟨1, H.one_mem⟩⟩
    exact Nat.card_pos
  have hKpos : 0 < Nat.card K := by
    haveI : Nonempty K := ⟨⟨1, K.one_mem⟩⟩
    exact Nat.card_pos
  have hHlt8 : Nat.card H < 8 := by
    by_contra hge
    have hge' : Nat.card D4 ≤ Nat.card H := by rw [h8]; omega
    exact hHtop (Subgroup.eq_top_of_le_card H hge')
  have hKlt8 : Nat.card K < 8 := by
    by_contra hge
    have hge' : Nat.card D4 ≤ Nat.card K := by rw [h8]; omega
    exact hKtop (Subgroup.eq_top_of_le_card K hge')
  have hHne1 : Nat.card H ≠ 1 := by
    intro h1
    have hbot : H = ⊥ := Subgroup.eq_bot_of_card_eq H h1
    have hKtop' : K = ⊤ := by
      have : H ⊔ K = K := by rw [hbot, bot_sup_eq]
      rw [hsup] at this
      exact this.symm
    exact hKtop hKtop'
  have hKne1 : Nat.card K ≠ 1 := by
    intro h1
    have hbot : K = ⊥ := Subgroup.eq_bot_of_card_eq K h1
    have hHtop' : H = ⊤ := by
      have : H ⊔ K = H := by rw [hbot, sup_bot_eq]
      rw [hsup] at this
      exact this.symm
    exact hHtop hHtop'
  have hprod : Nat.card H * Nat.card K = 8 := by
    rw [← hcardprod, h8]
  have hdvdH : Nat.card H ∣ 8 := ⟨Nat.card K, hprod.symm⟩
  have hdvdK : Nat.card K ∣ 8 := ⟨Nat.card H, by rw [mul_comm, hprod]⟩
  have hHcard : Nat.card H = 2 ∨ Nat.card H = 4 := by
    have hdvd : Nat.card H ∣ 2 ^ 3 := by
      rw [show (2 : ℕ) ^ 3 = 8 by norm_num]
      exact hdvdH
    obtain ⟨k, hk3, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with hk0 | hk1 | hk2 | hk3'
    · subst hk0; rw [pow_zero] at hk; exact absurd hk hHne1
    · subst hk1; norm_num at hk; exact Or.inl hk
    · subst hk2; norm_num at hk; exact Or.inr hk
    · subst hk3'; norm_num at hk; omega
  have hKcard : Nat.card K = 2 ∨ Nat.card K = 4 := by
    have hdvd : Nat.card K ∣ 2 ^ 3 := by
      rw [show (2 : ℕ) ^ 3 = 8 by norm_num]
      exact hdvdK
    obtain ⟨k, hk3, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with hk0 | hk1 | hk2 | hk3'
    · subst hk0; rw [pow_zero] at hk; exact absurd hk hKne1
    · subst hk1; norm_num at hk; exact Or.inl hk
    · subst hk2; norm_num at hk; exact Or.inr hk
    · subst hk3'; norm_num at hk; omega
  have hr2H : d4r2 ∈ H := by
    rcases hHcard with h | h
    · exact r2_mem_normal_card_two hHn h
    · exact r2_mem_of_card_four h
  have hr2K : d4r2 ∈ K := by
    rcases hKcard with h | h
    · exact r2_mem_normal_card_two hKn h
    · exact r2_mem_of_card_four h
  have hmem : d4r2 ∈ H ⊓ K := ⟨hr2H, hr2K⟩
  have hne : d4r2 ≠ 1 := by decide
  rw [hdis] at hmem
  exact hne (by simpa using hmem)

lemma V_not_direct_factor : ¬ IsDirectFactor V := by
  rintro ⟨K, hHK⟩
  have hVtop : V ≠ ⊤ := V_ne_top'
  have hKtop : K ≠ ⊤ := by
    intro h
    have : V = ⊥ := by
      have := hHK.2.2.1
      rw [h, inf_top_eq] at this
      exact this
    have hmem : d4s ∈ V := T_le_V' d4s_mem_T
    rw [this] at hmem
    have : d4s = 1 := by simpa using hmem
    exact d4s_ne_one this
  exact not_direct_decomp ⟨V, K, hHK, hVtop, hKtop⟩


lemma closure_r_sr : Subgroup.closure ({d4r, d4s} : Set D4) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let S : Subgroup D4 := Subgroup.closure ({d4r, d4s} : Set D4)
  change x ∈ S
  have hr : d4r ∈ S := Subgroup.subset_closure (by simp)
  have hs : d4s ∈ S := Subgroup.subset_closure (by simp)
  rcases x with i | i
  · have hp : d4r ^ (i.val : ℕ) ∈ S := S.pow_mem hr (i.val : ℕ)
    have heq : d4r ^ (i.val : ℕ) = DihedralGroup.r i := by
      rw [show d4r = DihedralGroup.r (1 : ZMod 4) from rfl, DihedralGroup.r_pow]
      congr 1
      rw [one_mul, ZMod.natCast_zmod_val]
    rwa [heq] at hp
  · have hp : d4r ^ (i.val : ℕ) ∈ S := S.pow_mem hr (i.val : ℕ)
    have hsp : d4s * d4r ^ (i.val : ℕ) ∈ S := S.mul_mem hs hp
    have heq : d4s * d4r ^ (i.val : ℕ) = DihedralGroup.sr i := by
      rw [show d4s = DihedralGroup.sr (0 : ZMod 4) from rfl,
          show d4r = DihedralGroup.r (1 : ZMod 4) from rfl, DihedralGroup.r_pow]
      rw [one_mul, DihedralGroup.sr_mul_r, zero_add, ZMod.natCast_zmod_val]
    rwa [heq] at hsp

theorem main :
    -- (a) a direct factor of a direct factor is a direct factor
    (∀ (G : Type u) [Group G] (H K A B : Subgroup G),
      IsInternalDirectProduct H K →
      A ≤ H → B ≤ H →
      (A.subgroupOf H).Normal → (B.subgroupOf H).Normal →
      A ⊓ B = ⊥ → A ⊔ B = H →
      IsInternalDirectProduct A (B ⊔ K) ∧ IsDirectFactor A) ∧
    -- (b) the example in D_4
    (Nat.card D4 = 8 ∧
     Subgroup.closure ({d4r, d4s} : Set D4) = ⊤ ∧
     orderOf d4r = 4 ∧ orderOf d4s = 2 ∧
     d4s * d4r * d4s⁻¹ = d4r⁻¹ ∧
     (∀ x : D4, x ∈ V ↔ x = 1 ∨ x = d4r2 ∨ x = d4s ∨ x = d4r2 * d4s) ∧
     (∀ x : D4, x ∈ T ↔ x = 1 ∨ x = d4s) ∧
     T ≤ V ∧
     V.index = 2 ∧
     V.Normal ∧
     (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) ∧
     (T.subgroupOf V).Normal ∧
     ¬ T.Normal ∧
     d4r * d4s * d4r⁻¹ = d4r2 * d4s ∧
     d4r2 * d4s ∉ T ∧
     V ≠ ⊤ ∧
     ¬ IsDirectFactor V ∧
     ¬ ∃ H K : Subgroup D4,
       IsInternalDirectProduct H K ∧ H ≠ ⊤ ∧ K ≠ ⊤) := by
  constructor
  · intro G _ H K A B hHK hAH hBH hAn hBn hAB hsupAB
    exact part_a hHK hAH hBH hAn hBn hAB hsupAB
  · refine ⟨?_, closure_r_sr, ?_, ?_, ?_, mem_V_iff, mem_T_iff, T_le_V',
      V_index_two, ?_, V_comm', T_normal_in_V', T_not_normal', rsr_eq_r2s,
      r2s_not_mem_T, V_ne_top', V_not_direct_factor, not_direct_decomp⟩
    · simpa [D4] using (DihedralGroup.nat_card (n := 4))
    · simpa [d4r, D4] using (DihedralGroup.orderOf_r_one (n := 4))
    · simpa [d4s, D4] using (DihedralGroup.orderOf_sr (n := 4) (0 : ZMod 4))
    · decide
    · exact Subgroup.normal_of_index_eq_two V_index_two

end Arche.Lessons.EasyPieces.DirectFactorOfFactor
