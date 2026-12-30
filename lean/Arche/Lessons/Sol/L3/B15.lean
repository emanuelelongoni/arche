import Mathlib

/-!
Certificates for the worked solutions of the exercises on subgroups and subsets (05 to 12).
-/

namespace Arche.Lessons.Sol.L3.B15

open scoped Pointwise

universe u

section Conj

variable {G : Type u} [Group G]

/-- The conjugate `aHa⁻¹`. -/
def cj (a : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj a).toMonoidHom

lemma mem_cj (a x : G) (H : Subgroup G) : x ∈ cj a H ↔ a⁻¹ * x * a ∈ H := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    have e : a⁻¹ * (a * h * a⁻¹) * a = h := by group
    change a⁻¹ * (a * h * a⁻¹) * a ∈ H
    rw [e]; exact hh
  · intro hx
    refine ⟨_, hx, ?_⟩
    change a * (a⁻¹ * x * a) * a⁻¹ = x
    group

lemma cj_cj (a b : G) (H : Subgroup G) : cj a (cj b H) = cj (a * b) H := by
  ext x
  simp only [mem_cj, mul_inv_rev, mul_assoc]

lemma cj_one (H : Subgroup G) : cj 1 H = H := by
  ext x
  simp [mem_cj]

lemma cj_eq_self_iff (a : G) (H : Subgroup G) :
    cj a H = H ↔ a ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff'']
  constructor
  · intro h x
    have key : ∀ y, y ∈ cj a H ↔ y ∈ H := fun y => by rw [h]
    have := key (a * x * a⁻¹)
    rw [mem_cj] at this
    have e : a⁻¹ * (a * x * a⁻¹) * a = x := by group
    rw [e] at this
    have h2 := key x
    rw [mem_cj] at h2
    exact h2.symm
  · intro h
    ext x
    rw [mem_cj]
    exact (h x).symm

lemma cj_eq_cj_iff (a b : G) (H : Subgroup G) :
    cj a H = cj b H ↔ b⁻¹ * a ∈ Subgroup.normalizer (H : Set G) := by
  rw [← cj_eq_self_iff]
  constructor
  · intro h
    rw [← cj_cj, h, cj_cj, inv_mul_cancel, cj_one]
  · intro h
    have := congrArg (cj b) h
    rwa [cj_cj, mul_inv_cancel_left] at this

/-- The number of conjugates of `H` is the index of its normaliser. -/
lemma card_conjugates (H : Subgroup G) :
    Nat.card (Set.range fun a : G => cj a H) = (Subgroup.normalizer (H : Set G)).index := by
  have wd : ∀ a b : G, a⁻¹ * b ∈ Subgroup.normalizer (H : Set G) ↔ cj a H = cj b H := by
    intro a b
    rw [eq_comm, cj_eq_cj_iff]
  let f : G ⧸ Subgroup.normalizer (H : Set G) → Set.range fun a : G => cj a H :=
    Quotient.lift (fun a => ⟨cj a H, a, rfl⟩) (fun a b h => by
      apply Subtype.ext
      exact (wd a b).1 (QuotientGroup.leftRel_apply.1 h))
  have hf : Function.Bijective f := by
    constructor
    · intro x y
      induction x using QuotientGroup.induction_on with | _ a => ?_
      induction y using QuotientGroup.induction_on with | _ b => ?_
      intro h
      exact QuotientGroup.eq.2 ((wd a b).2 (congrArg Subtype.val h))
    · rintro ⟨_, a, rfl⟩
      exact ⟨QuotientGroup.mk a, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

end Conj

/-! ### 05 -/

open DihedralGroup in
/-- x.grp.actions.subgroups-and-subsets.05.solution -/
theorem sub05 :
    (∀ (G : Type u) [Group G] (H : Subgroup G),
      -- step (1)
      (∀ a b : G, a • (H : Set G) = b • (H : Set G) → cj a H = cj b H) ∧
      -- step (2)
      (∀ L ∈ Set.range (fun a : G => cj a H), ∃ a : G, cj a H = L) ∧
      -- what step (3) really gives, and the repaired version
      (∀ a b : G, cj a H = cj b H ↔ b⁻¹ * a ∈ Subgroup.normalizer (H : Set G)) ∧
      (∀ a b : G, cj a H = cj b H ↔
        (QuotientGroup.mk a : G ⧸ Subgroup.normalizer (H : Set G)) = QuotientGroup.mk b) ∧
      Nat.card (Set.range fun a : G => cj a H) = (Subgroup.normalizer (H : Set G)).index) ∧
    -- step (3) is wrong
    (let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers (sr 0)
     cj (r 2) H = cj 1 H ∧ (1 : DihedralGroup 4)⁻¹ * r 2 ∉ H ∧
       (r 2 : DihedralGroup 4) • (H : Set (DihedralGroup 4)) ≠
         (1 : DihedralGroup 4) • (H : Set (DihedralGroup 4))) := by
  constructor
  · intro G _ H
    refine ⟨?_, ?_, fun a b => cj_eq_cj_iff a b H, ?_, card_conjugates H⟩
    · intro a b h
      rw [cj_eq_cj_iff]
      apply Subgroup.le_normalizer
      have : a ∈ b • (H : Set G) := by
        rw [← h]
        exact ⟨1, H.one_mem, by simp⟩
      exact Set.mem_smul_set_iff_inv_smul_mem.1 this
    · rintro L ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · intro a b
      rw [eq_comm (a := (QuotientGroup.mk a : G ⧸ _)), QuotientGroup.eq, cj_eq_cj_iff]
  · intro H
    have hmem : ∀ x : DihedralGroup 4, x ∈ H ↔ x = 1 ∨ x = sr 0 := by
      intro x
      constructor
      · rintro ⟨k, rfl⟩
        have h2 : (sr 0 : DihedralGroup 4) ^ (2 : ℤ) = 1 := by decide
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · left
          change (sr 0 : DihedralGroup 4) ^ (m + m) = 1
          rw [← two_mul, zpow_mul, h2, one_zpow]
        · right
          change (sr 0 : DihedralGroup 4) ^ (2 * m + 1) = sr 0
          rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact H.one_mem
        · exact Subgroup.mem_zpowers _
    have hr : (r 2 : DihedralGroup 4) ∉ H := by
      rw [hmem]; decide
    refine ⟨?_, by simpa using hr, ?_⟩
    · ext x
      rw [mem_cj, mem_cj, hmem, hmem]
      revert x
      decide
    · intro h
      apply hr
      rw [one_smul] at h
      have : (r 2 : DihedralGroup 4) ∈ (r 2 : DihedralGroup 4) • (H : Set (DihedralGroup 4)) :=
        ⟨1, H.one_mem, by simp⟩
      rw [h] at this
      exact this

/-! ### 06 -/

open DihedralGroup in
/-- x.grp.actions.subgroups-and-subsets.06.solution -/
theorem sub06 :
    -- (a) and (b) are false: K = {e, r², s, r²s}, H = ⟨s⟩, L = ⟨r²s⟩ in D₄
    (∃ K : Subgroup (DihedralGroup 4),
      (∀ x, x ∈ K ↔ x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2) ∧
      K.index = 2 ∧ K.Normal ∧ (∀ a ∈ K, ∀ b ∈ K, a * b = b * a) ∧
      (∀ M : Subgroup (DihedralGroup 4), M ≤ K → (M.subgroupOf K).Normal) ∧
      Subgroup.zpowers (sr 0 : DihedralGroup 4) ≤ K ∧
      Subgroup.zpowers (sr 2 : DihedralGroup 4) ≤ K ∧
      ((Subgroup.zpowers (sr 0 : DihedralGroup 4)).subgroupOf K).Normal ∧
      (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 4) = sr 2 ∧
      cj (r 1) (Subgroup.zpowers (sr 0 : DihedralGroup 4)) = Subgroup.zpowers (sr 2) ∧
      cj (r 1) (Subgroup.zpowers (sr 0 : DihedralGroup 4)) ≠ Subgroup.zpowers (sr 0) ∧
      ¬ (Subgroup.zpowers (sr 0 : DihedralGroup 4)).Normal ∧
      ¬ ∃ k ∈ K, cj k (Subgroup.zpowers (sr 0 : DihedralGroup 4)) = Subgroup.zpowers (sr 2)) ∧
    -- (c) is true
    (∀ (G : Type u) [Group G] (H K : Subgroup G), H ≤ K → K.Normal → Finite H →
      (∀ L : Subgroup G, L ≤ K → Nat.card L = Nat.card H → L = H) → H.Normal) := by
  let K : Subgroup (DihedralGroup 4) :=
    { carrier := {x | x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2}
      one_mem' := Or.inl rfl
      mul_mem' := by
        have : ∀ a b : DihedralGroup 4, (a = 1 ∨ a = r 2 ∨ a = sr 0 ∨ a = sr 2) →
            (b = 1 ∨ b = r 2 ∨ b = sr 0 ∨ b = sr 2) →
            (a * b = 1 ∨ a * b = r 2 ∨ a * b = sr 0 ∨ a * b = sr 2) := by decide
        exact fun {a b} ha hb => this a b ha hb
      inv_mem' := by
        have : ∀ a : DihedralGroup 4, (a = 1 ∨ a = r 2 ∨ a = sr 0 ∨ a = sr 2) →
            (a⁻¹ = 1 ∨ a⁻¹ = r 2 ∨ a⁻¹ = sr 0 ∨ a⁻¹ = sr 2) := by decide
        exact fun {a} ha => this a ha }
  have hK : ∀ x, x ∈ K ↔ x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2 := fun _ => Iff.rfl
  have two : ∀ t : DihedralGroup 4, t * t = 1 → ∃ T : Subgroup (DihedralGroup 4),
      ∀ x, x ∈ T ↔ x = 1 ∨ x = t := by
    intro t ht
    refine ⟨{ carrier := {x | x = 1 ∨ x = t}, one_mem' := Or.inl rfl, mul_mem' := ?_,
              inv_mem' := ?_ }, fun _ => Iff.rfl⟩
    · rintro a b (rfl | rfl) (rfl | rfl)
      · exact Or.inl (one_mul _)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl ht
    · rintro a (rfl | rfl)
      · exact Or.inl inv_one
      · exact Or.inr (inv_eq_of_mul_eq_one_left ht)
  obtain ⟨H, hH⟩ := two (sr 0) (by decide)
  obtain ⟨L, hL⟩ := two (sr 2) (by decide)
  have zH : Subgroup.zpowers (sr 0 : DihedralGroup 4) = H :=
    le_antisymm (Subgroup.zpowers_le.2 ((hH _).2 (Or.inr rfl))) (fun x hx => by
      rcases (hH x).1 hx with rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _)
  have zL : Subgroup.zpowers (sr 2 : DihedralGroup 4) = L :=
    le_antisymm (Subgroup.zpowers_le.2 ((hL _).2 (Or.inr rfl))) (fun x hx => by
      rcases (hL x).1 hx with rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _)
  have hHK : H ≤ K := by
    intro x hx
    rw [hH] at hx
    rw [hK]
    rcases hx with rfl | rfl <;> simp
  have hLK : L ≤ K := by
    intro x hx
    rw [hL] at hx
    rw [hK]
    rcases hx with rfl | rfl <;> simp
  have ab : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
    have : ∀ a b : DihedralGroup 4, (a = 1 ∨ a = r 2 ∨ a = sr 0 ∨ a = sr 2) →
        (b = 1 ∨ b = r 2 ∨ b = sr 0 ∨ b = sr 2) → a * b = b * a := by decide
    exact fun a ha b hb => this a b ((hK a).1 ha) ((hK b).1 hb)
  have allN : ∀ M : Subgroup (DihedralGroup 4), M ≤ K → (M.subgroupOf K).Normal := by
    intro M _
    constructor
    intro x hx g
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    change (g : DihedralGroup 4) * x * (g : DihedralGroup 4)⁻¹ ∈ M
    rw [ab _ g.2 _ x.2, mul_inv_cancel_right]
    exact hx
  have hKn : K.Normal := by
    constructor
    intro x hx g
    rw [hK] at hx ⊢
    revert x g
    decide
  have idx : K.index = 2 := by
    rw [Subgroup.index_eq_two_iff]
    refine ⟨r 1, fun b => ?_⟩
    rw [hK, hK]
    rw [xor_iff_not_iff]
    revert b
    decide
  have hconj : cj (r 1) H = L := by
    ext x
    rw [mem_cj, hH, hL]
    revert x
    decide
  have ne : L ≠ H := by
    intro h
    have h1 : (sr 2 : DihedralGroup 4) ∈ H := h ▸ (hL _).2 (Or.inr rfl)
    rw [hH] at h1
    revert h1
    decide
  refine ⟨?_, ?_⟩
  · refine ⟨K, hK, idx, hKn, ab, allN, ?_⟩
    rw [zH, zL]
    refine ⟨hHK, hLK, allN H hHK, by decide, hconj, hconj ▸ ne, ?_, ?_⟩
    · intro hn
      have h1 := hn.conj_mem (sr 0) ((hH _).2 (Or.inr rfl)) (r 1)
      rw [hH] at h1
      revert h1
      decide
    · rintro ⟨k, hk, h⟩
      have h1 : (sr 2 : DihedralGroup 4) ∈ cj k H := by
        rw [h, hL]; exact Or.inr rfl
      rw [mem_cj, hH] at h1
      have : ∀ k : DihedralGroup 4, (k = 1 ∨ k = r 2 ∨ k = sr 0 ∨ k = sr 2) →
          ¬ (k⁻¹ * sr 2 * k = 1 ∨ k⁻¹ * sr 2 * k = sr 0) := by decide
      exact this k ((hK k).1 hk) h1
  · intro G _ H K hHK hKn _ huniq
    have h : ∀ g : G, cj g H = H := by
      intro g
      refine huniq _ ?_ ?_
      · intro x hx
        rw [mem_cj] at hx
        have := hKn.conj_mem _ (hHK hx) g
        have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
        rwa [e] at this
      · exact Subgroup.card_map_of_injective (MulAut.conj g).injective
    constructor
    intro x hx g
    rw [← h g, mem_cj]
    have e : g⁻¹ * (g * x * g⁻¹) * g = x := by group
    rwa [e]

/-! ### 07 -/

lemma core_eq_iInf {G : Type u} [Group G] (N : Subgroup G) :
    N.normalCore = ⨅ g : G, cj g N := by
  ext x
  rw [Subgroup.mem_iInf]
  constructor
  · intro h g
    rw [mem_cj]
    have := h g⁻¹
    rwa [inv_inv] at this
  · intro h g
    have := h g⁻¹
    rwa [mem_cj, inv_inv] at this

lemma part07b {G : Type u} [Group G] (H : Subgroup G) (n : ℕ) (hn : n ≠ 0)
    (h : Nat.card (Set.range fun a : G => cj a H) = n) :
    ∃ ρ : G →* Equiv.Perm (Fin n),
      ρ.ker = (⨅ g : G, cj g (Subgroup.normalizer (H : Set G))) ∧ ρ.ker.index ∣ n.factorial := by
  rw [card_conjugates] at h
  have hfin : Finite (G ⧸ Subgroup.normalizer (H : Set G)) :=
    Nat.finite_of_card_ne_zero (by rw [← Subgroup.index_eq_card, h]; exact hn)
  have e : G ⧸ Subgroup.normalizer (H : Set G) ≃ Fin n :=
    Finite.equivFinOfCardEq (by rw [← Subgroup.index_eq_card, h])
  let ρ : G →* Equiv.Perm (Fin n) :=
    e.permCongrHom.toMonoidHom.comp
      (MulAction.toPermHom G (G ⧸ Subgroup.normalizer (H : Set G)))
  have hker : ρ.ker = (Subgroup.normalizer (H : Set G)).normalCore := by
    rw [Subgroup.normalCore_eq_ker]
    exact MonoidHom.ker_mulEquiv_comp _ e.permCongrHom
  refine ⟨ρ, by rw [hker, core_eq_iInf], ?_⟩
  rw [Subgroup.index_ker]
  have := Subgroup.card_subgroup_dvd_card ρ.range
  rwa [Nat.card_perm, Nat.card_fin] at this

lemma part07a {G : Type u} [Group G] (H : Subgroup G)
    (h : Nat.card (Set.range fun a : G => cj a H) = 2) :
    ∃ M : Subgroup G, M.Normal ∧ M.index = 2 ∧ H ≤ M := by
  rw [card_conjugates] at h
  exact ⟨_, Subgroup.normal_of_index_eq_two h, h, Subgroup.le_normalizer⟩

lemma part07c {G : Type u} [Group G] [IsSimpleGroup G] (H : Subgroup G) (n : ℕ) (hn : 2 ≤ n)
    (h : Nat.card (Set.range fun a : G => cj a H) = n) : Nat.card G ∣ n.factorial := by
  obtain ⟨ρ, hker, hdvd⟩ := part07b H n (by omega) h
  rcases ρ.normal_ker.eq_bot_or_eq_top with hb | ht
  · rwa [hb, Subgroup.index_bot] at hdvd
  · exfalso
    have hN : Subgroup.normalizer (H : Set G) = ⊤ := by
      rw [eq_top_iff, ← ht, hker]
      exact (iInf_le _ 1).trans (le_of_eq (cj_one _))
    rw [card_conjugates, hN, Subgroup.index_top] at h
    omega

lemma part07two {G : Type u} [Group G] [IsSimpleGroup G] (H : Subgroup G) :
    Nat.card (Set.range fun a : G => cj a H) ≠ 2 := by
  intro h
  obtain ⟨M, hM, hi, -⟩ := part07a H h
  rcases hM.eq_bot_or_eq_top with rfl | rfl
  · rw [Subgroup.index_bot] at hi
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic G := isCyclic_of_prime_card hi
    letI := IsCyclic.commGroup (α := G)
    have hN : Subgroup.normalizer (H : Set G) = ⊤ := by
      have : H.Normal := inferInstance
      exact Subgroup.normalizer_eq_top H
    rw [card_conjugates, hN, Subgroup.index_top] at h
    omega
  · rw [Subgroup.index_top] at hi
    omega

lemma part07A5 (P : Subgroup (alternatingGroup (Fin 5))) (hP : Nat.card P = 5) :
    Nat.card (Set.range fun a : alternatingGroup (Fin 5) => cj a P) = 6 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hA : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  have hfac : (Nat.card (alternatingGroup (Fin 5))).factorization 5 = 1 := by
    rw [hA, show 60 = 5 * 12 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.Prime.factorization_self (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  let S : Sylow 5 (alternatingGroup (Fin 5)) :=
    Sylow.ofCard P (by rw [hfac, hP, pow_one])
  have hS : (S : Subgroup (alternatingGroup (Fin 5))) = P := rfl
  have hidx : P.index = 12 := by
    have := P.card_mul_index
    rw [hP, hA] at this
    omega
  have hcount : Nat.card (Set.range fun a : alternatingGroup (Fin 5) => cj a P) =
      Nat.card (Sylow 5 (alternatingGroup (Fin 5))) := by
    rw [card_conjugates, Sylow.card_eq_index_normalizer S]
    rfl
  have h1 : Nat.card (Sylow 5 (alternatingGroup (Fin 5))) ∣ 12 := by
    have := S.card_dvd_index
    rwa [hS, hidx] at this
  have h2 := card_sylow_modEq_one 5 (alternatingGroup (Fin 5))
  have h3 : Nat.card (Sylow 5 (alternatingGroup (Fin 5))) ≠ 1 := by
    intro h
    rw [← hcount, card_conjugates, Subgroup.index_eq_one] at h
    have : P.Normal := Subgroup.normalizer_eq_top_iff.1 h
    rcases this.eq_bot_or_eq_top with rfl | rfl
    · rw [Subgroup.card_bot] at hP
      omega
    · rw [Subgroup.card_top, hA] at hP
      omega
  rw [hcount]
  have hle := Nat.le_of_dvd (by norm_num) h1
  unfold Nat.ModEq at h2
  generalize Nat.card (Sylow 5 (alternatingGroup (Fin 5))) = m at h1 h2 h3 hle ⊢
  interval_cases m <;> omega

/-- x.grp.actions.subgroups-and-subsets.07.solution -/
theorem sub07 :
    (∀ (G : Type u) [Group G] (H : Subgroup G),
      -- (a)
      (Nat.card (Set.range fun a : G => cj a H) = 2 →
        ∃ M : Subgroup G, M.Normal ∧ M.index = 2 ∧ H ≤ M) ∧
      -- (b)
      (∀ n : ℕ, n ≠ 0 → Nat.card (Set.range fun a : G => cj a H) = n →
        ∃ ρ : G →* Equiv.Perm (Fin n),
          ρ.ker = (⨅ g : G, cj g (Subgroup.normalizer (H : Set G))) ∧
          ρ.ker.index ∣ n.factorial)) ∧
    -- (c)
    (∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] (H : Subgroup G) (n : ℕ), 2 ≤ n →
      Nat.card (Set.range fun a : G => cj a H) = n → Nat.card G ∣ n.factorial) ∧
    -- the check against A₅
    ((∃ P : Subgroup (alternatingGroup (Fin 5)), Nat.card P = 5) ∧
      (∀ P : Subgroup (alternatingGroup (Fin 5)), Nat.card P = 5 →
        Nat.card (Set.range fun a : alternatingGroup (Fin 5) => cj a P) = 6) ∧
      Nat.card (alternatingGroup (Fin 5)) = 60 ∧ 60 ∣ Nat.factorial 6) ∧
    -- no simple group, finite or not, has a subgroup with exactly two conjugates
    (∀ (G : Type u) [Group G] [IsSimpleGroup G] (H : Subgroup G),
      Nat.card (Set.range fun a : G => cj a H) ≠ 2) := by
  have hA : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  refine ⟨fun G _ H => ⟨part07a H, part07b H⟩, fun G _ _ _ H n hn h => part07c H n hn h,
    ⟨?_, part07A5, hA, by decide⟩, fun G _ _ H => part07two H⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact Sylow.exists_subgroup_card_pow_prime (G := alternatingGroup (Fin 5)) 5 (n := 1)
    (by rw [hA]; norm_num)

/-! ### 08 -/

open DihedralGroup in
/-- x.grp.actions.subgroups-and-subsets.08.solution -/
theorem sub08 :
    -- the statement that lines D, E, A, B, C prove
    (∀ (G : Type u) [Group G] (H : Subgroup G),
      H ≤ Subgroup.normalizer (H : Set G) ∧
      (H.subgroupOf (Subgroup.normalizer (H : Set G))).Normal ∧
      (∀ K : Subgroup G, H ≤ K → (H.subgroupOf K).Normal →
        K ≤ Subgroup.normalizer (H : Set G))) ∧
    -- line F is false in general
    (∃ H : Subgroup (DihedralGroup 3), ¬ (Subgroup.normalizer (H : Set (DihedralGroup 3))).Normal ∧
      ∃ g : DihedralGroup 3, ¬ cj g H ≤ Subgroup.normalizer (H : Set (DihedralGroup 3))) ∧
    -- nothing in the statement makes an index finite
    (∃ H K : Subgroup (Multiplicative ℤ), H ≤ K ∧ (H.subgroupOf K).Normal ∧ ¬ K.FiniteIndex) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H
    refine ⟨Subgroup.le_normalizer, Subgroup.normal_in_normalizer, ?_⟩
    intro K hHK hn
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hHK).1 hn
  · have ht : (sr 0 : DihedralGroup 3) * sr 0 = 1 := by decide
    let H : Subgroup (DihedralGroup 3) :=
      { carrier := {x | x = 1 ∨ x = sr 0}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have : ∀ a b : DihedralGroup 3, (a = 1 ∨ a = sr 0) → (b = 1 ∨ b = sr 0) →
              (a * b = 1 ∨ a * b = sr 0) := by decide
          exact fun {a b} ha hb => this a b ha hb
        inv_mem' := by
          have : ∀ a : DihedralGroup 3, (a = 1 ∨ a = sr 0) → (a⁻¹ = 1 ∨ a⁻¹ = sr 0) := by decide
          exact fun {a} ha => this a ha }
    have hH : ∀ x, x ∈ H ↔ x = 1 ∨ x = sr 0 := fun _ => Iff.rfl
    have hg : ¬ cj (r 1) H ≤ Subgroup.normalizer (H : Set (DihedralGroup 3)) := by
      intro h
      have h1 : (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 3) ∈ cj (r 1) H := by
        rw [mem_cj, hH]; right; decide
      have h2 := (Subgroup.mem_normalizer_iff.1 (h h1) (sr 0)).1 ((hH _).2 (Or.inr rfl))
      rw [hH] at h2
      revert h2
      decide
    refine ⟨H, ?_, r 1, hg⟩
    intro hn
    apply hg
    intro x hx
    rw [mem_cj] at hx
    have := hn.conj_mem _ (Subgroup.le_normalizer hx) (r 1)
    have e : r 1 * ((r 1)⁻¹ * x * r 1) * (r 1)⁻¹ = x := by group
    rwa [e] at this
  · refine ⟨⊥, ⊥, le_rfl, inferInstance, ?_⟩
    intro h
    apply h.index_ne_zero
    rw [Subgroup.index_bot]
    exact Nat.card_eq_zero_of_infinite

/-! ### 09 -/

lemma right_coset_stab {G : Type u} [Group G] (L : Subgroup G) (x : G) :
    MulAction.stabilizer G ((fun l => l * x) '' (L : Set G)) = L := by
  ext g
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    have : g * x ∈ g • ((fun l => l * x) '' (L : Set G)) :=
      ⟨x, ⟨1, L.one_mem, one_mul _⟩, rfl⟩
    rw [h] at this
    obtain ⟨l, hl, e⟩ := this
    have : l = g := mul_right_cancel e
    rwa [this] at hl
  · intro hg
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · rintro ⟨l, hl, e⟩
      refine ⟨g * l, L.mul_mem hg hl, ?_⟩
      change g * l * x = y
      change l * x = g⁻¹ * y at e
      rw [mul_assoc, e, mul_inv_cancel_left]
    · rintro ⟨l, hl, e⟩
      refine ⟨g⁻¹ * l, L.mul_mem (L.inv_mem hg) hl, ?_⟩
      change g⁻¹ * l * x = g⁻¹ * y
      rw [mul_assoc]
      exact congrArg _ e

/-- x.grp.actions.subgroups-and-subsets.09.solution -/
theorem sub09 (G : Type u) [Group G] :
    (∀ S : Set G, S.Finite → S.Nonempty →
      -- (a)
      ((Nat.card (MulAction.stabilizer G S) = S.ncard ↔
          ∃ s ∈ S, S = (fun k => k * s) '' (MulAction.stabilizer G S : Set G)) ∧
        (Nat.card (MulAction.stabilizer G S) = S.ncard →
          ∀ s ∈ S, S = (fun k => k * s) '' (MulAction.stabilizer G S : Set G))) ∧
      -- (b)
      (∀ (L : Subgroup G) (x : G), S = (fun l => l * x) '' (L : Set G) →
        L = MulAction.stabilizer G S)) ∧
    -- (c)
    (∀ (S : Set G), S.Finite → ∀ (L L' : Subgroup G) (x x' : G),
      S = (fun l => l * x) '' (L : Set G) → S = (fun l => l * x') '' (L' : Set G) → L = L') := by
  have b : ∀ (S : Set G) (L : Subgroup G) (x : G), S = (fun l => l * x) '' (L : Set G) →
      L = MulAction.stabilizer G S := by
    rintro S L x rfl
    exact (right_coset_stab L x).symm
  refine ⟨?_, fun S _ L L' x x' h h' => (b S L x h).trans (b S L' x' h').symm⟩
  intro S hfin hne
  refine ⟨?_, b S⟩
  have card : ∀ s : G, ((fun k => k * s) '' (MulAction.stabilizer G S : Set G)).ncard =
      Nat.card (MulAction.stabilizer G S) := by
    intro s
    rw [Set.ncard_image_of_injective _ (mul_left_injective s)]
    exact (Nat.card_coe_set_eq (MulAction.stabilizer G S : Set G)).symm
  have sub : ∀ s ∈ S, (fun k => k * s) '' (MulAction.stabilizer G S : Set G) ⊆ S := by
    rintro s hs _ ⟨k, hk, rfl⟩
    have : k • s ∈ k • S := Set.smul_mem_smul_set hs
    rwa [MulAction.mem_stabilizer_iff.1 hk] at this
  have all : Nat.card (MulAction.stabilizer G S) = S.ncard →
      ∀ s ∈ S, S = (fun k => k * s) '' (MulAction.stabilizer G S : Set G) := by
    intro h s hs
    exact (Set.eq_of_subset_of_ncard_le (sub s hs) (by rw [card, h]) hfin).symm
  refine ⟨⟨fun h => ?_, ?_⟩, all⟩
  · obtain ⟨s, hs⟩ := hne
    exact ⟨s, hs, all h s hs⟩
  · rintro ⟨s, -, e⟩
    conv_rhs => rw [e]
    exact (card s).symm

/-! ### 10 -/

lemma free_dvd (K α : Type*) [Group K] [MulAction K α]
    (h : ∀ a : α, MulAction.stabilizer K a = ⊥) : Nat.card K ∣ Nat.card α := by
  rw [Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd h), Nat.card_prod]
  exact dvd_mul_left _ _

lemma subsets_action (G : Type) [Group G] [Finite G] [DecidableEq G] (k : ℕ)
    (hc : Nat.gcd (Nat.card G) k = 1) :
    (∀ S : Set.powersetCard G k, MulAction.stabilizer G S = ⊥) ∧
      Nat.card G ∣ (Nat.card G).choose k := by
  have free : ∀ S : Set.powersetCard G k, MulAction.stabilizer G S = ⊥ := by
    intro S
    have hS : (S : Finset G).card = k := S.2
    let K := MulAction.stabilizer G S
    have hmem : ∀ g : K, ∀ s ∈ (S : Finset G), (g : G) * s ∈ (S : Finset G) := by
      intro g s hs
      have h1 : (g : G) • S = S := g.2
      have h2 : (g : G) • (S : Finset G) = (S : Finset G) := by
        rw [← Set.powersetCard.coe_smul, h1]
      have h3 : (g : G) • s ∈ (g : G) • (S : Finset G) := Finset.smul_mem_smul_finset hs
      rw [h2] at h3
      exact h3
    let : MulAction K (S : Finset G) :=
      { smul := fun g s => ⟨(g : G) * s.1, hmem g s.1 s.2⟩
        one_smul := fun s => Subtype.ext (one_mul _)
        mul_smul := fun g g' s => Subtype.ext (mul_assoc (g : G) (g' : G) s.1) }
    have hfree : ∀ s : (S : Finset G), MulAction.stabilizer K s = ⊥ := by
      intro s
      rw [eq_bot_iff]
      intro g hg
      have : (g : G) * s.1 = s.1 := congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 hg)
      rw [Subgroup.mem_bot]
      exact Subtype.ext (mul_eq_right.1 this)
    have h1 : Nat.card K ∣ k := by
      have := free_dvd K (S : Finset G) hfree
      rwa [Nat.card_eq_finsetCard, hS] at this
    have h2 : Nat.card K ∣ Nat.card G := Subgroup.card_subgroup_dvd_card K
    have h3 : Nat.card K ∣ 1 := hc ▸ Nat.dvd_gcd h2 h1
    exact Subgroup.card_eq_one.1 (Nat.dvd_one.1 h3)
  refine ⟨free, ?_⟩
  have := free_dvd G (Set.powersetCard G k) free
  rwa [Set.powersetCard.card] at this

lemma choose_dvd (n k : ℕ) (hn : n ≠ 0) (hc : Nat.gcd n k = 1) :
    n ∣ n.choose k := by
  have : NeZero n := ⟨hn⟩
  have h : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have := (subsets_action (Multiplicative (ZMod n)) k (by rwa [h])).2
  rwa [h] at this

/-- x.grp.actions.subgroups-and-subsets.10.solution -/
theorem sub10 :
    -- (a)
    (∀ p k : ℕ, p.Prime → 0 < k → k < p → p ∣ p.choose k) ∧
    -- the action: every orbit on the k-subsets has |G| elements
    (∀ (G : Type) [Group G] [Finite G] [DecidableEq G] (k : ℕ),
      Nat.gcd (Nat.card G) k = 1 → ∀ S : Set.powersetCard G k,
        Nat.card (MulAction.orbit G S) = Nat.card G) ∧
    -- (b)
    (∀ n k : ℕ, 2 ≤ n → 0 < k → k < n → Nat.gcd n k = 1 → n ∣ n.choose k) ∧
    -- (c)
    (Nat.gcd 4 2 ≠ 1 ∧ Nat.choose 4 2 = 6 ∧ ¬ 4 ∣ Nat.choose 4 2) ∧
    ((∀ g : ZMod 4, ({0, 2} : Finset (ZMod 4)).image (g + ·) = {0, 2} ↔ g = 0 ∨ g = 2) ∧
      Finset.univ.image (fun g : ZMod 4 => ({0, 2} : Finset (ZMod 4)).image (g + ·)) =
        {{0, 2}, {1, 3}} ∧ ({0, 2} : Finset (ZMod 4)) ≠ {1, 3}) := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · intro p k hp hk hkp
    refine choose_dvd p k hp.ne_zero ?_
    exact Nat.coprime_of_lt_prime (by omega) hkp hp
  · intro G _ _ _ k hc S
    have free := (subsets_action G k hc).1 S
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G S), free,
      ← Subgroup.index_eq_card, Subgroup.index_bot]
  · intro n k hn hk _ hc
    exact choose_dvd n k (by omega) hc

/-! ### 11 -/

lemma cyclic_fixed_all {G : Type u} [Group G]
    (h : ∀ (x a : G), cj a (Subgroup.zpowers x) = Subgroup.zpowers x) (H : Subgroup G) (a : G) :
    cj a H = H := by
  have key : ∀ (b : G), ∀ x ∈ H, b * x * b⁻¹ ∈ H := by
    intro b x hx
    have h1 : b * x * b⁻¹ ∈ cj b (Subgroup.zpowers x) := by
      rw [mem_cj]
      have e : b⁻¹ * (b * x * b⁻¹) * b = x := by group
      rw [e]
      exact Subgroup.mem_zpowers x
    rw [h x b] at h1
    exact Subgroup.zpowers_le.2 hx h1
  ext y
  rw [mem_cj]
  constructor
  · intro hy
    have := key a _ hy
    have e : a * (a⁻¹ * y * a) * a⁻¹ = y := by group
    rwa [e] at this
  · intro hy
    have := key a⁻¹ y hy
    rwa [inv_inv] at this

/-- x.grp.actions.subgroups-and-subsets.11.solution -/
theorem sub11 :
    -- (a) is true
    (∀ (G : Type u) [CommGroup G] (H : Subgroup G) (a : G), cj a H = H) ∧
    -- (b) is false
    ((∀ (H : Subgroup (QuaternionGroup 2)) (a : QuaternionGroup 2), cj a H = H) ∧
      ∃ x y : QuaternionGroup 2, x * y ≠ y * x) ∧
    -- (c) is true
    (∀ (G : Type u) [Group G], (∀ (x a : G), cj a (Subgroup.zpowers x) = Subgroup.zpowers x) →
      ∀ (H : Subgroup G) (a : G), cj a H = H) := by
  refine ⟨?_, ⟨?_, ?_⟩, fun G _ h => cyclic_fixed_all h⟩
  · intro G _ H a
    ext x
    rw [mem_cj, mul_comm a⁻¹ x, inv_mul_cancel_right]
  · apply cyclic_fixed_all
    have pow : ∀ a x : QuaternionGroup 2, ∃ k : Fin 4, a * x * a⁻¹ = x ^ (k : ℕ) := by decide
    have le : ∀ x a : QuaternionGroup 2, cj a (Subgroup.zpowers x) ≤ Subgroup.zpowers x := by
      intro x a
      unfold cj
      rw [MonoidHom.map_zpowers, Subgroup.zpowers_le]
      obtain ⟨k, hk⟩ := pow a x
      change a * x * a⁻¹ ∈ Subgroup.zpowers x
      rw [hk]
      exact Subgroup.npow_mem_zpowers _ _
    intro x a
    refine le_antisymm (le x a) ?_
    intro y hy
    rw [mem_cj]
    have := le x a⁻¹
    apply this
    rw [mem_cj, inv_inv]
    have e : a * (a⁻¹ * y * a) * a⁻¹ = y := by group
    rwa [e]
  · exact ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, by decide⟩

/-! ### 12 -/

open Equiv

abbrev S4 := Perm (Fin 4)

abbrev t12 : S4 := swap 0 1
abbrev t34 : S4 := swap 2 3
abbrev d12 : S4 := swap 0 1 * swap 2 3
abbrev d13 : S4 := swap 0 2 * swap 1 3
abbrev d14 : S4 := swap 0 3 * swap 1 2
/-- the 4-cycle (1 3 2 4) -/
abbrev c1 : S4 := swap 0 2 * swap 2 1 * swap 1 3
/-- the 4-cycle (1 4 2 3) -/
abbrev c2 : S4 := swap 0 3 * swap 3 1 * swap 1 2

def Vs : Finset S4 := {1, d12, d13, d14}
def Ws : Finset S4 := {1, t12, t34, d12}

def V : Subgroup S4 where
  carrier := Vs
  one_mem' := by decide
  mul_mem' := by
    have : ∀ a ∈ Vs, ∀ b ∈ Vs, a * b ∈ Vs := by decide
    exact fun {a b} ha hb => this a ha b hb
  inv_mem' := by
    have : ∀ a ∈ Vs, a⁻¹ ∈ Vs := by decide
    exact fun {a} ha => this a ha

def W : Subgroup S4 where
  carrier := Ws
  one_mem' := by decide
  mul_mem' := by
    have : ∀ a ∈ Ws, ∀ b ∈ Ws, a * b ∈ Ws := by decide
    exact fun {a b} ha hb => this a ha b hb
  inv_mem' := by
    have : ∀ a ∈ Ws, a⁻¹ ∈ Ws := by decide
    exact fun {a} ha => this a ha

lemma mem_V (x : S4) : x ∈ V ↔ x ∈ Vs := Iff.rfl
lemma mem_W (x : S4) : x ∈ W ↔ x ∈ Ws := Iff.rfl

instance : DecidablePred (· ∈ V) := fun x => inferInstanceAs (Decidable (x ∈ Vs))
instance : DecidablePred (· ∈ W) := fun x => inferInstanceAs (Decidable (x ∈ Ws))

lemma card_V : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]; decide
lemma card_W : Nat.card W = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_S4 : Nat.card S4 = 24 := by
  rw [Nat.card_perm, Nat.card_fin]; rfl

lemma nV : Subgroup.normalizer (V : Set S4) = ⊤ := by
  have : ∀ g : S4, ∀ h ∈ Vs, g * h * g⁻¹ ∈ Vs := by decide
  have : V.Normal := ⟨fun h hh g => this g h hh⟩
  exact Subgroup.normalizer_eq_top V

set_option maxRecDepth 20000 in
lemma cV : Subgroup.centralizer (V : Set S4) = V := by
  ext g
  rw [Subgroup.mem_centralizer_iff, mem_V]
  change (∀ h ∈ Vs, h * g = g * h) ↔ g ∈ Vs
  revert g
  decide

set_option maxRecDepth 20000 in
lemma cW : Subgroup.centralizer (W : Set S4) = W := by
  ext g
  rw [Subgroup.mem_centralizer_iff, mem_W]
  change (∀ h ∈ Ws, h * g = g * h) ↔ g ∈ Ws
  revert g
  decide

def Ns : Finset S4 := {1, t12, t34, d12, d13, d14, c1, c2}

set_option maxRecDepth 20000 in
lemma nW (g : S4) : g ∈ Subgroup.normalizer (W : Set S4) ↔ g ∈ Ns := by
  have key : ∀ g : S4, (∀ h : S4, h ∈ Ws ↔ g * h * g⁻¹ ∈ Ws) ↔ g ∈ Ns := by decide +kernel
  rw [Subgroup.mem_normalizer_iff]
  exact key g

lemma aut_le (A : Type) [Group A] [Finite A] (hA : Nat.card A = 4) : Nat.card (MulAut A) ≤ 6 := by
  classical
  have := Fintype.ofFinite A
  have hs : Fintype.card {v : A // v ≠ 1} = 3 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hA]
  let f : MulAut A → Perm {v : A // v ≠ 1} := fun φ =>
    φ.toEquiv.subtypeEquiv (fun a => by
      constructor
      · intro h h'
        exact h (φ.injective (h'.trans (map_one φ).symm))
      · intro h h'
        apply h
        subst h'
        exact map_one φ)
  have hf : Function.Injective f := by
    intro φ ψ h
    ext a
    by_cases ha : a = 1
    · subst ha; simp
    · have := congrArg (fun σ : Perm {v : A // v ≠ 1} => (σ ⟨a, ha⟩).1) h
      exact this
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, hs]
  decide

lemma autV : Nat.card (MulAut V) = 6 ∧
    ∀ φ : MulAut V, ∃ g ∈ Subgroup.normalizer (V : Set S4), ∀ v : V,
      (φ v : S4) = g * v * g⁻¹ := by
  have hn : V.Normal := Subgroup.normalizer_eq_top_iff.1 nV
  let f : S4 →* MulAut V := MulAut.conjNormal
  have hker : f.ker = V := by
    conv_rhs => rw [← cV]
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
    constructor
    · intro h x hx
      have := congrArg (fun φ : MulAut V => (φ ⟨x, hx⟩ : S4)) h
      replace this : g * x * g⁻¹ = x := this
      exact (mul_inv_eq_iff_eq_mul.1 this).symm
    · intro h
      refine MulEquiv.ext fun v => Subtype.ext ?_
      change (g * (v : S4) * g⁻¹) = v
      rw [mul_inv_eq_iff_eq_mul]
      exact (h v v.2).symm
  have hr : Nat.card f.range = 6 := by
    rw [← Subgroup.index_ker, hker]
    have := V.card_mul_index
    rw [card_V, card_S4] at this
    omega
  have h6 : Nat.card (MulAut V) = 6 := by
    have h1 := aut_le V card_V
    have h2 := Subgroup.card_le_card_group f.range
    omega
  refine ⟨h6, fun φ => ?_⟩
  have htop : f.range = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hr, h6])
  obtain ⟨g, hg⟩ : φ ∈ f.range := htop ▸ Subgroup.mem_top φ
  refine ⟨g, by rw [nV]; trivial, fun v => ?_⟩
  rw [← hg]
  rfl

lemma autW : Nat.card (MulAut W) = 6 := by
  have klein : ∀ (A : Subgroup S4) [DecidablePred (· ∈ A)], Nat.card A = 4 →
      (∀ a : A, a * a = 1) → IsKleinFour A := by
    intro A _ hA h
    refine ⟨hA, ?_⟩
    have h1 : Monoid.exponent A ∣ 2 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one (fun a => by rw [pow_two]; exact h a)
    rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h2 | h2
    · rw [Monoid.exp_eq_one_iff] at h2
      have : Nat.card A = 1 := Nat.card_of_subsingleton (1 : A)
      omega
    · exact h2
  have : IsKleinFour V := klein V card_V (by
    have : ∀ a ∈ Vs, a * a = 1 := by decide
    exact fun a => Subtype.ext (this a.1 a.2))
  have : IsKleinFour W := klein W card_W (by
    have : ∀ a ∈ Ws, a * a = 1 := by decide
    exact fun a => Subtype.ext (this a.1 a.2))
  have e : Nonempty (W ≃* V) := IsKleinFour.nonempty_mulEquiv
  obtain ⟨e⟩ := e
  rw [Nat.card_congr (MulAut.congr e).toEquiv]
  exact autV.1

set_option maxRecDepth 20000 in
/-- x.grp.actions.subgroups-and-subsets.12.solution -/
theorem sub12 :
    -- V
    (Subgroup.normalizer (V : Set S4) = ⊤ ∧ Subgroup.centralizer (V : Set S4) = V ∧
      (Subgroup.centralizer (V : Set S4)).relIndex (Subgroup.normalizer (V : Set S4)) = 6 ∧
      Nat.card (MulAut V) = 6 ∧
      (∀ φ : MulAut V, ∃ g ∈ Subgroup.normalizer (V : Set S4), ∀ v : V,
        (φ v : S4) = g * v * g⁻¹)) ∧
    -- W
    ((∀ g : S4, g ∈ Subgroup.normalizer (W : Set S4) ↔
        g ∈ ({1, t12, t34, d12, d13, d14, c1, c2} : Finset S4)) ∧
      ({1, t12, t34, d12, d13, d14, c1, c2} : Finset S4).card = 8 ∧
      Subgroup.centralizer (W : Set S4) = W ∧
      (Subgroup.centralizer (W : Set S4)).relIndex (Subgroup.normalizer (W : Set S4)) = 2 ∧
      Nat.card (MulAut W) = 6 ∧
      (∀ g ∈ Subgroup.normalizer (W : Set S4),
        (∀ w ∈ W, g * w * g⁻¹ = w) ∨
        (g * t12 * g⁻¹ = t34 ∧ g * t34 * g⁻¹ = t12 ∧ g * d12 * g⁻¹ = d12)) ∧
      (d13 ∈ Subgroup.normalizer (W : Set S4) ∧
        d13 * t12 * d13⁻¹ = t34 ∧ d13 * t34 * d13⁻¹ = t12 ∧ d13 * d12 * d13⁻¹ = d12)) := by
  refine ⟨⟨nV, cV, ?_, autV.1, autV.2⟩, nW, by decide, cW, ?_, autW, ?_, ?_⟩
  · rw [nV, cV, Subgroup.relIndex_top_right]
    have := V.card_mul_index
    rw [card_V, card_S4] at this
    omega
  · rw [cW]
    have hN : Nat.card (Subgroup.normalizer (W : Set S4)) = 8 := by
      have : (Subgroup.normalizer (W : Set S4) : Set S4) = (Ns : Set S4) := by
        ext g
        exact nW g
      change Nat.card ((Subgroup.normalizer (W : Set S4) : Set S4)) = 8
      rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      decide
    have h1 := (W.subgroupOf (Subgroup.normalizer (W : Set S4))).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv,
      card_W, hN] at h1
    unfold Subgroup.relIndex
    omega
  · intro g hg
    rw [nW] at hg
    have key : ∀ g ∈ Ns, (∀ w ∈ Ws, g * w * g⁻¹ = w) ∨
        (g * t12 * g⁻¹ = t34 ∧ g * t34 * g⁻¹ = t12 ∧ g * d12 * g⁻¹ = d12) := by decide +kernel
    exact key g hg
  · refine ⟨(nW _).2 (by decide), by decide, by decide, by decide⟩

end Arche.Lessons.Sol.L3.B15
