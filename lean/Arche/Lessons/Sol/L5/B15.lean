import Mathlib

/-!
Certificates for worked solutions: the mixed sheet on extensions, exercises 10 to 17.
-/

namespace Arche.Lessons.Sol.L5.B15

open Subgroup
open scoped commutatorElement

universe u v

/-! ### Exercise 10 -/

lemma step_three {G : Type u} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    (hP : normalizer (P : Set G) ≤ centralizer (P : Set G)) :
    ∃ K : Subgroup G, K.Normal ∧ IsComplement' K (P : Subgroup G) ∧
      (∀ a ∈ (P : Subgroup G), ∀ b ∈ (P : Subgroup G), a * b = b * a) ∧
      commutator G ≤ K ∧ ¬ p ∣ Nat.card (commutator G) := by
  have hab : ∀ a ∈ (P : Subgroup G), ∀ b ∈ (P : Subgroup G), a * b = b * a := by
    intro a ha b hb
    exact (mem_centralizer_iff.mp (hP (le_normalizer hb)) a ha)
  have hc := MonoidHom.ker_transferSylow_isComplement' P hP
  have hle : commutator G ≤ (MonoidHom.transferSylow P hP).ker := by
    rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (hab _ (MonoidHom.transferSylow P hP a).2 _ (MonoidHom.transferSylow P hP b).2)
  refine ⟨_, inferInstance, hc, hab, hle, fun h => ?_⟩
  exact MonoidHom.not_dvd_card_ker_transferSylow P hP (h.trans (card_dvd_of_le hle))

lemma S3_commutator : commutator (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) := by
  apply le_antisymm
  · rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    rw [Equiv.Perm.mem_alternatingGroup, commutatorElement_def]
    simp [mul_comm, Int.units_mul_self, ← mul_assoc]
  · intro x hx
    have h : ∀ x : Equiv.Perm (Fin 3), Equiv.Perm.sign x = 1 → ∃ a b, x = a * b * a⁻¹ * b⁻¹ := by
      decide
    obtain ⟨a, b, rfl⟩ := h x (Equiv.Perm.mem_alternatingGroup.mp hx)
    rw [_root_.commutator_def]
    exact commutator_mem_commutator (mem_top a) (mem_top b)

/-- x.grp.extensions.mixed-sheet.10.solution -/
theorem ms10 :
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      normalizer (P : Set G) ≤ centralizer (P : Set G) →
      ∃ K : Subgroup G, K.Normal ∧ IsComplement' K (P : Subgroup G) ∧
        (∀ a ∈ (P : Subgroup G), ∀ b ∈ (P : Subgroup G), a * b = b * a) ∧
        commutator G ≤ K ∧ ¬ p ∣ Nat.card (commutator G)) ∧
    (∀ (G : Type u) [Group G] [Finite G],
      (∀ a b : G, a * b = b * a) ↔
        ∀ (p : ℕ), p.Prime → ∀ P : Sylow p G,
          normalizer (P : Set G) ≤ centralizer (P : Set G)) ∧
    (∃ P : Sylow 2 (Equiv.Perm (Fin 3)),
      normalizer (P : Set (Equiv.Perm (Fin 3))) = (P : Subgroup (Equiv.Perm (Fin 3))) ∧
      centralizer (P : Set (Equiv.Perm (Fin 3))) = (P : Subgroup (Equiv.Perm (Fin 3))) ∧
      commutator (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) ∧
      Nat.card (commutator (Equiv.Perm (Fin 3))) = 3) := by
  refine ⟨fun G _ _ p _ P hP => step_three p P hP, fun G _ _ => ⟨?_, ?_⟩, ?_⟩
  · intro h p _ P x _
    exact mem_centralizer_iff.mpr fun y _ => h y x
  · intro h a b
    have h1 : Nat.card (commutator G) = 1 := by
      by_contra hne
      obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd hne
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨P⟩ : Nonempty (Sylow q G) := inferInstance
      obtain ⟨_, _, _, _, _, hn⟩ := step_three q P (h q hq P)
      exact hn hdvd
    have hbot : commutator G = ⊥ := card_eq_one.mp h1
    have : ⁅a, b⁆ ∈ commutator G := by
      rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
    rw [hbot, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact this
  · have hcard : Nat.card (zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
      rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 2 * 3 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hfac : (Nat.card (Equiv.Perm (Fin 3))).factorization 2 = 1 := by
      rw [h6, Nat.factorization_mul (by norm_num) (by norm_num)]
      simp [Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization Nat.prime_three]
    let P : Sylow 2 (Equiv.Perm (Fin 3)) :=
      Sylow.ofCard (zpowers (Equiv.swap (0 : Fin 3) 1)) (by rw [hcard, hfac, pow_one])
    have hmem : ∀ x : Equiv.Perm (Fin 3), x ∈ (P : Subgroup (Equiv.Perm (Fin 3))) ↔
        x = 1 ∨ x = Equiv.swap 0 1 := by
      intro x
      change x ∈ zpowers (Equiv.swap (0 : Fin 3) 1) ↔ _
      constructor
      · rintro ⟨k, rfl⟩
        have h2 : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · left; simp only [zpow_mul, h2, one_zpow]
        · right; simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
    have key : ∀ g : Equiv.Perm (Fin 3),
        (g * Equiv.swap 0 1 * g⁻¹ = 1 ∨ g * Equiv.swap 0 1 * g⁻¹ = Equiv.swap 0 1) →
        g = 1 ∨ g = Equiv.swap 0 1 := by decide
    have keyc : ∀ g : Equiv.Perm (Fin 3), Equiv.swap 0 1 * g = g * Equiv.swap 0 1 →
        g = 1 ∨ g = Equiv.swap 0 1 := by decide
    refine ⟨P, ?_, ?_, S3_commutator, ?_⟩
    · refine le_antisymm (fun g hg => ?_) le_normalizer
      rw [hmem]
      refine key g ((hmem _).mp ?_)
      exact (mem_normalizer_iff.mp hg _).mp ((hmem _).mpr (Or.inr rfl))
    · refine le_antisymm (fun g hg => ?_) (fun g hg => ?_)
      · rw [hmem]
        exact keyc g (mem_centralizer_iff.mp hg _ ((hmem _).mpr (Or.inr rfl)))
      · refine mem_centralizer_iff.mpr fun y hy => ?_
        rcases (hmem g).mp hg with rfl | rfl <;>
          rcases (hmem y).mp hy with rfl | rfl <;> simp
    · rw [S3_commutator, nat_card_alternatingGroup]
      simp [Nat.factorial]

/-! ### Exercise 11 -/

abbrev G2 := GL (Fin 2) (ZMod 2)

def natRep : Representation (ZMod 2) G2 (Fin 2 → ZMod 2) where
  toFun g := Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) (ZMod 2))
  map_one' := by rw [Units.val_one, Matrix.mulVecLin_one]; rfl
  map_mul' a b := by rw [Units.val_mul, Matrix.mulVecLin_mul]; rfl

def g1 : G2 := ⟨!![1, 1; 0, 1], !![1, 1; 0, 1], by decide, by decide⟩
def g2 : G2 := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

lemma no_fixed : ∀ v : Fin 2 → ZMod 2, natRep g1 v = v → natRep g2 v = v → v = 0 := by
  unfold natRep g1 g2; decide

lemma g_invertible_nonzero : ∀ (g : G2) (v : Fin 2 → ZMod 2), v ≠ 0 → natRep g v ≠ 0 := by
  intro g v hv h
  apply hv
  have := congrArg (natRep g⁻¹) h
  rw [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at this
  exact this

lemma card_G2 : Nat.card G2 = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- x.grp.extensions.mixed-sheet.11.solution -/
theorem ms11 :
    Nat.card G2 = 6 ∧ ringChar (ZMod 2) ∣ Nat.card G2 ∧
    Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 ∧
    (∀ (g : G2) (v : Fin 2 → ZMod 2),
      natRep g v = Matrix.mulVec (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) v) ∧
    (∀ W : Submodule (ZMod 2) (Fin 2 → ZMod 2), (∀ g : G2, ∀ v ∈ W, natRep g v ∈ W) →
      W = ⊥ ∨ W = ⊤) ∧
    Nonempty (G2 ≃* Equiv.Perm (Fin 3)) := by
  refine ⟨card_G2, ?_, by simp, fun _ _ => rfl, ?_, ?_⟩
  · rw [ZMod.ringChar_zmod_n, card_G2]; decide
  · intro W hW
    by_cases hb : W = ⊥
    · exact Or.inl hb
    right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hb
    by_contra htop
    have line : ∀ w ∈ W, w ≠ 0 → w = v := by
      intro w hw hw0
      by_contra hne
      apply htop
      have two : ∀ a b : Fin 2 → ZMod 2, a ≠ 0 → b ≠ 0 → b ≠ a →
          ∀ z, z = 0 ∨ z = a ∨ z = b ∨ z = a + b := by decide
      refine eq_top_iff.mpr fun z _ => ?_
      rcases two v w hv0 hw0 hne z with rfl | rfl | rfl | rfl
      · exact zero_mem _
      · exact hv
      · exact hw
      · exact add_mem hv hw
    have fix : ∀ g : G2, natRep g v = v := fun g =>
      line _ (hW g v hv) (g_invertible_nonzero g v hv0)
    exact hv0 (no_fixed v (fix g1) (fix g2))
  · let e : Fin 3 → (Fin 2 → ZMod 2) := ![![1, 0], ![0, 1], ![1, 1]]
    have perm : ∀ g : G2, ∀ i, ∃ j, natRep g (e i) = e j := by
      intro g i
      have h3 : ∀ w : Fin 2 → ZMod 2, w ≠ 0 → ∃ j, w = e j := by
        unfold e; decide
      have h4 : ∀ i, e i ≠ 0 := by unfold e; decide
      exact h3 _ (g_invertible_nonzero g _ (h4 i))
    have einj : Function.Injective e := by unfold e; decide
    choose σ hσ using perm
    have σ_mul : ∀ a b : G2, ∀ i, σ (a * b) i = σ a (σ b i) := by
      intro a b i
      apply einj
      rw [← hσ, map_mul, mul_apply_eq_comp, hσ, hσ]
    have σ_one : ∀ i, σ 1 i = i := by
      intro i
      apply einj
      rw [← hσ, map_one, one_apply_eq_self]
    let F : G2 →* Equiv.Perm (Fin 3) :=
      { toFun := fun g =>
          { toFun := σ g
            invFun := σ g⁻¹
            left_inv := fun i => by rw [← σ_mul, inv_mul_cancel, σ_one]
            right_inv := fun i => by rw [← σ_mul, mul_inv_cancel, σ_one] }
        map_one' := Equiv.ext σ_one
        map_mul' := fun a b => Equiv.ext (σ_mul a b) }
    have Finj : Function.Injective F := by
      rw [injective_iff_map_eq_one]
      intro g hg
      have h1 : ∀ i, natRep g (e i) = e i := by
        intro i
        have : σ g i = i := Equiv.congr_fun hg i
        rw [hσ, this]
      have h2 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
          M.mulVec ![1, 0] = ![1, 0] → M.mulVec ![0, 1] = ![0, 1] → M = 1 := by decide
      exact Units.ext (h2 _ (h1 0) (h1 1))
    have hcard : Nat.card G2 = Nat.card (Equiv.Perm (Fin 3)) := by
      rw [card_G2, Nat.card_eq_fintype_card]; decide
    exact ⟨MulEquiv.ofBijective F ((Nat.bijective_iff_injective_and_card F).mpr ⟨Finj, hcard⟩)⟩

/-! ### Exercise 12 -/

lemma central_of_trivial_inter {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (h : N ⊓ commutator G = ⊥) : N ≤ center G := by
  intro n hn
  rw [mem_center_iff]
  intro g
  have h1 : ⁅n, g⁆ ∈ N := by
    have : ⁅n, g⁆ = n * (g * n⁻¹ * g⁻¹) := by rw [commutatorElement_def]; group
    rw [this]
    exact mul_mem hn ((inferInstance : N.Normal).conj_mem _ (inv_mem hn) g)
  have h2 : ⁅n, g⁆ ∈ commutator G := by
    rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
  have : ⁅n, g⁆ ∈ N ⊓ commutator G := ⟨h1, h2⟩
  rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
  exact this.symm

lemma center_quotient {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (h : N ⊓ commutator G = ⊥) : center (G ⧸ N) = (center G).map (QuotientGroup.mk' N) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    refine ⟨g, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_center_iff]
    intro k
    have h1 : ⁅g, k⁆ ∈ N := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      exact (mem_center_iff.mp hx _).symm
    have h2 : ⁅g, k⁆ ∈ commutator G := by
      rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
    have : ⁅g, k⁆ ∈ N ⊓ commutator G := ⟨h1, h2⟩
    rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact this.symm
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_center_iff]
    intro x
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective N x
    rw [← map_mul, ← map_mul, mem_center_iff.mp hz k]

instance : DecidableEq (QuaternionGroup 2) := inferInstance

def q8ToV4 : QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun x := match x with
    | .a i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 2 * 2) (ZMod 2) i, 0)
    | .xa i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 2 * 2) (ZMod 2) i, 1)
  map_one' := by decide
  map_mul' := by decide

/-- x.grp.extensions.mixed-sheet.12.solution -/
theorem ms12 :
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], N ⊓ commutator G = ⊥ →
      N ≤ center G ∧ center (G ⧸ N) = (center G).map (QuotientGroup.mk' N)) ∧
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], N ⊓ commutator G = ⊥ →
      ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧
    ((alternatingGroup (Fin 3)).Normal ∧
      (∀ a ∈ alternatingGroup (Fin 3), ∀ b ∈ alternatingGroup (Fin 3), a * b = b * a) ∧
      ¬ alternatingGroup (Fin 3) ≤ center (Equiv.Perm (Fin 3))) ∧
    (∃ N : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)), ∃ _ : N.Normal,
      N = (⊥ : Subgroup (Equiv.Perm (Fin 3))).prod ⊤ ∧
      N ⊓ commutator (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) = ⊥ ∧
      Nonempty ((Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) ⧸ N ≃* Equiv.Perm (Fin 3)) ∧
      ¬ commutator (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) ≤ N) ∧
    (∀ (G : Type u) [Group G], center G ⊓ commutator G = ⊥ → center (G ⧸ center G) = ⊥) ∧
    (center (QuaternionGroup 2) = commutator (QuaternionGroup 2) ∧
      Nonempty (QuaternionGroup 2 ⧸ center (QuaternionGroup 2) ≃*
        Multiplicative (ZMod 2 × ZMod 2)) ∧
      center (QuaternionGroup 2 ⧸ center (QuaternionGroup 2)) = ⊤) := by
  refine ⟨fun G _ N _ h => ⟨central_of_trivial_inter N h, center_quotient N h⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ N _ h a _ b hb
    exact mem_center_iff.mp (central_of_trivial_inter N h hb) a
  · refine ⟨inferInstance, ?_, ?_⟩
    · have : ∀ a b : Equiv.Perm (Fin 3), Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 →
          a * b = b * a := by decide
      intro a ha b hb
      exact this a b (Equiv.Perm.mem_alternatingGroup.mp ha) (Equiv.Perm.mem_alternatingGroup.mp hb)
    · intro h
      have hm : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ∈ alternatingGroup (Fin 3) :=
        Equiv.Perm.mem_alternatingGroup.mpr (by decide)
      have := mem_center_iff.mp (h hm) (Equiv.swap 0 1)
      revert this; decide
  · let N : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) := (⊥ : Subgroup _).prod ⊤
    have hN : N = (MonoidHom.fst (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2))).ker := by
      ext x; simp [N, mem_prod]
    have : N.Normal := hN ▸ inferInstance
    have hsnd : commutator (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) ≤
        (MonoidHom.snd (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2))).ker :=
      Group.Abelianization.commutator_le_ker _
    refine ⟨N, this, rfl, ?_, ?_, ?_⟩
    · rw [eq_bot_iff]
      rintro x ⟨hx, hc⟩
      have h1 : x.1 = 1 := by simpa [N, mem_prod] using hx
      have h2 : x.2 = 1 := by simpa [mem_prod] using hsnd hc
      exact Prod.ext h1 h2
    · exact ⟨(QuotientGroup.quotientMulEquivOfEq hN).trans
        (QuotientGroup.quotientKerEquivOfSurjective _ fun y => ⟨(y, 1), rfl⟩)⟩
    · intro h
      have hm : ⁅((Equiv.swap (0 : Fin 3) 1, 1) : Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)),
          (Equiv.swap 1 2, 1)⁆ ∈ commutator (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) := by
        rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
      have h1 := h hm
      simp only [N, mem_prod, mem_bot, mem_top, and_true] at h1
      revert h1
      change ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2⁆ = 1 → False
      rw [commutatorElement_def]; decide
  · intro G _ h
    rw [center_quotient (center G) h, QuotientGroup.map_mk'_self]
  · have hcomm : ∀ x y : QuaternionGroup 2, ∀ g, g * ⁅x, y⁆ = ⁅x, y⁆ * g := by
      simp only [commutatorElement_def]; decide
    have h1 : commutator (QuaternionGroup 2) ≤ center (QuaternionGroup 2) := by
      rw [_root_.commutator_def, commutator_le]
      intro x _ y _
      exact mem_center_iff.mpr (hcomm x y)
    have h2 : center (QuaternionGroup 2) ≤ commutator (QuaternionGroup 2) := by
      intro z hz
      have : ∀ z : QuaternionGroup 2, (∀ g, g * z = z * g) →
          z = 1 ∨ z = ⁅(QuaternionGroup.a 1 : QuaternionGroup 2), QuaternionGroup.xa 0⁆ := by
        simp only [commutatorElement_def]; decide
      rcases this z (mem_center_iff.mp hz) with rfl | rfl
      · exact one_mem _
      · rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
    have hz := le_antisymm h2 h1
    have hk : q8ToV4.ker = center (QuaternionGroup 2) := by
      ext z
      rw [MonoidHom.mem_ker, mem_center_iff]
      revert z; decide
    have hs : Function.Surjective q8ToV4 := by unfold Function.Surjective; decide
    let e : QuaternionGroup 2 ⧸ center (QuaternionGroup 2) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
      (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective _ hs)
    refine ⟨hz, ⟨e⟩, ?_⟩
    rw [eq_top_iff]
    intro x _
    rw [mem_center_iff]
    intro y
    apply e.injective
    rw [map_mul, map_mul, mul_comm]

/-! ### Exercise 13 -/

/-- x.grp.extensions.mixed-sheet.13.solution -/
theorem ms13 :
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      commutator G = ⊤ → p ∣ Nat.card G →
      (∀ a ∈ (P : Subgroup G), ∀ b ∈ (P : Subgroup G), a * b = b * a) →
      normalizer (P : Set G) ≠ centralizer (P : Set G)) ∧
    (∀ (G : Type u) [Group G] (P : Subgroup G), (¬ ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) →
      normalizer (P : Set G) ≠ centralizer (P : Set G)) := by
  refine ⟨?_, ?_⟩
  · intro G _ _ p _ P hG hp _ heq
    obtain ⟨K, _, hc, _, hle, _⟩ := step_three p P heq.le
    have hK : K = ⊤ := top_le_iff.mp (hG ▸ hle)
    have hcard := hc.card_mul_card
    rw [hK, card_top] at hcard
    have h1 : Nat.card (P : Subgroup G) = 1 :=
      Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := G)) (by rw [hcard, mul_one])
    exact P.ne_bot_of_dvd_card hp (card_eq_one.mp h1)
  · intro G _ P hP heq
    apply hP
    intro a ha b hb
    have : b ∈ centralizer (P : Set G) := heq ▸ le_normalizer hb
    exact mem_centralizer_iff.mp this a ha

/-! ### Exercise 14 -/

section Ex14

open Complex Matrix
open scoped ComplexOrder

def q (z : ℂ) (i : ZMod 6) : ℂ := z ^ i.val

lemma q_zero (z : ℂ) : q z 0 = 1 := by simp [q]

lemma q_add {z : ℂ} (hz : z ^ 6 = 1) (i j : ZMod 6) : q z (i + j) = q z i * q z j := by
  unfold q
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ hz).symm

lemma q_sub {z : ℂ} (hz : z ^ 6 = 1) (i j : ZMod 6) : q z (i - j) = q z i * q z (-j) := by
  rw [sub_eq_add_neg, q_add hz]

lemma q_cancel {z : ℂ} (hz : z ^ 6 = 1) (i : ZMod 6) : q z i * q z (-i) = 1 := by
  rw [← q_add hz, add_neg_cancel, q_zero]

/-- The two-dimensional representations of the dihedral group. -/
def rhoD (z : ℂ) (hz : z ^ 6 = 1) : DihedralGroup 6 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := match g with
    | .r i => !![q z i, 0; 0, q z (-i)]
    | .sr i => !![0, q z (-i); q z i, 0]
  map_one' := by
    change !![q z 0, 0; 0, q z (-0)] = 1
    rw [neg_zero, q_zero, one_fin_two]
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, mul_fin_two, mul_zero, zero_mul, add_zero, zero_add,
        neg_add, neg_sub, q_add hz, q_sub hz, mul_comm]

def chiD (e d : ℂ) (he : e ^ 6 = 1) (he2 : e * e = 1) (hd : d * d = 1) : DihedralGroup 6 →* ℂ where
  toFun g := match g with
    | .r i => q e i
    | .sr i => d * q e i
  map_one' := q_zero e
  map_mul' a b := by
    have neg : ∀ i : ZMod 6, q e (-i) = q e i := by
      intro i
      have h1 : q e i * q e i = 1 := by
        unfold q
        rw [← mul_pow, he2, one_pow]
      calc q e (-i) = q e (-i) * (q e i * q e i) := by rw [h1, mul_one]
        _ = q e i * (q e i * q e (-i)) := by ring
        _ = q e i := by rw [q_cancel he, mul_one]
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, q_add he, q_sub he, neg]
    · ring
    · ring
    · linear_combination (-(q e i * q e j)) * hd

/-- The two-dimensional representations of the dicyclic group of order twelve. -/
def rhoQ (z : ℂ) (hz : z ^ 6 = 1) : QuaternionGroup 3 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := match g with
    | .a i => !![q z i, 0; 0, q z (-i : ZMod 6)]
    | .xa i => !![0, z ^ 3 * q z (-i : ZMod 6); q z i, 0]
  map_one' := by
    change !![q z 0, 0; 0, q z (-0)] = 1
    rw [neg_zero, q_zero, one_fin_two]
  map_mul' a b := by
    have h3 : q z (3 : ZMod 6) = z ^ 3 := rfl
    have h3' : q z (-3 : ZMod 6) = z ^ 3 := rfl
    have h33 : z ^ 3 * z ^ 3 = 1 := by rw [← pow_add]; exact hz
    have key : ∀ i j : ZMod 6, q z (3 + j - i) = z ^ 3 * q z j * q z (-i) := by
      intro i j; rw [q_sub hz, q_add hz, h3]
    have key' : ∀ i j : ZMod 6, q z (-(3 + j - i)) = z ^ 3 * q z (-j) * q z i := by
      intro i j
      rw [show -(3 + j - i) = -3 + -j + i by ring, q_add hz, q_add hz, h3']
    rcases a with i | i <;> rcases b with j | j
    · change !![q z (i + j), 0; 0, q z (-(i + j))] = _
      simp only [mul_fin_two, mul_zero, zero_mul, add_zero, zero_add, neg_add, q_add hz]
    · change !![0, z ^ 3 * q z (-(j - i)); q z (j - i), 0] = _
      simp only [mul_fin_two, mul_zero, zero_mul, add_zero, zero_add, neg_sub, q_sub hz]
      congr 1
      ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
    · change !![0, z ^ 3 * q z (-(i + j)); q z (i + j), 0] = _
      simp only [mul_fin_two, mul_zero, zero_mul, add_zero, zero_add, neg_add, q_add hz]
      ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
    · change !![q z (3 + j - i), 0; 0, q z (-(3 + j - i))] = _
      rw [key, key']
      simp only [mul_fin_two, mul_zero, zero_mul, add_zero, zero_add]
      ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

def chiQ (h : ℂ) (h4 : h ^ 4 = 1) : QuaternionGroup 3 →* ℂ where
  toFun g := match g with
    | .a i => q (h ^ 2) i
    | .xa i => h * q (h ^ 2) i
  map_one' := q_zero _
  map_mul' a b := by
    have he : (h ^ 2) ^ 6 = 1 := by
      rw [← pow_mul, show 2 * 6 = 4 * 3 from rfl, pow_mul, h4, one_pow]
    have he2 : h ^ 2 * h ^ 2 = 1 := by rw [← pow_add]; exact h4
    have neg : ∀ i : ZMod 6, q (h ^ 2) (-i) = q (h ^ 2) i := by
      intro i
      have h1 : q (h ^ 2) i * q (h ^ 2) i = 1 := by
        unfold q
        rw [← mul_pow, he2, one_pow]
      calc q (h ^ 2) (-i) = q (h ^ 2) (-i) * (q (h ^ 2) i * q (h ^ 2) i) := by rw [h1, mul_one]
        _ = q (h ^ 2) i * (q (h ^ 2) i * q (h ^ 2) (-i)) := by ring
        _ = q (h ^ 2) i := by rw [q_cancel he, mul_one]
    have key : ∀ i j : ZMod 6, q (h ^ 2) (3 + j - i) = h ^ 2 * q (h ^ 2) j * q (h ^ 2) i := by
      intro i j
      rw [q_sub he, q_add he, neg]
      congr 2
      change (h ^ 2) ^ 3 = h ^ 2
      rw [pow_succ, sq (h ^ 2), he2, one_mul]
    rcases a with i | i <;> rcases b with j | j
    · exact q_add he i j
    · change h * q (h ^ 2) (j - i) = q (h ^ 2) i * (h * q (h ^ 2) j)
      rw [q_sub he, neg]; ring
    · change h * q (h ^ 2) (i + j) = h * q (h ^ 2) i * q (h ^ 2) j
      rw [q_add he]; ring
    · change q (h ^ 2) (3 + j - i) = h * q (h ^ 2) i * (h * q (h ^ 2) j)
      rw [key]; ring

/-- A group of order twelve with four characters of degree one and two representations of
degree two whose regular-character identity holds has the matching Wedderburn decomposition. -/
lemma wedderburn {G : Type} [Group G] [Fintype G] [DecidableEq G] (hG : Fintype.card G = 12)
    (χ : Fin 4 → (G →* ℂ)) (ρ : Fin 2 → (G →* Matrix (Fin 2) (Fin 2) ℂ))
    (reg : ∀ g : G, ∑ k, χ k g + 2 * ∑ j, (ρ j g).trace = if g = 1 then 12 else 0) :
    Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] (Fin 4 → ℂ) × (Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)) := by
  let F : G →* (Fin 4 → ℂ) × (Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :=
    (MonoidHom.pi χ).prod (MonoidHom.pi ρ)
  let Φ := MonoidAlgebra.lift ℂ ((Fin 4 → ℂ) × (Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)) G F
  let Ψ : (Fin 4 → ℂ) × (Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun x g => (∑ k, χ k g⁻¹ * x.1 k + 2 * ∑ j, (ρ j g⁻¹ * x.2 j).trace) / 12
      map_add' := by
        intro x y; funext g
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Matrix.trace_add,
          Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro c x; funext g
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Matrix.mul_smul,
          Matrix.trace_smul, RingHom.id_apply, mul_left_comm _ c, ← Finset.mul_sum]
        ring }
  let coeff : MonoidAlgebra ℂ G →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun x g => x.coeff g
      map_add' := fun x y => by funext g; simp
      map_smul' := fun c x => by funext g; simp }
  have hcomp : Ψ ∘ₗ Φ.toLinearMap = coeff := by
    apply (MonoidAlgebra.basis G ℂ).ext
    intro h
    funext g
    have hΦ : Φ (MonoidAlgebra.single h 1) = F h := by simp [Φ]
    have h1 : (MonoidAlgebra.basis G ℂ) h = MonoidAlgebra.single h 1 := rfl
    rw [h1, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΦ]
    change (∑ k, χ k g⁻¹ * χ k h + 2 * ∑ j, (ρ j g⁻¹ * ρ j h).trace) / 12 =
      (MonoidAlgebra.single h (1 : ℂ)).coeff g
    simp only [← map_mul]
    rw [reg, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hg : h = g
    · subst hg; rw [inv_mul_cancel, if_pos rfl, if_pos rfl]; norm_num
    · rw [if_neg (fun e => hg (inv_mul_eq_one.mp e).symm), if_neg (fun e => hg e.symm)]; norm_num
  have inj : Function.Injective Φ.toLinearMap := by
    intro x y hxy
    have h := congrArg Ψ hxy
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, hcomp] at h
    exact MonoidAlgebra.coeff_injective (Finsupp.ext fun g => congrFun h g)
  have : Module.Finite ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  have hdim : Module.finrank ℂ (MonoidAlgebra ℂ G) =
      Module.finrank ℂ ((Fin 4 → ℂ) × (Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℂ), hG, Module.finrank_prod,
      Module.finrank_pi, Module.finrank_pi_fintype]
    simp [Module.finrank_matrix]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp inj
  exact ⟨AlgEquiv.ofBijective Φ ⟨inj, surj⟩⟩

lemma real_trace {G : Type} [Group G] [Fintype G] {n : ℕ} (M : G →* Matrix (Fin n) (Fin n) ℂ)
    (conj : ∀ g : G, ∃ c : G, c * g * c⁻¹ = g⁻¹) (g : G) : (M g).trace.im = 0 := by
  classical
  let H := ∑ h : G, (M h)ᴴ * M h
  have hH : H.PosDef := by
    change (∑ h : G, (M h)ᴴ * M h).PosDef
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 1), map_one, conjTranspose_one, one_mul]
    exact Matrix.PosDef.one.add_posSemidef
      (posSemidef_sum _ fun h _ => posSemidef_conjTranspose_mul_self _)
  have inv : (M g)ᴴ * H * M g = H := by
    simp only [H, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    simp [map_mul, conjTranspose_mul, mul_assoc]
  have h2 : (M g)ᴴ * H = H * M g⁻¹ := by
    have := congrArg (· * M g⁻¹) inv
    simpa only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] using this
  obtain ⟨U, hU⟩ := hH.isUnit
  have h3 : (M g)ᴴ = U.val * M g⁻¹ * (U⁻¹).val := by
    rw [hU, ← h2, ← hU, mul_assoc, Units.mul_inv, mul_one]
  have h4 := congrArg Matrix.trace h3
  rw [trace_conjTranspose, trace_units_conj] at h4
  have h5 : (M g⁻¹).trace = (M g).trace := by
    obtain ⟨c, hc⟩ := conj g
    let V : (Matrix (Fin n) (Fin n) ℂ)ˣ := Units.map M (toUnits c)
    have : M g⁻¹ = V.val * M g * (V⁻¹).val := by
      rw [← hc, map_mul, map_mul]; rfl
    rw [this, trace_units_conj]
  rw [h5] at h4
  exact conj_eq_iff_im.mp h4

def d12ToD6 : DihedralGroup 12 →* DihedralGroup 6 where
  toFun g := match g with
    | .r i => .r (ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) i)
    | .sr i => .sr (ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) i)
  map_one' := by decide
  map_mul' := by decide

lemma d12iso : Nonempty (DihedralGroup 12 ⧸ center (DihedralGroup 12) ≃* DihedralGroup 6) := by
  have hk : d12ToD6.ker = center (DihedralGroup 12) := by
    ext x
    rw [MonoidHom.mem_ker, mem_center_iff]
    revert x; decide
  have hs : Function.Surjective d12ToD6 := by unfold Function.Surjective; decide
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hs)⟩

/-- x.grp.extensions.mixed-sheet.14.solution -/
theorem ms14 :
    Nonempty (MonoidAlgebra ℂ (DihedralGroup 6) ≃ₐ[ℂ]
      (Fin 4 → ℂ) × (Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)) ∧
    Nonempty (MonoidAlgebra ℂ (QuaternionGroup 3) ≃ₐ[ℂ]
      (Fin 4 → ℂ) × (Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)) ∧
    ((∃ l : QuaternionGroup 3 →* ℂ, l (.xa 0) = Complex.I) ∧
      ∀ (n : ℕ) (M : DihedralGroup 6 →* Matrix (Fin n) (Fin n) ℂ) (g : DihedralGroup 6),
        (M g).trace.im = 0 ∧ (M g).trace ≠ Complex.I) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nonempty (G ⧸ center G ≃* DihedralGroup 6)) ∧
    ((center (DihedralGroup 12) : Set (DihedralGroup 12)) = {1, DihedralGroup.r 6} ∧
      Nonempty (DihedralGroup 12 ⧸ center (DihedralGroup 12) ≃* DihedralGroup 6)) ∧
    ¬ ∃ (G : Type u) (_ : Group G), Nonempty (G ⧸ center G ≃* QuaternionGroup 3) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (n := 2) (by norm_num)
  set z : ℂ := (1 + w) / 2 with hzdef
  have z2 : z ^ 2 = z - 1 := by rw [hzdef]; linear_combination (1 / 4 : ℂ) * hw
  have z3 : z ^ 3 = -1 := by linear_combination (z + 1) * z2
  have z6 : z ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, z3]; norm_num
  have z4 : z ^ 4 = -z := by rw [show 4 = 3 + 1 from rfl, pow_add, z3]; ring
  have z5 : z ^ 5 = 1 - z := by
    rw [show 5 = 3 + 2 from rfl, pow_add, z3, z2]; ring
  have z8 : z ^ 8 = z - 1 := by
    rw [show 8 = 6 + 2 from rfl, pow_add, z6, z2, one_mul]
  have z10 : z ^ 10 = -z := by
    rw [show 10 = 6 + 4 from rfl, pow_add, z6, z4, one_mul]
  have zz : (z ^ 2) ^ 6 = 1 := by rw [← pow_mul, show 2 * 6 = 6 * 2 from rfl, pow_mul, z6, one_pow]
  have one6 : (1 : ℂ) ^ 6 = 1 := one_pow _
  have neg6 : (-1 : ℂ) ^ 6 = 1 := by norm_num
  have m1 : (-1 : ℂ) * -1 = 1 := by norm_num
  have o1 : (1 : ℂ) * 1 = 1 := one_mul _
  have I4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have nI4 : (-Complex.I) ^ 4 = 1 := by rw [Even.neg_pow (by decide)]; exact I4
  have h14 : (1 : ℂ) ^ 4 = 1 := one_pow _
  have hn14 : (-1 : ℂ) ^ 4 = 1 := by norm_num
  have v : ((0 : ZMod 6).val = 0) ∧ ((1 : ZMod 6).val = 1) ∧ ((2 : ZMod 6).val = 2) ∧
      ((3 : ZMod 6).val = 3) ∧ ((4 : ZMod 6).val = 4) ∧ ((5 : ZMod 6).val = 5) := by decide
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := v
  have n : ((-0 : ZMod 6) = 0) ∧ ((-1 : ZMod 6) = 5) ∧ ((-2 : ZMod 6) = 4) ∧
      ((-3 : ZMod 6) = 3) ∧ ((-4 : ZMod 6) = 2) ∧ ((-5 : ZMod 6) = 1) := by decide
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := n
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine wedderburn (by rw [DihedralGroup.card])
      ![chiD 1 1 one6 o1 o1, chiD 1 (-1) one6 o1 m1, chiD (-1) 1 neg6 m1 o1,
        chiD (-1) (-1) neg6 m1 m1] ![rhoD z z6, rhoD (z ^ 2) zz] ?_
    intro g
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rcases g with i | i
    all_goals
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
    · have h0 : (DihedralGroup.r i = 1) = (i = 0) := by
        rw [DihedralGroup.one_def, DihedralGroup.r.injEq]
      change q 1 i + q 1 i + q (-1) i + q (-1) i +
        2 * ((!![q z i, 0; 0, q z (-i)]).trace + (!![q (z ^ 2) i, 0; 0, q (z ^ 2) (-i)]).trace) =
        if DihedralGroup.r i = 1 then 12 else 0
      simp only [h0, trace_fin_two_of]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [q, n0, n1, n2, n3, n4, n5, v0, v1, v2, v3, v4, v5] <;>
        simp only [← pow_mul, Nat.reduceMul, z2, z3, z4, z5, z6, z8, z10, pow_zero, pow_one] <;>
        split_ifs with h <;> first
          | exact absurd h (by decide)
          | (ring_nf; simp only [z2, z3, z4, z5]; ring)
          | ring
    · have h0 : ¬ (DihedralGroup.sr i = 1) := by
        rw [DihedralGroup.one_def]; exact fun h => by cases h
      change 1 * q 1 i + -1 * q 1 i + 1 * q (-1) i + -1 * q (-1) i +
        2 * ((!![0, q z (-i); q z i, 0]).trace + (!![0, q (z ^ 2) (-i); q (z ^ 2) i, 0]).trace) =
        if DihedralGroup.sr i = 1 then 12 else 0
      rw [if_neg h0, trace_fin_two_of, trace_fin_two_of]
      ring
  · refine wedderburn (by rw [QuaternionGroup.card])
      ![chiQ 1 h14, chiQ (-1) hn14, chiQ Complex.I I4, chiQ (-Complex.I) nI4]
      ![rhoQ z z6, rhoQ (z ^ 2) zz] ?_
    intro g
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have nI2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq]; exact I2
    have s1 : (1 : ℂ) ^ 2 = 1 := one_pow _
    have sn : (-1 : ℂ) ^ 2 = 1 := by norm_num
    rcases g with i | i
    all_goals
      change ZMod 6 at i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
    · have h0 : (QuaternionGroup.a (n := 3) i = 1) = (i = 0) := by
        rw [QuaternionGroup.one_def, QuaternionGroup.a.injEq]
      change q (1 ^ 2) i + q ((-1) ^ 2) i + q (Complex.I ^ 2) i + q ((-Complex.I) ^ 2) i +
        2 * ((!![q z i, 0; 0, q z (-i : ZMod 6)]).trace +
          (!![q (z ^ 2) i, 0; 0, q (z ^ 2) (-i : ZMod 6)]).trace) =
        if QuaternionGroup.a (n := 3) i = 1 then 12 else 0
      simp only [h0, trace_fin_two_of, I2, nI2, s1, sn]
      ring
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [q, n0, n1, n2, n3, n4, n5, v0, v1, v2, v3, v4, v5] <;>
        simp only [← pow_mul, Nat.reduceMul, z2, z3, z4, z5, z6, z8, z10, pow_zero, pow_one] <;>
        split_ifs with h <;> first
          | exact absurd h (by decide)
          | (ring_nf; simp only [z2, z3, z4, z5]; ring)
          | ring
    · have h0 : ¬ (QuaternionGroup.xa (n := 3) i = 1) := by
        rw [QuaternionGroup.one_def]; exact fun h => by cases h
      change 1 * q (1 ^ 2) i + -1 * q ((-1) ^ 2) i + Complex.I * q (Complex.I ^ 2) i +
          -Complex.I * q ((-Complex.I) ^ 2) i +
        2 * ((!![0, z ^ 3 * q z (-i : ZMod 6); q z i, 0]).trace +
          (!![0, (z ^ 2) ^ 3 * q (z ^ 2) (-i : ZMod 6); q (z ^ 2) i, 0]).trace) =
        if QuaternionGroup.xa (n := 3) i = 1 then 12 else 0
      rw [if_neg h0, trace_fin_two_of, trace_fin_two_of, I2, nI2, s1, sn]
      ring
  · refine ⟨chiQ Complex.I Complex.I_pow_four, ?_⟩
    change Complex.I * q _ 0 = _
    rw [q_zero, mul_one]
  · intro n M g
    have h : (M g).trace.im = 0 := by
      refine real_trace M (fun g => ?_) g
      revert g; decide
    refine ⟨h, fun e => ?_⟩
    rw [e, Complex.I_im] at h
    exact one_ne_zero h
  · exact ⟨DihedralGroup 12, inferInstance, inferInstance, d12iso⟩
  · refine ⟨?_, d12iso⟩
    ext x
    rw [SetLike.mem_coe, mem_center_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  · rintro ⟨G, _, ⟨e⟩⟩
    let π : G →* QuaternionGroup 3 := e.toMonoidHom.comp (QuotientGroup.mk' (center G))
    have πs : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective _)
    have πk : ∀ g, π g = 1 ↔ g ∈ center G := by
      intro g
      change e (QuotientGroup.mk' _ g) = 1 ↔ _
      rw [MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    obtain ⟨U, hU⟩ := πs (.xa 0)
    obtain ⟨C, hC⟩ := πs (.a 1)
    have rel : π (U ^ 2) = π (C ^ 3) := by rw [map_pow, map_pow, hU, hC]; decide
    have zc : (C ^ 3)⁻¹ * U ^ 2 ∈ center G := by
      rw [← πk, map_mul, map_inv, rel, inv_mul_cancel]
    have comm : ∀ g : G, Commute g (U ^ 2) := by
      have gen : ∀ x : QuaternionGroup 3, x ∈ closure ({.xa 0, .a 1} : Set (QuaternionGroup 3)) := by
        have h1 : (QuaternionGroup.a 1 : QuaternionGroup 3) ∈
            closure ({.xa 0, .a 1} : Set (QuaternionGroup 3)) :=
          subset_closure (Set.mem_insert_of_mem _ rfl)
        have h2 : (QuaternionGroup.xa 0 : QuaternionGroup 3) ∈
            closure ({.xa 0, .a 1} : Set (QuaternionGroup 3)) :=
          subset_closure (Set.mem_insert _ _)
        have h3 : ∀ x : QuaternionGroup 3, ∃ k : Fin 6,
            x = (.a 1) ^ (k : ℕ) ∨ x = .xa 0 * (.a 1) ^ (k : ℕ) := by decide
        intro x
        obtain ⟨k, rfl | rfl⟩ := h3 x
        · exact pow_mem h1 _
        · exact mul_mem h2 (pow_mem h1 _)
      have hU2 : Commute U (U ^ 2) := Commute.self_pow U 2
      have hC2 : Commute C (U ^ 2) := by
        have : U ^ 2 = C ^ 3 * ((C ^ 3)⁻¹ * U ^ 2) := by group
        rw [this]
        exact (Commute.self_pow C 3).mul_right (mem_center_iff.mp zc C)
      have top : closure ({U, C} : Set G) ⊔ center G = ⊤ := by
        rw [eq_top_iff]
        intro g _
        have : π g ∈ (closure ({U, C} : Set G)).map π := by
          rw [MonoidHom.map_closure, Set.image_pair, hU, hC]; exact gen _
        obtain ⟨k, hk, hkg⟩ := this
        have : k⁻¹ * g ∈ center G := by rw [← πk, map_mul, map_inv, hkg, inv_mul_cancel]
        have h := mul_mem (mem_sup_left (T := center G) hk)
          (mem_sup_right (S := closure ({U, C} : Set G)) this)
        rwa [mul_inv_cancel_left] at h
      have le : closure ({U, C} : Set G) ⊔ center G ≤ centralizer {U ^ 2} := by
        refine sup_le ((closure_le _).mpr ?_) (center_le_centralizer _)
        rintro x (rfl | rfl)
        · exact mem_centralizer_singleton_iff.mpr hU2
        · exact mem_centralizer_singleton_iff.mpr hC2
      intro g
      exact mem_centralizer_singleton_iff.mp (le (top ▸ mem_top g))
    have : π (U ^ 2) = 1 := (πk _).mpr (mem_center_iff.mpr fun g => comm g)
    rw [map_pow, hU] at this
    revert this; decide

end Ex14

/-! ### Exercise 15 -/

lemma smallest_prime_central {G : Type u} [Group G] [Finite G]
    (hcube : ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ Nat.card G) (h12 : ¬ 12 ∣ Nat.card G)
    (p : ℕ) [hp : Fact p.Prime] (hmin : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    (P : Sylow p G) : normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hPG : Nat.card (P : Subgroup G) ∣ Nat.card G := card_subgroup_dvd_card _
  have hk2 : k ≤ 2 := by
    by_contra h
    exact hcube p hp.out ((pow_dvd_pow p (by omega : 3 ≤ k)).trans (hk ▸ hPG))
  have hab : ∀ a b : (P : Subgroup G), a * b = b * a := by
    intro a b
    interval_cases k
    · have := (card_eq_one.mp (by simpa using hk))
      have ha : (a : G) ∈ (⊥ : Subgroup G) := this ▸ a.2
      have hb : (b : G) ∈ (⊥ : Subgroup G) := this ▸ b.2
      rw [mem_bot] at ha hb
      exact Subtype.ext (by simp [ha, hb])
    · have : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card (p := p) (by simpa using hk)
      letI := IsCyclic.commGroup (α := (P : Subgroup G))
      exact mul_comm a b
    · exact (IsPGroup.commGroupOfCardEqPrimeSq (p := p) hk).mul_comm a b
  let φ := (P : Subgroup G).normalizerMonoidHom
  suffices h : φ.range = ⊥ by
    intro g hg
    have : φ ⟨g, hg⟩ = 1 := by
      have h1 : φ ⟨g, hg⟩ ∈ φ.range := ⟨_, rfl⟩
      rwa [h, mem_bot] at h1
    have h2 : (⟨g, hg⟩ : normalizer (P : Set G)) ∈ φ.ker := this
    rw [normalizerMonoidHom_ker] at h2
    exact h2
  by_contra hne
  have hI : Nat.card φ.range ≠ 1 := fun h => hne (card_eq_one.mp h)
  obtain ⟨q, hq, hqI⟩ := Nat.exists_prime_and_dvd hI
  have : Fact q.Prime := ⟨hq⟩
  have hIN : Nat.card φ.range ∣ Nat.card (normalizer (P : Set G)) := card_range_dvd φ
  have hqG : q ∣ Nat.card G := hqI.trans (hIN.trans (card_subgroup_dvd_card _))
  have hIP : Nat.card φ.range ∣ (P : Subgroup G).index := by
    rw [← index_ker φ]
    have hle : (P : Subgroup G).subgroupOf (normalizer (P : Set G)) ≤ φ.ker := by
      rw [normalizerMonoidHom_ker]
      intro x hx
      rw [mem_subgroupOf] at hx ⊢
      rw [mem_centralizer_iff]
      intro y hy
      exact congrArg Subtype.val (hab ⟨y, hy⟩ ⟨x, hx⟩)
    refine (index_dvd_of_le hle).trans ?_
    exact relIndex_dvd_index_of_le le_normalizer
  have hqp : q ≠ p := by
    intro h
    have h' : q ∣ (P : Subgroup G).index := hqI.trans hIP
    conv at h' => arg 1; rw [h]
    exact P.not_dvd_index h'
  have hpq : p < q := lt_of_le_of_ne (hmin q hq hqG) (Ne.symm hqp)
  obtain ⟨α, hα⟩ := exists_prime_orderOf_dvd_card' (G := φ.range) q hqI
  let β : MulAut (P : Subgroup G) := α.1
  have hβ : orderOf β = q := by rw [← hα]; exact Subgroup.orderOf_coe α
  have hz : IsPGroup q (zpowers β) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hβ, pow_one])
  have hmod := hz.card_modEq_card_fixedPoints (P : Subgroup G)
  let F := FixedPoints.subgroup (zpowers β) (P : Subgroup G)
  have hF : Nat.card (MulAction.fixedPoints (zpowers β) (P : Subgroup G)) = Nat.card F := rfl
  rw [hF] at hmod
  have hFP : Nat.card F ∣ p ^ k := hk ▸ card_subgroup_dvd_card F
  obtain ⟨j, hjk, hj⟩ := (Nat.dvd_prime_pow hp.out).mp hFP
  have hne' : j ≠ k := by
    intro h
    have htop : F = ⊤ := eq_top_of_card_eq F (by rw [hj, h, hk])
    have : β = 1 := by
      apply MulEquiv.ext
      intro x
      have hx : x ∈ F := htop ▸ mem_top x
      exact hx ⟨β, mem_zpowers β⟩
    rw [this, orderOf_one] at hβ
    exact hq.ne_one hβ.symm
  have hjlt : j < k := lt_of_le_of_ne hjk hne'
  rw [hk, hj] at hmod
  have hdvd : q ∣ p ^ j * (p ^ (k - j) - 1) := by
    have := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right hp.out.pos hjk)).mp hmod.symm
    rwa [Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hjk, mul_one]
  have hqpj : ¬ q ∣ p ^ j := fun h =>
    hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp (hq.dvd_of_dvd_pow h))
  have h1 : q ∣ p ^ (k - j) - 1 := (hq.dvd_mul.mp hdvd).resolve_left hqpj
  have hp2 := hp.out.two_le
  have hd : k - j = 1 ∨ k - j = 2 := by omega
  rcases hd with hd | hd
  · rw [hd, pow_one] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  · rw [hd, show p ^ 2 - 1 = (p + 1) * (p - 1) by simpa using Nat.sq_sub_sq p 1] at h1
    rcases hq.dvd_mul.mp h1 with h2 | h2
    · have h3 := Nat.le_of_dvd (by omega) h2
      have hq3 : q = p + 1 := by omega
      have hp_eq : p = 2 := by
        rcases hp.out.eq_two_or_odd with h | h
        · exact h
        · have : q = 2 := (hq.eq_two_or_odd).resolve_right (by omega)
          omega
      have h4 : 4 ∣ Nat.card G := by
        have hk' : k = 2 := by omega
        have := hk ▸ hPG
        rwa [hk', hp_eq] at this
      have h3' : 3 ∣ Nat.card G := by
        have : q = 3 := by omega
        exact this ▸ hqG
      exact h12 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 3) h4 h3')
    · have := Nat.le_of_dvd (by omega) h2
      omega

lemma solvable_of_cubefree (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n →
    (∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ Nat.card G) → ¬ 12 ∣ Nat.card G → Group.IsSolvable G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn hcube h12
    by_cases h1 : Nat.card G = 1
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
      infer_instance
    set p := (Nat.card G).minFac with hpdef
    have hp : Fact p.Prime := ⟨Nat.minFac_prime h1⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have hP := smallest_prime_central hcube h12 p
      (fun q hq hqG => Nat.minFac_le_of_dvd hq.two_le hqG) P
    set K := (MonoidHom.transferSylow P hP).ker with hKdef
    have hc : IsComplement' K (P : Subgroup G) := MonoidHom.ker_transferSylow_isComplement' P hP
    have hKG : Nat.card K ∣ Nat.card G := card_subgroup_dvd_card K
    have hPne : Nat.card (P : Subgroup G) ≠ 1 := fun h =>
      P.ne_bot_of_dvd_card (Nat.minFac_dvd _) (card_eq_one.mp h)
    have hlt : Nat.card K < n := by
      have hmul := hc.card_mul_card
      have hPpos : 1 < Nat.card (P : Subgroup G) :=
        lt_of_le_of_ne Nat.card_pos (Ne.symm hPne)
      rw [← hn, ← hmul]
      exact lt_mul_of_one_lt_right Nat.card_pos hPpos
    have hK : Group.IsSolvable K := ih _ hlt K rfl
      (fun q hq h => hcube q hq (h.trans hKG)) (fun h => h12 (h.trans hKG))
    have hQ : Group.IsSolvable (G ⧸ K) := by
      have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup'.isNilpotent
      exact solvable_of_surjective (f := (hc.symm.QuotientMulEquiv).symm.toMonoidHom)
        (hc.symm.QuotientMulEquiv).symm.surjective
    exact solvable_of_ker_le_range K.subtype (QuotientGroup.mk' K)
      (by rw [QuotientGroup.ker_mk', range_subtype])

/-- x.grp.extensions.mixed-sheet.15.solution -/
theorem ms15 :
    (∀ (G : Type u) [Group G] [Finite G], (∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ Nat.card G) →
      ¬ 12 ∣ Nat.card G → Group.IsSolvable G) ∧
    (Nat.card (alternatingGroup (Fin 5)) = 60 ∧ (∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ 60) ∧ 12 ∣ 60 ∧
      ¬ Group.IsSolvable (alternatingGroup (Fin 5))) := by
  refine ⟨fun G _ _ hcube h12 => solvable_of_cubefree _ G rfl hcube h12, ?_, ?_, by norm_num, ?_⟩
  · rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  · intro p hp h
    have h1 : p ^ 3 ≤ 60 := Nat.le_of_dvd (by norm_num) h
    have h2 : p ≤ 3 := by
      by_contra hc
      have : 4 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have := hp.two_le
    interval_cases p <;> omega
  · intro h
    apply Equiv.Perm.not_isSolvable_fin_5
    refine solvable_of_ker_le_range (alternatingGroup (Fin 5)).subtype
      (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ) ?_
    rw [range_subtype]
    exact le_of_eq alternatingGroup_eq_sign_ker.symm

/-! ### Exercise 16 -/

lemma pow_mul_of_central_commutator {G : Type u} [Group G] (g h c : G)
    (hc : ∀ x, x * c = c * x) (hhg : h * g = c * (g * h)) (n : ℕ) :
    (g * h) ^ n = g ^ n * h ^ n * c ^ (∑ i ∈ Finset.range n, i) ∧
      h ^ n * g = g * h ^ n * c ^ n := by
  have C : ∀ (k : ℕ) (x : G), Commute (c ^ k) x := fun k x => (Commute.pow_left (hc x).symm k)
  have swap : ∀ n : ℕ, h ^ n * g = g * h ^ n * c ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hh : h * g = g * h * c := by rw [hhg]; exact (hc _).symm
      calc h ^ (n + 1) * g = h ^ n * (h * g) := by rw [pow_succ, mul_assoc]
        _ = (h ^ n * g) * h * c := by rw [hh]; simp only [mul_assoc]
        _ = g * h ^ n * (c ^ n * h) * c := by rw [ih]; simp only [mul_assoc]
        _ = g * h ^ (n + 1) * c ^ (n + 1) := by
          rw [(C n h).eq, pow_succ h, pow_succ c]; simp only [mul_assoc]
  refine ⟨?_, swap n⟩
  induction n with
  | zero => simp
  | succ n ih =>
    set T := ∑ i ∈ Finset.range n, i with hT
    have hT' : ∑ i ∈ Finset.range (n + 1), i = n + T := by
      rw [Finset.sum_range_succ, add_comm]
    calc (g * h) ^ (n + 1) = g ^ n * h ^ n * (c ^ T * (g * h)) := by
          rw [pow_succ, ih, mul_assoc]
      _ = g ^ n * (h ^ n * g) * h * c ^ T := by rw [(C T (g * h)).eq]; simp only [mul_assoc]
      _ = g ^ n * g * h ^ n * (c ^ n * h) * c ^ T := by rw [swap]; simp only [mul_assoc]
      _ = g ^ (n + 1) * h ^ (n + 1) * c ^ (n + T) := by
        rw [(C n h).eq, pow_succ g, pow_succ h, pow_add c]; simp only [mul_assoc]
      _ = _ := by rw [hT']

/-- x.grp.extensions.mixed-sheet.16.solution -/
theorem ms16 :
    (∀ (G : Type u) [Group G] [FiniteIndex (center G)],
      ∃ f : G →* G, (∀ g, f g = g ^ (center G).index) ∧ (∀ g, f g ∈ center G) ∧
        commutator G ≤ f.ker) ∧
    ((center (QuaternionGroup 2)).index = 4 ∧
      (∀ g : QuaternionGroup 2, g ^ 4 = 1) ∧ center (QuaternionGroup 2) ≠ ⊥ ∧
      Set.range (fun g : QuaternionGroup 2 => g ^ (center (QuaternionGroup 2)).index) ≠
        (center (QuaternionGroup 2) : Set (QuaternionGroup 2))) ∧
    (∀ (G : Type u) [Group G] (p : ℕ), p.Prime → Odd p →
      Nonempty (G ⧸ center G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) →
      ∀ g h : G, (g * h) ^ p = g ^ p * h ^ p) ∧
    (Nonempty (DihedralGroup 4 ⧸ center (DihedralGroup 4) ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      ∃ g h : DihedralGroup 4, (g * h) ^ 2 ≠ g ^ 2 * h ^ 2) ∧
    (∀ (G : Type u) [Group G] (p : ℕ) (g : G), g ^ (p ^ 2) = (g ^ p) ^ p) := by
  refine ⟨?_, ?_, ?_, ?_, fun G _ p g => by rw [sq, pow_mul]⟩
  · intro G _ _
    refine ⟨(center G).subtype.comp (MonoidHom.transferCenterPow G), fun g => ?_, fun g => ?_, ?_⟩
    · exact MonoidHom.transferCenterPow_apply g
    · exact (MonoidHom.transferCenterPow G g).2
    · have : commutator G ≤ (MonoidHom.transferCenterPow G).ker :=
        Group.Abelianization.commutator_le_ker _
      intro x hx
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp (this hx), map_one]
  · have hz : ∀ z : QuaternionGroup 2, z ∈ center (QuaternionGroup 2) ↔ z = 1 ∨ z = .a 2 := by
      intro z
      rw [mem_center_iff]
      revert z; decide
    have hcard : Nat.card (center (QuaternionGroup 2)) = 2 := by
      have e : (center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {1, .a 2} := by
        ext z; simpa using hz z
      change Nat.card (center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = 2
      rw [e, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
    have hidx : (center (QuaternionGroup 2)).index = 4 := by
      have h := (center (QuaternionGroup 2)).card_mul_index
      rw [hcard, Nat.card_eq_fintype_card, QuaternionGroup.card] at h
      omega
    have h4 : ∀ g : QuaternionGroup 2, g ^ 4 = 1 := by decide
    have hne : (QuaternionGroup.a 2 : QuaternionGroup 2) ∈ center (QuaternionGroup 2) :=
      (hz _).mpr (Or.inr rfl)
    refine ⟨hidx, h4, fun h => ?_, fun h => ?_⟩
    · rw [h, mem_bot] at hne
      revert hne; decide
    · rw [Set.ext_iff] at h
      obtain ⟨g, hg⟩ := (h _).mpr hne
      simp only [hidx, h4] at hg
      revert hg; decide
  · intro G _ p hp hodd ⟨e⟩ g h
    set c := h * g * h⁻¹ * g⁻¹ with hcdef
    have hcz : c ∈ center G := by
      rw [← QuotientGroup.eq_one_iff]
      apply e.injective
      rw [map_one, hcdef]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv]
      rw [mul_comm (e h), mul_inv_cancel_right, mul_inv_cancel]
    have hc : ∀ x, x * c = c * x := mem_center_iff.mp hcz
    have hhg : h * g = c * (g * h) := by rw [hcdef]; group
    have hpz : h ^ p ∈ center G := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      apply e.injective
      rw [map_pow, map_one]
      have : ∀ x : Multiplicative (ZMod p), x ^ p = 1 := by
        intro x
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      exact Prod.ext (this _) (this _)
    have hcp : c ^ p = 1 := by
      have h1 := (pow_mul_of_central_commutator g h c hc hhg p).2
      rw [← mem_center_iff.mp hpz g] at h1
      exact left_eq_mul.mp h1
    have hT : p ∣ ∑ i ∈ Finset.range p, i := by
      have h1 := Finset.sum_range_id_mul_two p
      have h2 : p ∣ (∑ i ∈ Finset.range p, i) * 2 := h1 ▸ dvd_mul_right p (p - 1)
      exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_two_right.mpr hodd) h2)
    rw [(pow_mul_of_central_commutator g h c hc hhg p).1]
    obtain ⟨m, hm⟩ := hT
    rw [hm, pow_mul, hcp, one_pow, mul_one]
  · refine ⟨?_, .r 1, .sr 1, by decide⟩
    let f : DihedralGroup 4 →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
      { toFun := fun x => match x with
          | .r i => (Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i), 1)
          | .sr i => (Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i),
              Multiplicative.ofAdd 1)
        map_one' := by decide
        map_mul' := by decide }
    have hk : f.ker = center (DihedralGroup 4) := by
      ext x
      rw [MonoidHom.mem_ker, mem_center_iff]
      revert x
      simp only [f]
      decide
    have hs : Function.Surjective f := by
      simp only [f]; unfold Function.Surjective; decide
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ hs)⟩

/-! ### Exercise 17 -/

abbrev C (n : ℕ) := Multiplicative (ZMod n)

abbrev t : C 4 := Multiplicative.ofAdd 1

/-- An extension of `C 4` by `C 4` in which lifts of the generator act by the `e`-th power. -/
structure Ext (e : ℕ) (G : Type u) [Group G] where
  ι : C 4 →* G
  π : G →* C 4
  inj : Function.Injective ι
  surj : Function.Surjective π
  exact : ι.range = π.ker
  act : ∀ g : G, π g = t → ∀ a : C 4, g * ι a * g⁻¹ = ι (a ^ e)

def Has {e : ℕ} {G : Type u} [Group G] (E : Ext e G) (c : C 4) : Prop :=
  ∀ u : G, E.π u = t → u ^ 4 = E.ι c

def Equivalent {e : ℕ} {G : Type u} {G' : Type v} [Group G] [Group G'] (E : Ext e G)
    (E' : Ext e G') : Prop :=
  ∃ f : G ≃* G', (∀ a, f (E.ι a) = E'.ι a) ∧ ∀ g, E'.π (f g) = E.π g

section Ext

variable {e : ℕ} {G : Type u} [Group G] (E : Ext e G)

lemma pi_iota (a : C 4) : E.π (E.ι a) = 1 := by
  have : E.ι a ∈ E.π.ker := E.exact ▸ ⟨a, rfl⟩
  exact this

lemma exists_iota {g : G} (h : E.π g = 1) : ∃ a, E.ι a = g := by
  have : g ∈ E.ι.range := E.exact ▸ h
  exact this

lemma pow_comm_iota {u : G} (hu : E.π u = t) (i : ℕ) (a : C 4) :
    u ^ i * E.ι a = E.ι (a ^ e ^ i) * u ^ i := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    have h1 : u * E.ι a = E.ι (a ^ e) * u := by
      rw [← E.act u hu a]; group
    rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, mul_assoc, ← pow_mul, ← pow_succ']

lemma iota_mul_pow {u : G} (hu : E.π u = t) (b : C 4) (n : ℕ) :
    (E.ι b * u) ^ n = E.ι (b ^ ∑ k ∈ Finset.range n, e ^ k) * u ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (E.ι b * u) ^ (n + 1) = E.ι (b ^ ∑ k ∈ Finset.range n, e ^ k) * (u ^ n * E.ι b) * u := by
          rw [pow_succ, ih]; simp only [mul_assoc]
      _ = _ := by
        rw [pow_comm_iota E hu, Finset.sum_range_succ, pow_add b, map_mul E.ι, pow_succ u]
        simp only [mul_assoc]

lemma has_exists (he : e = 1 ∨ e = 3) : ∃ c, Has E c ∧ c ^ e = c := by
  obtain ⟨u, hu⟩ := E.surj t
  have h4 : E.π (u ^ 4) = 1 := by rw [map_pow, hu]; decide
  obtain ⟨c, hc⟩ := exists_iota E h4
  refine ⟨c, fun v hv => ?_, ?_⟩
  · have : E.π (v * u⁻¹) = 1 := by rw [map_mul, map_inv, hu, hv, mul_inv_cancel]
    obtain ⟨b, hb⟩ := exists_iota E this
    have hvb : v = E.ι b * u := by rw [hb, inv_mul_cancel_right]
    have hb1 : b ^ (∑ k ∈ Finset.range 4, e ^ k) = 1 := by
      have h : ∀ b : C 4, b ^ 4 = 1 ∧ b ^ 40 = 1 := by decide
      rcases he with rfl | rfl
      · simpa [Finset.sum_range_succ] using (h b).1
      · simpa [Finset.sum_range_succ] using (h b).2
    rw [hvb, iota_mul_pow E hu, hb1, map_one, one_mul, hc]
  · apply E.inj
    rw [← E.act u hu c, hc, ← pow_succ', pow_succ, mul_inv_cancel_right]

lemma has_unique {c c' : C 4} (h : Has E c) (h' : Has E c') : c = c' := by
  obtain ⟨u, hu⟩ := E.surj t
  exact E.inj ((h u hu).symm.trans (h' u hu))

lemma normal_mul {u : G} (hu : E.π u = t) {c : C 4} (hc : u ^ 4 = E.ι c) (x y : C 4) (i j : ℕ) :
    (E.ι x * u ^ i) * (E.ι y * u ^ j) =
      E.ι (x * y ^ e ^ i * c ^ ((i + j) / 4)) * u ^ ((i + j) % 4) := by
  have h : u ^ (i + j) = E.ι (c ^ ((i + j) / 4)) * u ^ ((i + j) % 4) := by
    conv_lhs => rw [← Nat.div_add_mod (i + j) 4]
    rw [pow_add, pow_mul, hc, map_pow]
  calc (E.ι x * u ^ i) * (E.ι y * u ^ j) = E.ι x * (u ^ i * E.ι y) * u ^ j := by
        simp only [mul_assoc]
    _ = E.ι x * E.ι (y ^ e ^ i) * u ^ (i + j) := by
        rw [pow_comm_iota E hu, pow_add]; simp only [mul_assoc]
    _ = _ := by rw [h]; simp only [map_mul, mul_assoc]

lemma pi_normal {u : G} (hu : E.π u = t) (x : C 4) (i : ℕ) : E.π (E.ι x * u ^ i) = t ^ i := by
  rw [map_mul, pi_iota, one_mul, map_pow, hu]

lemma t_val (z : C 4) : t ^ (Multiplicative.toAdd z).val = z := by
  revert z; decide

lemma val_t_pow (i : ℕ) (hi : i < 4) : (Multiplicative.toAdd (t ^ i)).val = i := by
  interval_cases i <;> decide

lemma exists_normal {u : G} (hu : E.π u = t) (g : G) :
    ∃ x, g = E.ι x * u ^ (Multiplicative.toAdd (E.π g)).val := by
  have : E.π (g * (u ^ (Multiplicative.toAdd (E.π g)).val)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_pow, hu, t_val, mul_inv_cancel]
  obtain ⟨x, hx⟩ := exists_iota E this
  exact ⟨x, by rw [hx, inv_mul_cancel_right]⟩

lemma equivalent_of_has {G' : Type v} [Group G'] (E' : Ext e G') {c : C 4} (h : Has E c)
    (h' : Has E' c) : Equivalent E E' := by
  obtain ⟨u, hu⟩ := E.surj t
  obtain ⟨u', hu'⟩ := E'.surj t
  choose X hX using exists_normal E hu
  let I : G → ℕ := fun g => (Multiplicative.toAdd (E.π g)).val
  let f : G → G' := fun g => E'.ι (X g) * u' ^ I g
  have f_normal : ∀ (x : C 4) (i : ℕ), i < 4 → f (E.ι x * u ^ i) = E'.ι x * u' ^ i := by
    intro x i hi
    have hI : I (E.ι x * u ^ i) = i := by
      simp only [I]; rw [pi_normal E hu, val_t_pow i hi]
    have hx : X (E.ι x * u ^ i) = x := by
      have h1 : E.ι x * u ^ i = E.ι (X (E.ι x * u ^ i)) * u ^ I (E.ι x * u ^ i) := hX _
      rw [hI] at h1
      exact (E.inj (mul_right_cancel h1)).symm
    simp only [f, hx, hI]
  have I_lt : ∀ g, I g < 4 := fun g => ZMod.val_lt _
  have fmul : ∀ a b, f (a * b) = f a * f b := by
    intro a b
    have h1 : a * b = E.ι (X a * X b ^ e ^ I a * c ^ ((I a + I b) / 4)) *
        u ^ ((I a + I b) % 4) := by
      conv_lhs => rw [hX a, hX b]
      exact normal_mul E hu (h u hu) _ _ _ _
    rw [h1, f_normal _ _ (Nat.mod_lt _ (by norm_num))]
    exact (normal_mul E' hu' (h' u' hu') _ _ _ _).symm
  have fpi : ∀ g, E'.π (f g) = E.π g := by
    intro g
    change E'.π (E'.ι (X g) * u' ^ I g) = _
    rw [pi_normal E' hu']
    exact t_val _
  have fi : ∀ a, f (E.ι a) = E'.ι a := by
    intro a
    simpa using f_normal a 0 (by norm_num)
  let F : G →* G' := MonoidHom.mk' f fmul
  have Finj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    intro g hg
    change f g = 1 at hg
    have : E.π g = 1 := by rw [← fpi, hg, map_one]
    obtain ⟨a, rfl⟩ := exists_iota E this
    rw [fi] at hg
    rw [E'.inj (hg.trans (map_one E'.ι).symm), map_one]
  have Fsurj : Function.Surjective F := by
    intro g'
    obtain ⟨x, hx⟩ := exists_normal E' hu' g'
    refine ⟨E.ι x * u ^ (Multiplicative.toAdd (E'.π g')).val, ?_⟩
    change f _ = _
    rw [f_normal _ _ (ZMod.val_lt _), ← hx]
  exact ⟨MulEquiv.ofBijective F ⟨Finj, Fsurj⟩, fi, fpi⟩

lemma has_of_equivalent {G' : Type v} [Group G'] (E' : Ext e G') {c c' : C 4} (h : Has E c)
    (h' : Has E' c') (q : Equivalent E E') : c = c' := by
  obtain ⟨f, fi, fpi⟩ := q
  obtain ⟨u, hu⟩ := E.surj t
  apply E'.inj
  rw [← fi, ← h u hu, map_pow]
  exact h' _ (by rw [fpi, hu])

lemma split_iff {c : C 4} (h : Has E c) :
    (∃ s : C 4 →* G, ∀ z, E.π (s z) = z) ↔ c = 1 := by
  constructor
  · rintro ⟨s, hs⟩
    apply E.inj
    rw [map_one, ← h (s t) (hs t), ← map_pow, show t ^ 4 = 1 by decide, map_one]
  · intro hc
    obtain ⟨u, hu⟩ := E.surj t
    have h4 : u ^ 4 = 1 := by rw [h u hu, hc, map_one]
    refine ⟨{ toFun := fun z => u ^ (Multiplicative.toAdd z).val
              map_one' := by simp
              map_mul' := fun a b => by
                rw [toAdd_mul, ZMod.val_add, ← pow_add]
                exact (pow_eq_pow_mod _ h4).symm }, fun z => ?_⟩
    change E.π (u ^ (Multiplicative.toAdd z).val) = z
    rw [map_pow, hu, t_val]

end Ext

/-- The homomorphism from a cyclic group sending the generator to `g`. -/
def cyc {H : Type u} [Monoid H] (n : ℕ) [NeZero n] (g : H) (hg : g ^ n = 1) : C n →* H where
  toFun z := g ^ (Multiplicative.toAdd z).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ hg).symm

def invAct : C 4 →* MulAut (C 4) := cyc 4 (MulEquiv.inv (C 4)) (by
  apply MulEquiv.ext; decide)

def fiveAct : C 2 →* MulAut (C 8) := cyc 2
  ({ toFun := fun x => x ^ 5
     invFun := fun x => x ^ 5
     left_inv := by unfold Function.LeftInverse; decide
     right_inv := by unfold Function.RightInverse Function.LeftInverse; decide
     map_mul' := fun a b => mul_pow a b 5 } : MulAut (C 8)) (by
  apply MulEquiv.ext; decide)

abbrev G443 := SemidirectProduct (C 4) (C 4) invAct
abbrev G825 := SemidirectProduct (C 8) (C 2) fiveAct

instance : DecidableEq G443 := fun a b => decidable_of_iff _ SemidirectProduct.ext_iff.symm
instance : DecidableEq G825 := fun a b => decidable_of_iff _ SemidirectProduct.ext_iff.symm
instance : Fintype G443 := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
instance : Fintype G825 := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- Build an extension from the image `g` of the generator of the kernel. -/
def mkExt (e : ℕ) {G : Type u} [Group G] (g : G) (hg : g ^ 4 = 1) (π : G →* C 4)
    (h1 : Function.Injective (cyc 4 g hg)) (h2 : Function.Surjective π)
    (h3 : ∀ x, π x = 1 ↔ ∃ a, cyc 4 g hg a = x)
    (h4 : ∀ x, π x = t → ∀ a, x * cyc 4 g hg a * x⁻¹ = cyc 4 g hg (a ^ e)) : Ext e G where
  ι := cyc 4 g hg
  π := π
  inj := h1
  surj := h2
  exact := by ext x; exact (h3 x).symm
  act := h4

def red (n : ℕ) (h : 4 ∣ n) : C n →* C 4 :=
  AddMonoidHom.toMultiplicative (ZMod.castHom h (ZMod 4)).toAddMonoidHom

def pi44 : C 4 × C 4 →* C 4 := MonoidHom.snd _ _
def pi82 : C 8 × C 2 →* C 4 :=
  (red 8 (by norm_num)).coprod (cyc 2 (Multiplicative.ofAdd (2 : ZMod 4)) (by decide))
def pi443 : G443 →* C 4 := SemidirectProduct.rightHom
def pi825 : G825 →* C 4 where
  toFun x := red 8 (by norm_num) x.left * cyc 2 (Multiplicative.ofAdd (2 : ZMod 4)) (by decide) x.right
  map_one' := by decide
  map_mul' := by decide

lemma exists_model (e : ℕ) {G : Type} [Group G] [Fintype G] [DecidableEq G] (g u : G)
    (c : C 4) (hg : g ^ 4 = 1) (π : G →* C 4)
    (h1 : Function.Injective (cyc 4 g hg)) (h2 : Function.Surjective π)
    (h3 : ∀ x, π x = 1 ↔ ∃ a, cyc 4 g hg a = x)
    (h4 : ∀ x, π x = t → ∀ a, x * cyc 4 g hg a * x⁻¹ = cyc 4 g hg (a ^ e))
    (he : e = 1 ∨ e = 3) (hu : π u = t) (hc : u ^ 4 = cyc 4 g hg c) :
    ∃ E : Ext e G, Has E c := by
  refine ⟨mkExt e g hg π h1 h2 h3 h4, ?_⟩
  obtain ⟨c', hc', _⟩ := has_exists (mkExt e g hg π h1 h2 h3 h4) he
  have : c = c' := h1 (hc.symm.trans (hc' u hu))
  rw [this]; exact hc'

lemma model1 : ∃ E : Ext 1 (C 4 × C 4), Has E 1 := by
  refine exists_model 1 (Multiplicative.ofAdd 1, 1) (1, t) 1 (by decide) pi44
    ?_ ?_ ?_ ?_ (Or.inl rfl) (by decide) (by decide)
  · unfold Function.Injective; decide
  · unfold Function.Surjective; decide
  · decide
  · decide

lemma model2 : ∃ E : Ext 1 (C 16), Has E (Multiplicative.ofAdd 1) := by
  refine exists_model 1 (Multiplicative.ofAdd 4) (Multiplicative.ofAdd 1) _ (by decide)
    (red 16 (by norm_num)) ?_ ?_ ?_ ?_ (Or.inl rfl) (by decide) (by decide)
  · unfold Function.Injective; decide
  · unfold Function.Surjective; decide
  · decide
  · decide

lemma model3 : ∃ E : Ext 1 (C 16), Has E (Multiplicative.ofAdd 3) := by
  refine exists_model 1 (Multiplicative.ofAdd 12) (Multiplicative.ofAdd 1) _ (by decide)
    (red 16 (by norm_num)) ?_ ?_ ?_ ?_ (Or.inl rfl) (by decide) (by decide)
  · unfold Function.Injective; decide
  · unfold Function.Surjective; decide
  · decide
  · decide

lemma model4 : ∃ E : Ext 1 (C 8 × C 2), Has E (Multiplicative.ofAdd 2) := by
  refine exists_model 1 (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1, 1)
    _ (by decide) pi82 ?_ ?_ ?_ ?_ (Or.inl rfl) (by decide) (by decide)
  · unfold Function.Injective; decide
  · unfold Function.Surjective; decide
  · decide
  · decide

lemma model5 : ∃ E : Ext 3 G443, Has E 1 := by
  refine exists_model 3 (SemidirectProduct.inl (Multiplicative.ofAdd 1)) (SemidirectProduct.inr t) 1
    (by decide) pi443 ?_ ?_ ?_ ?_ (Or.inr rfl) (by decide) (by decide)
  · unfold Function.Injective; decide
  · unfold Function.Surjective; decide
  · decide
  · decide

lemma model6 : ∃ E : Ext 3 G825, Has E (Multiplicative.ofAdd 2) := by
  refine exists_model 3
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) * SemidirectProduct.inl (Multiplicative.ofAdd 6))
    (SemidirectProduct.inl (Multiplicative.ofAdd 1)) _
    (by decide) pi825 ?_ ?_ ?_ ?_ (Or.inr rfl) (by decide) (by decide)
  · unfold Function.Injective; decide
  · unfold Function.Surjective; decide
  · decide
  · decide

lemma exp_inv (n : ℕ) (A B : Type) [Group A] [Group B] (f : A ≃* B)
    (h : ∀ x : A, x ^ n = 1) : ∀ y : B, y ^ n = 1 := by
  intro y
  rw [← f.apply_symm_apply y, ← map_pow, h, map_one]

lemma comm_inv (A B : Type) [Group A] [Group B] (f : A ≃* B)
    (h : ∀ x y : A, x * y = y * x) : ∀ x y : B, x * y = y * x := by
  intro x y
  apply f.symm.injective
  rw [map_mul, map_mul, h]

/-- x.grp.extensions.mixed-sheet.17.solution -/
theorem ms17 :
    -- the two actions
    (∀ φ : C 4 →* MulAut (C 4), (∀ a, φ t a = a ^ 1) ∨ (∀ a, φ t a = a ^ 3)) ∧
    (∃ φ : C 4 →* MulAut (C 4), ∀ a, φ t a = a ^ 1) ∧
    (∃ φ : C 4 →* MulAut (C 4), ∀ a, φ t a = a ^ 3) ∧
    -- the classes with a given action are told apart by the fourth power of a lift
    (∀ e : ℕ, e = 1 ∨ e = 3 → ∀ (G : Type u) [Group G] (E : Ext e G),
      ∃ c, Has E c ∧ c ^ e = c) ∧
    (∀ (e : ℕ) (G : Type u) (G' : Type v) [Group G] [Group G'] (E : Ext e G) (E' : Ext e G')
      (c c' : C 4), Has E c → Has E' c' → (Equivalent E E' ↔ c = c')) ∧
    -- four classes and two classes
    (Nat.card {c : C 4 // c ^ 1 = c} = 4 ∧ Nat.card {c : C 4 // c ^ 3 = c} = 2 ∧
      (∀ c : C 4, c ^ 3 = c ↔ c = 1 ∨ c = Multiplicative.ofAdd 2)) ∧
    -- each class occurs, with the stated middle group
    ((∃ E : Ext 1 (C 4 × C 4), Has E 1) ∧
      (∃ E : Ext 1 (C 16), Has E (Multiplicative.ofAdd 1)) ∧
      (∃ E : Ext 1 (C 8 × C 2), Has E (Multiplicative.ofAdd 2)) ∧
      (∃ E : Ext 1 (C 16), Has E (Multiplicative.ofAdd 3)) ∧
      (∃ E : Ext 3 G443, Has E 1) ∧
      (∃ E : Ext 3 G825, Has E (Multiplicative.ofAdd 2))) ∧
    -- splitting
    (∀ (e : ℕ) (G : Type u) [Group G] (E : Ext e G) (c : C 4), Has E c →
      ((∃ s : C 4 →* G, ∀ z, E.π (s z) = z) ↔ c = 1)) ∧
    -- five groups
    (IsEmpty (C 4 × C 4 ≃* C 16) ∧ IsEmpty (C 4 × C 4 ≃* C 8 × C 2) ∧
      IsEmpty (C 4 × C 4 ≃* G443) ∧ IsEmpty (C 4 × C 4 ≃* G825) ∧
      IsEmpty (C 16 ≃* C 8 × C 2) ∧ IsEmpty (C 16 ≃* G443) ∧ IsEmpty (C 16 ≃* G825) ∧
      IsEmpty (C 8 × C 2 ≃* G443) ∧ IsEmpty (C 8 × C 2 ≃* G825) ∧ IsEmpty (G443 ≃* G825)) := by
  have gen : ∀ a : C 4, a = (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd a).val := by decide
  refine ⟨?_, ⟨1, fun a => by simp⟩, ⟨invAct, by decide⟩, ?_, ?_, ?_,
    ⟨model1, model2, model4, model3, model5, model6⟩, ?_, ?_⟩
  · intro φ
    set α := φ t with hα
    set y := α (Multiplicative.ofAdd 1) with hy
    have hy2 : y ^ 2 ≠ 1 := by
      intro h
      rw [hy, ← map_pow] at h
      have h2 := α.injective (h.trans (map_one α).symm)
      revert h2; decide
    have h13 : ∀ y : C 4, y ^ 2 ≠ 1 → y = Multiplicative.ofAdd 1 ∨ y = Multiplicative.ofAdd 3 := by
      decide
    have hform : ∀ a : C 4, α a = y ^ (Multiplicative.toAdd a).val := by
      intro a
      conv_lhs => rw [gen a]
      rw [map_pow]
    rcases h13 y hy2 with h | h
    · left; intro a; rw [hform, h, pow_one]; exact (gen a).symm
    · right; intro a; rw [hform, h]; revert a; decide
  · intro e he G _ E
    exact has_exists E he
  · intro e G G' _ _ E E' c c' h h'
    exact ⟨has_of_equivalent E E' h h', fun hc => equivalent_of_has E E' h (hc ▸ h')⟩
  · have h3 : ∀ c : C 4, c ^ 3 = c ↔ c = 1 ∨ c = Multiplicative.ofAdd 2 := by decide
    refine ⟨?_, ?_, h3⟩
    · rw [Nat.card_eq_fintype_card]; decide
    · rw [Nat.card_eq_fintype_card]; decide
  · intro e G _ E c h
    exact split_iff E h
  · have X4 : ∀ x : C 4 × C 4, x ^ 4 = 1 := by decide
    have X8 : ∀ x : C 8 × C 2, x ^ 8 = 1 := by decide
    have Y4 : ∀ x : G443, x ^ 4 = 1 := by decide
    have N16 : ¬ ∀ x : C 16, x ^ 8 = 1 := by decide
    have N16' : ¬ ∀ x : C 16, x ^ 4 = 1 := by decide
    have N82 : ¬ ∀ x : C 8 × C 2, x ^ 4 = 1 := by decide
    have N825 : ¬ ∀ x : G825, x ^ 4 = 1 := by decide
    have A1 : ∀ x y : C 4 × C 4, x * y = y * x := fun x y => mul_comm x y
    have A2 : ∀ x y : C 16, x * y = y * x := fun x y => mul_comm x y
    have A3 : ∀ x y : C 8 × C 2, x * y = y * x := fun x y => mul_comm x y
    have B1 : ¬ ∀ x y : G443, x * y = y * x := by decide
    have B2 : ¬ ∀ x y : G825, x * y = y * x := by decide
    have X825 : ∀ x : G825, x ^ 8 = 1 := by decide
    refine ⟨⟨fun f => N16' (exp_inv 4 _ _ f X4)⟩, ⟨fun f => N82 (exp_inv 4 _ _ f X4)⟩,
      ⟨fun f => B1 (comm_inv _ _ f A1)⟩, ⟨fun f => B2 (comm_inv _ _ f A1)⟩,
      ⟨fun f => N16 (exp_inv 8 _ _ f.symm X8)⟩, ⟨fun f => B1 (comm_inv _ _ f A2)⟩,
      ⟨fun f => B2 (comm_inv _ _ f A2)⟩, ⟨fun f => B1 (comm_inv _ _ f A3)⟩,
      ⟨fun f => B2 (comm_inv _ _ f A3)⟩, ⟨fun f => N825 (exp_inv 4 _ _ f Y4)⟩⟩

end Arche.Lessons.Sol.L5.B15
