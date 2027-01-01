import Mathlib

/-!
Certificates for worked solutions of exercises on conjugation and cosets.
-/

namespace Arche.Lessons.Sol.L1.B36

open Equiv
open scoped Pointwise

universe u

/-! ### helpers -/

lemma coe_zpowers_invol {G : Type*} [Group G] [DecidableEq G] (s : G) (hs : s * s = 1) :
    (Subgroup.zpowers s : Set G) = (({1, s} : Finset G) : Set G) := by
  have hinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  let K : Subgroup G :=
    { carrier := {g | g = 1 ∨ g = s}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hs]
      inv_mem' := by
        rintro a (rfl | rfl) <;> simp [hinv] }
  have : Subgroup.zpowers s = K := by
    apply le_antisymm
    · rw [Subgroup.zpowers_le]; exact Or.inr rfl
    · rintro g (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  rw [this]; ext g; simp [K]

lemma coe_zpowers_three {G : Type*} [Group G] [DecidableEq G] (s : G) (hs : s * s * s = 1) :
    (Subgroup.zpowers s : Set G) = (({1, s, s * s} : Finset G) : Set G) := by
  have hinv : s⁻¹ = s * s := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, hs])
  have h4 : s * s * (s * s) = s := by
    rw [← mul_assoc, hs, one_mul]
  have h3 : s * (s * s) = 1 := by rw [← mul_assoc, hs]
  have hinv2 : (s * s)⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  let K : Subgroup G :=
    { carrier := {g | g = 1 ∨ g = s ∨ g = s * s}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp [hs, h3, h4]
      inv_mem' := by
        rintro a (rfl | rfl | rfl) <;> simp [hinv, hinv2] }
  have : Subgroup.zpowers s = K := by
    apply le_antisymm
    · rw [Subgroup.zpowers_le]; exact Or.inr (Or.inl rfl)
    · rintro g (rfl | rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
      · exact mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
  rw [this]; ext g; simp [K]

/-- Conjugation of a set. -/
lemma mem_conj {G : Type*} [Group G] (g : G) (X : Set G) (z : G) :
    z ∈ MulAut.conj g '' X ↔ g⁻¹ * z * g ∈ X := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩

/-! ### conjugation 11 -/

/-- x.grp.cosets.conjugation.11.solution -/
theorem conjugation11 :
    (∀ (G : Type u) [Group G] (H : Subgroup G) (g : G),
      let K : Subgroup G := H.map (MulAut.conj g).toMonoidHom;
      let Φ : Set G → Set G := fun X => MulAut.conj g '' X;
      (∀ a : G, Φ (a • (H : Set G)) = (g * a * g⁻¹) • (K : Set G)) ∧
      (∀ X Y : Set G, Φ X = Φ Y → X = Y) ∧
      (∀ b : G, Φ ((g⁻¹ * b * g) • (H : Set G)) = b • (K : Set G)) ∧
      Set.BijOn Φ (Set.range fun a : G => a • (H : Set G)) (Set.range fun b : G => b • (K : Set G)) ∧
      K.index = H.index ∧
      Cardinal.mk (G ⧸ K) = Cardinal.mk (G ⧸ H)) ∧
    MulAut.conj (swap (0 : Fin 3) 2) '' (Subgroup.zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3)))
      = (Subgroup.zpowers (swap (1 : Fin 3) 2) : Set (Perm (Fin 3))) ∧
    (Subgroup.zpowers (swap (1 : Fin 3) 2) : Set (Perm (Fin 3)))
      ≠ (Subgroup.zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H g K Φ
    have hK : (K : Set G) = MulAut.conj g '' (H : Set G) := rfl
    have h1 : ∀ a : G, Φ (a • (H : Set G)) = (g * a * g⁻¹) • (K : Set G) := by
      intro a
      ext z
      simp only [Φ, hK, Set.mem_smul_set_iff_inv_smul_mem, mem_conj, smul_eq_mul]
      have : a⁻¹ * (g⁻¹ * z * g) = g⁻¹ * ((g * a * g⁻¹)⁻¹ * z) * g := by group
      rw [this]
    have h2 : ∀ X Y : Set G, Φ X = Φ Y → X = Y := fun X Y h =>
      (Set.image_injective.mpr (MulAut.conj g).injective) h
    have h3 : ∀ b : G, Φ ((g⁻¹ * b * g) • (H : Set G)) = b • (K : Set G) := by
      intro b
      rw [h1]; congr 1; group
    have hidx : K.index = H.index :=
      Subgroup.index_map_equiv H (MulAut.conj g)
    refine ⟨h1, h2, h3, ⟨?_, fun X _ Y _ h => h2 X Y h, ?_⟩, hidx, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, (h1 a).symm⟩
    · rintro _ ⟨b, rfl⟩
      exact ⟨_, ⟨g⁻¹ * b * g, rfl⟩, h3 b⟩
    · refine Cardinal.mk_congr (Quotient.congr (MulAut.conj g).symm.toEquiv ?_)
      intro a b
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
      simp only [K, Subgroup.mem_map_equiv, map_mul, map_inv, MulEquiv.toEquiv_eq_coe,
        MulEquiv.coe_toEquiv]
  · rw [coe_zpowers_invol _ (swap_mul_self _ _), coe_zpowers_invol _ (swap_mul_self _ _),
      ← Finset.coe_image, Finset.coe_inj]
    decide
  · rw [coe_zpowers_invol _ (swap_mul_self _ _), coe_zpowers_invol _ (swap_mul_self _ _), Ne,
      Finset.coe_inj]
    decide

/-! ### conjugation 12 -/

lemma conj12_cyc (n : ℕ) (hn : 3 ≤ n) (y : DihedralGroup n) (hy : orderOf y = n) :
    Subgroup.zpowers y = Subgroup.zpowers (DihedralGroup.r (1 : ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  cases y with
  | sr i =>
    rw [DihedralGroup.orderOf_sr] at hy; omega
  | r k =>
    have hle : Subgroup.zpowers (DihedralGroup.r k) ≤ Subgroup.zpowers (DihedralGroup.r (1 : ZMod n)) := by
      rw [Subgroup.zpowers_le, Subgroup.mem_zpowers_iff]
      refine ⟨(k.val : ℤ), ?_⟩
      rw [zpow_natCast, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [Nat.card_zpowers, Nat.card_zpowers, hy, DihedralGroup.orderOf_r_one]

/-- x.grp.cosets.conjugation.12.solution -/
theorem conjugation12 :
    (∀ (G : Type u) [Group G] (H : Subgroup G),
      (∀ K : Subgroup G, Cardinal.mk K = Cardinal.mk H → K = H) →
      ∀ g : G, H.map (MulAut.conj g).toMonoidHom = H) ∧
    (∀ n : ℕ, 3 ≤ n →
      (∀ i : ZMod n, orderOf (DihedralGroup.sr i) = 2) ∧
      Nat.card (Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))) = n ∧
      (∀ C : Subgroup (DihedralGroup n), IsCyclic C → Nat.card C = n →
        C = Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))) ∧
      (∀ g : DihedralGroup n,
        (Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))).map (MulAut.conj g).toMonoidHom
          = Subgroup.zpowers (DihedralGroup.r (1 : ZMod n)))) ∧
    (∃ A B C : Subgroup (DihedralGroup 4),
      (A : Set (DihedralGroup 4)) = {.r 0, .r 1, .r 2, .r 3} ∧
      A = Subgroup.zpowers (DihedralGroup.r 1) ∧
      (B : Set (DihedralGroup 4)) = {.r 0, .r 2, .sr 0, .sr 2} ∧
      (C : Set (DihedralGroup 4)) = {.r 0, .r 2, .sr 1, .sr 3} ∧
      Nat.card A = 4 ∧ Nat.card B = 4 ∧ Nat.card C = 4 ∧
      ¬ IsCyclic B ∧ ¬ IsCyclic C ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      ∀ D : Subgroup (DihedralGroup 4), Nat.card D = 4 → D = A ∨ D = B ∨ D = C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H h g
    exact h _ (Cardinal.mk_congr (H.equivMapOfInjective (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective).toEquiv.symm)
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    have hcard : Nat.card (Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))) = n := by
      rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
    have huniq : ∀ C : Subgroup (DihedralGroup n), IsCyclic C → Nat.card C = n →
        C = Subgroup.zpowers (DihedralGroup.r (1 : ZMod n)) := by
      intro C hC hCn
      obtain ⟨y, hy⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq C).mp hC
      rw [← hy]
      apply conj12_cyc n hn
      rw [← Nat.card_zpowers, hy, hCn]
    refine ⟨fun i => DihedralGroup.orderOf_sr i, hcard, huniq, fun g => ?_⟩
    apply huniq
    · rw [MonoidHom.map_zpowers]; infer_instance
    · exact (Nat.card_congr ((Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))).equivMapOfInjective
        (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toEquiv).symm.trans hcard
  · have mk : ∀ S : Finset (DihedralGroup 4), 1 ∈ S → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
        (∀ a ∈ S, a⁻¹ ∈ S) → ∃ A : Subgroup (DihedralGroup 4), (A : Set (DihedralGroup 4)) = S ∧
          Nat.card A = S.card := by
      intro S h1 h2 h3
      refine ⟨{ carrier := S, one_mem' := h1, mul_mem' := fun ha hb => h2 _ ha _ hb,
                inv_mem' := fun ha => h3 _ ha }, rfl, ?_⟩
      exact Nat.card_eq_finsetCard S
    obtain ⟨A, hA, cA⟩ := mk {.r 0, .r 1, .r 2, .r 3} (by decide) (by decide) (by decide)
    obtain ⟨B, hB, cB⟩ := mk {.r 0, .r 2, .sr 0, .sr 2} (by decide) (by decide) (by decide)
    obtain ⟨C, hC, cC⟩ := mk {.r 0, .r 2, .sr 1, .sr 3} (by decide) (by decide) (by decide)
    have cA' : Nat.card A = 4 := cA.trans (by decide)
    have cB' : Nat.card B = 4 := cB.trans (by decide)
    have cC' : Nat.card C = 4 := cC.trans (by decide)
    have memA : ∀ x, x ∈ A ↔ x ∈ ({.r 0, .r 1, .r 2, .r 3} : Finset (DihedralGroup 4)) := by
      intro x; rw [← SetLike.mem_coe, hA, Finset.mem_coe]
    have memB : ∀ x, x ∈ B ↔ x ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)) := by
      intro x; rw [← SetLike.mem_coe, hB, Finset.mem_coe]
    have memC : ∀ x, x ∈ C ↔ x ∈ ({.r 0, .r 2, .sr 1, .sr 3} : Finset (DihedralGroup 4)) := by
      intro x; rw [← SetLike.mem_coe, hC, Finset.mem_coe]
    have notcyc : ∀ (D : Subgroup (DihedralGroup 4)), Nat.card D = 4 →
        (∀ x ∈ D, x * x = 1) → ¬ IsCyclic D := by
      intro D hD h hc
      obtain ⟨y, hy⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq D).mp hc
      have hyD : y ∈ D := hy ▸ Subgroup.mem_zpowers y
      have h2 : orderOf y ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h y hyD)
      rw [← Nat.card_zpowers, hy, hD] at h2
      omega
    refine ⟨A, B, C, by rw [hA]; simp, ?_, by rw [hB]; simp, by rw [hC]; simp, cA', cB', cC',
      notcyc B cB' ?_, notcyc C cC' ?_, ?_, ?_, ?_, ?_⟩
    · refine (conj12_cyc 4 (by norm_num) (.r 1) (DihedralGroup.orderOf_r_one)).symm ▸ ?_
      symm
      apply Subgroup.eq_of_le_of_card_ge
      · rw [Subgroup.zpowers_le, memA]; decide
      · rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one, cA']
    · intro x hx
      have : ∀ x ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)), x * x = 1 := by decide
      exact this x ((memB x).1 hx)
    · intro x hx
      have : ∀ x ∈ ({.r 0, .r 2, .sr 1, .sr 3} : Finset (DihedralGroup 4)), x * x = 1 := by decide
      exact this x ((memC x).1 hx)
    · intro h
      have : DihedralGroup.r 1 ∈ B := h ▸ (memA _).2 (by decide)
      rw [memB] at this; revert this; decide
    · intro h
      have : DihedralGroup.r 1 ∈ C := h ▸ (memA _).2 (by decide)
      rw [memC] at this; revert this; decide
    · intro h
      have : DihedralGroup.sr 0 ∈ C := h ▸ (memB _).2 (by decide)
      rw [memC] at this; revert this; decide
    · intro D hD
      classical
      let S : Finset (DihedralGroup 4) := Finset.univ.filter (· ∈ D)
      have hS : ∀ x, x ∈ S ↔ x ∈ D := fun x => by simp [S]
      have hSc : S.card = 4 := by
        rw [← Nat.card_eq_finsetCard]
        exact (Nat.card_congr (Equiv.subtypeEquivRight hS)).trans hD
      have key : ∀ S ∈ (Finset.univ : Finset (DihedralGroup 4)).powersetCard 4,
          (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
          S = {.r 0, .r 1, .r 2, .r 3} ∨ S = {.r 0, .r 2, .sr 0, .sr 2} ∨
            S = {.r 0, .r 2, .sr 1, .sr 3} := by decide +kernel
      have := key S (by rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hSc⟩)
        (fun a ha b hb => (hS _).2 (mul_mem ((hS a).1 ha) ((hS b).1 hb)))
      rcases this with h | h | h
      · exact Or.inl (SetLike.ext fun x => by rw [← hS, h, memA])
      · exact Or.inr (Or.inl (SetLike.ext fun x => by rw [← hS, h, memB]))
      · exact Or.inr (Or.inr (SetLike.ext fun x => by rw [← hS, h, memC]))

/-! ### conjugation 13 -/

/-- x.grp.cosets.conjugation.13.solution -/
theorem conjugation13 :
    (∀ (G : Type u) [Group G] (H : Subgroup G) (a : G),
      ((∃ b : G, a • (H : Set G) = MulOpposite.op b • (H : Set G)) ↔
        H.map (MulAut.conj a).toMonoidHom = H) ∧
      a • (H : Set G) = MulOpposite.op a • (H.map (MulAut.conj a).toMonoidHom : Set G)) ∧
    (let H : Set (Perm (Fin 3)) := Subgroup.zpowers (swap (0 : Fin 3) 1);
     let a : Perm (Fin 3) := swap 0 2;
     H = {1, swap 0 1} ∧
     a • H = {swap 0 2, swap 0 1 * swap 1 2} ∧
     MulAut.conj a '' H = {1, swap 2 1} ∧
     MulOpposite.op a • (MulAut.conj a '' H) = a • H ∧
     MulOpposite.op (swap (0 : Fin 3) 2) • H = {swap 0 2, swap 0 2 * swap 1 2} ∧
     MulOpposite.op (swap (1 : Fin 3) 2) • H = {swap 1 2, swap 0 1 * swap 1 2} ∧
     ∀ b : Perm (Fin 3), a • H ≠ MulOpposite.op b • H) := by
  have gen : ∀ (G : Type u) [Group G] (H : Subgroup G) (a : G),
      a • (H : Set G) = MulOpposite.op a • (H.map (MulAut.conj a).toMonoidHom : Set G) := by
    intro G _ H a
    ext z
    have hK : (H.map (MulAut.conj a).toMonoidHom : Set G) = MulAut.conj a '' (H : Set G) := rfl
    rw [hK, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem, mem_conj]
    have : a⁻¹ * (z * a⁻¹) * a = a⁻¹ * z := by group
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_inv,
      MulOpposite.unop_op, this]
  refine ⟨fun G _ H a => ⟨⟨?_, ?_⟩, gen G H a⟩, ?_⟩
  · rintro ⟨b, hb⟩
    have h1 : a ∈ MulOpposite.op b • (H : Set G) := by
      rw [← hb]; exact ⟨1, one_mem H, mul_one a⟩
    have h2 : MulOpposite.op b • (H : Set G) = MulOpposite.op a • (H : Set G) := by
      rw [rightCoset_eq_iff]
      obtain ⟨h, hh, rfl⟩ := h1
      simpa [mul_assoc] using hh
    have h3 := (gen G H a).symm.trans (hb.trans h2)
    exact SetLike.coe_injective (MulAction.injective (MulOpposite.op a) h3)
  · intro h
    exact ⟨a, by rw [gen G H a, h]⟩
  · intro H a
    have hH : H = (({1, swap 0 1} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) :=
      coe_zpowers_invol _ (swap_mul_self _ _)
    have hc : MulAut.conj a '' H = (({1, swap 2 1} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) := by
      rw [hH, ← Finset.coe_image, Finset.coe_inj]; decide
    have haH : a • H = (({swap 0 2, swap 0 1 * swap 1 2} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) := by
      rw [hH, ← Finset.coe_smul_finset, Finset.coe_inj]; decide
    have hr : ∀ b : Perm (Fin 3), MulOpposite.op b • H =
        ((({1, swap 0 1} : Finset (Perm (Fin 3))).image (· * b) : Finset _) : Set (Perm (Fin 3))) := by
      intro b; rw [hH, Finset.coe_image]; rfl
    refine ⟨by rw [hH]; simp, by rw [haH]; simp, by rw [hc]; simp, ?_, ?_, ?_, ?_⟩
    · rw [hc, haH, ← Finset.coe_smul_finset, Finset.coe_inj]; decide
    · rw [hr, ← Finset.coe_pair, Finset.coe_inj]; decide
    · rw [hr, ← Finset.coe_pair, Finset.coe_inj]; decide
    · intro b
      rw [haH, hr, Ne, Finset.coe_inj]
      revert b; decide

/-! ### conjugation 14 -/

/-- x.grp.cosets.conjugation.14.solution -/
theorem conjugation14 :
    (∀ (G : Type u) [Group G] (x g : G),
      let y : G := g * x * g⁻¹;
      {z : G | z * y = y * z} = MulAut.conj g '' {z : G | z * x = x * z} ∧
      Set.BijOn (MulAut.conj g) {z : G | z ^ 2 = x} {z : G | z ^ 2 = y} ∧
      Cardinal.mk {z : G | z ^ 2 = x} = Cardinal.mk {z : G | z ^ 2 = y}) ∧
    (let c : Perm (Fin 4) := swap 0 1 * swap 1 2;
     let d : Perm (Fin 4) := swap 1 2 * swap 2 3;
     let g : Perm (Fin 4) := swap 0 1 * swap 1 2 * swap 2 3;
     g * c * g⁻¹ = d ∧
     {z : Perm (Fin 4) | z ^ 2 = c} = {swap 0 2 * swap 2 1} ∧
     {z : Perm (Fin 4) | z ^ 2 = d} = {swap 1 3 * swap 3 2} ∧
     g * (swap 0 2 * swap 2 1) * g⁻¹ = swap 1 3 * swap 3 2) := by
  constructor
  · intro G _ x g y
    have hsq : ∀ z : G, (MulAut.conj g z) ^ 2 = y ↔ z ^ 2 = x := by
      intro z
      have : y = MulAut.conj g x := rfl
      rw [← map_pow, this, (MulAut.conj g).injective.eq_iff]
    have hb : Set.BijOn (MulAut.conj g) {z : G | z ^ 2 = x} {z : G | z ^ 2 = y} := by
      refine ⟨fun z hz => (hsq z).2 hz, (MulAut.conj g).injective.injOn, fun w hw => ?_⟩
      refine ⟨(MulAut.conj g).symm w, (hsq _).1 ?_, (MulAut.conj g).apply_symm_apply w⟩
      rw [(MulAut.conj g).apply_symm_apply]; exact hw
    refine ⟨?_, hb, Cardinal.mk_congr (hb.equiv _)⟩
    ext z
    rw [mem_conj]
    have : y = MulAut.conj g x := rfl
    have hz : z = MulAut.conj g (g⁻¹ * z * g) := by simp [MulAut.conj_apply, mul_assoc]
    change z * y = y * z ↔ (g⁻¹ * z * g) * x = x * (g⁻¹ * z * g)
    conv_lhs => rw [hz, this, ← map_mul, ← map_mul, (MulAut.conj g).injective.eq_iff]
  · intro c d g
    have h1 : ∀ z : Perm (Fin 4), z ^ 2 = c ↔ z = swap 0 2 * swap 2 1 := by
      simp only [c]; decide +kernel
    have h2 : ∀ z : Perm (Fin 4), z ^ 2 = d ↔ z = swap 1 3 * swap 3 2 := by
      simp only [d]; decide +kernel
    exact ⟨by decide, Set.ext h1, Set.ext h2, by decide⟩

/-! ### conjugation 15 -/

/-- x.grp.cosets.conjugation.15.solution -/
theorem conjugation15 (G : Type u) [Group G] [Finite G] (x : G) :
    let C : Subgroup G := Subgroup.centralizer {x};
    (∀ g : G, g ∈ C ↔ g * x = x * g) ∧
    (∀ g h : G, g * x * g⁻¹ = h * x * h⁻¹ ↔ (g : G ⧸ C) = (h : G ⧸ C)) ∧
    Nat.card {y : G | IsConj x y} = C.index ∧
    Nat.card {y : G | IsConj x y} = Nat.card G / Nat.card C ∧
    Nat.card {y : G | IsConj x y} ∣ Nat.card G := by
  intro C
  have hC : ∀ g : G, g ∈ C ↔ g * x = x * g := by
    intro g
    simp only [C, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    exact eq_comm
  have key : ∀ g h : G, g * x * g⁻¹ = h * x * h⁻¹ ↔ (g : G ⧸ C) = (h : G ⧸ C) := by
    intro g h
    rw [eq_comm (a := (g : G ⧸ C)), QuotientGroup.eq, hC]
    constructor
    · intro e
      calc h⁻¹ * g * x = h⁻¹ * (g * x * g⁻¹) * g := by group
        _ = x * (h⁻¹ * g) := by rw [e]; group
    · intro e
      calc g * x * g⁻¹ = h * (h⁻¹ * g * x) * g⁻¹ := by group
        _ = h * x * h⁻¹ := by rw [e]; group
  let f : G ⧸ C → {y : G | IsConj x y} := fun q =>
    ⟨q.out * x * q.out⁻¹, isConj_iff.2 ⟨q.out, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      have := (key _ _).1 (Subtype.ext_iff.1 h)
      rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    · rintro ⟨y, hy⟩
      obtain ⟨g, rfl⟩ := isConj_iff.1 hy
      refine ⟨(g : G ⧸ C), Subtype.ext ?_⟩
      exact (key _ _).2 (QuotientGroup.out_eq' _)
  have h1 : Nat.card {y : G | IsConj x y} = C.index :=
    (Nat.card_congr (Equiv.ofBijective f hf)).symm
  have h2 := C.card_mul_index
  refine ⟨hC, key, h1, ?_, ?_⟩
  · rw [h1, ← h2, Nat.mul_div_cancel_left _ Nat.card_pos]
  · rw [h1]; exact C.index_dvd_card

/-! ### conjugation 16 -/

lemma conj16_a (G : Type u) [Group G] (a x : G) (m n : ℕ) (t : ℤ)
    (ha : orderOf a = m) (hx : orderOf x = n) (h : a * x * a⁻¹ = x ^ t) :
    (∀ k : ℕ, a ^ k * x * (a ^ k)⁻¹ = x ^ (t ^ k)) ∧ x ^ (t ^ m - 1) = 1 ∧ (n : ℤ) ∣ t ^ m - 1 := by
  have hk : ∀ k : ℕ, a ^ k * x * (a ^ k)⁻¹ = x ^ (t ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : a ^ (k+1) * x * (a ^ (k+1))⁻¹ = a * (a ^ k * x * (a ^ k)⁻¹) * a⁻¹ := by
        rw [pow_succ']; group
      rw [e, ih, ← conj_zpow, h, ← zpow_mul, ← pow_succ']
  have h1 : x ^ (t ^ m - 1) = 1 := by
    have hm := hk m
    rw [← ha, pow_orderOf_eq_one, ha] at hm
    simp only [one_mul, inv_one, mul_one] at hm
    rw [zpow_sub, zpow_one, ← hm, mul_inv_cancel]
  exact ⟨hk, h1, by rw [← hx]; exact orderOf_dvd_iff_zpow_eq_one.2 h1⟩

def aMap : Perm (ZMod 7) where
  toFun q := 2 * q
  invFun q := 4 * q
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def xMap : Perm (ZMod 7) := Equiv.addRight 1

/-- x.grp.cosets.conjugation.16.solution -/
theorem conjugation16 :
    (∀ (G : Type u) [Group G] (a x : G) (m n : ℕ) (t : ℤ), 0 < m → 0 < n →
      orderOf a = m → orderOf x = n → a * x * a⁻¹ = x ^ t →
      (∀ k : ℕ, a ^ k * x * (a ^ k)⁻¹ = x ^ (t ^ k)) ∧ t ^ m ≡ 1 [ZMOD (n : ℤ)]) ∧
    (∀ (G : Type u) [Group G] (a x : G), orderOf a = 3 → orderOf x = 5 → a * x * a⁻¹ ≠ x ^ 2) ∧
    (∃ a x : Perm (ZMod 7), (∀ q, a q = 2 * q) ∧ (∀ q, x q = q + 1) ∧ (∀ q, a⁻¹ q = 4 * q) ∧
      (∀ q, (a * x * a⁻¹) q = q + 2) ∧ a * x * a⁻¹ = x ^ 2 ∧ orderOf a = 3 ∧ orderOf x = 7 ∧
      (2 : ℤ) ^ 3 ≡ 1 [ZMOD 7]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ a x m n t _ _ ha hx h
    obtain ⟨h1, _, h3⟩ := conj16_a G a x m n t ha hx h
    exact ⟨h1, (Int.modEq_iff_dvd.2 h3).symm⟩
  · intro G _ a x ha hx h
    have h' : a * x * a⁻¹ = x ^ (2 : ℤ) := by rw [h]; exact (zpow_natCast x 2).symm
    obtain ⟨_, _, h3⟩ := conj16_a G a x 3 5 2 ha hx h'
    norm_num at h3
  · refine ⟨aMap, xMap, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · unfold aMap xMap; decide
    · unfold aMap xMap; decide
    · have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      exact orderOf_eq_prime (by unfold aMap; decide) (by unfold aMap; decide)
    · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      exact orderOf_eq_prime (by unfold xMap; decide) (by unfold xMap; decide)
    · decide

/-! ### conjugation 17 -/

lemma ord_prime {G : Type*} [Monoid G] (x : G) (p : ℕ) (hp : p.Prime) (h1 : x ^ p = 1)
    (h2 : x ≠ 1) : orderOf x = p :=
  have : Fact p.Prime := ⟨hp⟩
  orderOf_eq_prime h1 h2

/-- x.grp.cosets.conjugation.17.solution -/
theorem conjugation17 :
    (∃ P A B D : GL (Fin 2) ℚ,
      (P : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 1] ∧
      (A : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 0, 2] ∧
      (B : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 2] ∧ D = A ∧
      P * A * P⁻¹ = B ∧ P⁻¹ * B * P = D ∧ IsConj A B ∧
      (B : Matrix (Fin 2) (Fin 2) ℚ).mulVec ![1, 0] = (1 : ℚ) • ![1, 0] ∧
      (B : Matrix (Fin 2) (Fin 2) ℚ).mulVec ![1, 1] = (2 : ℚ) • ![1, 1]) ∧
    (∃ P A B : GL (Fin 2) ℚ,
      (P : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 1; 1, 0] ∧
      (A : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 1] ∧
      (B : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 1, 1] ∧
      P⁻¹ = P ∧ P * A * P⁻¹ = B ∧ IsConj A B) ∧
    (∀ A B : GL (Fin 2) ℚ, (A : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 1] →
      (B : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 0, 1] → ¬ IsConj A B) ∧
    (∀ A B : GL (Fin 2) ℚ, (A : Matrix (Fin 2) (Fin 2) ℚ) = !![2, 0; 0, 1] →
      (B : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 0, 3] → ¬ IsConj A B) ∧
    (∃ s q r c d : GL (Fin 2) (ZMod 2),
      (s : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![0, 1; 1, 0] ∧
      (q : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![1, 1; 0, 1] ∧
      (r : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![1, 0; 1, 1] ∧
      (c : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![0, 1; 1, 1] ∧
      (d : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![1, 1; 1, 0] ∧
      Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧
      (∀ g : GL (Fin 2) (ZMod 2), g ∈ ({1, s, q, r, c, d} : Set (GL (Fin 2) (ZMod 2)))) ∧
      orderOf s = 2 ∧ orderOf q = 2 ∧ orderOf r = 2 ∧ orderOf c = 3 ∧ orderOf d = 3 ∧
      q⁻¹ = q ∧ q * s * q⁻¹ = r ∧ s * c * s⁻¹ = d ∧
      {g : GL (Fin 2) (ZMod 2) | IsConj 1 g} = {1} ∧ {g : GL (Fin 2) (ZMod 2) | IsConj s g} = {s, q, r} ∧ {g : GL (Fin 2) (ZMod 2) | IsConj c g} = {c, d} ∧
      Nat.card {g : GL (Fin 2) (ZMod 2) | IsConj 1 g} = 1 ∧ Nat.card {g : GL (Fin 2) (ZMod 2) | IsConj s g} = 3 ∧
      Nat.card {g : GL (Fin 2) (ZMod 2) | IsConj c g} = 2 ∧ Nat.card (ConjClasses (GL (Fin 2) (ZMod 2))) = 3) ∧
    (Nat.card {g : Perm (Fin 3) | IsConj 1 g} = 1 ∧
      Nat.card {g : Perm (Fin 3) | IsConj (swap 0 1) g} = 3 ∧
      Nat.card {g : Perm (Fin 3) | IsConj (swap 0 1 * swap 1 2) g} = 2 ∧
      Nat.card (ConjClasses (Perm (Fin 3))) = 3) := by
  have mk : ∀ (M N : Matrix (Fin 2) (Fin 2) ℚ), M * N = 1 → N * M = 1 →
      ∃ u : GL (Fin 2) ℚ, (u : Matrix (Fin 2) (Fin 2) ℚ) = M ∧
        ((u⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = N :=
    fun M N h1 h2 => ⟨⟨M, N, h1, h2⟩, rfl, rfl⟩
  have conj_iff : ∀ A B : GL (Fin 2) ℚ, IsConj A B → ∃ P : GL (Fin 2) ℚ,
      (P : Matrix (Fin 2) (Fin 2) ℚ) * A = B * P := by
    intro A B h
    obtain ⟨P, hP⟩ := isConj_iff.1 h
    refine ⟨P, ?_⟩
    rw [← hP]; simp [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨P, hP, hPi⟩ := mk !![1, 1; 0, 1] !![1, -1; 0, 1]
      (by rw [Matrix.one_fin_two]; norm_num) (by rw [Matrix.one_fin_two]; norm_num)
    obtain ⟨A, hA, _⟩ := mk !![1, 0; 0, 2] !![1, 0; 0, 1/2]
      (by rw [Matrix.one_fin_two]; norm_num) (by rw [Matrix.one_fin_two]; norm_num)
    obtain ⟨B, hB, _⟩ := mk !![1, 1; 0, 2] !![1, -1/2; 0, 1/2]
      (by rw [Matrix.one_fin_two]; norm_num) (by rw [Matrix.one_fin_two]; norm_num)
    have h : P * A * P⁻¹ = B := by
      apply Units.ext
      simp only [Units.val_mul, hP, hPi, hA, hB]
      norm_num
    refine ⟨P, A, B, A, hP, hA, hB, rfl, h, by rw [← h]; group, isConj_iff.2 ⟨P, h⟩, ?_, ?_⟩
    · rw [hB]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    · rw [hB]; ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct]
  · obtain ⟨P, hP, hPi⟩ := mk !![0, 1; 1, 0] !![0, 1; 1, 0]
      (by rw [Matrix.one_fin_two]; norm_num) (by rw [Matrix.one_fin_two]; norm_num)
    obtain ⟨A, hA, _⟩ := mk !![1, 1; 0, 1] !![1, -1; 0, 1]
      (by rw [Matrix.one_fin_two]; norm_num) (by rw [Matrix.one_fin_two]; norm_num)
    obtain ⟨B, hB, _⟩ := mk !![1, 0; 1, 1] !![1, 0; -1, 1]
      (by rw [Matrix.one_fin_two]; norm_num) (by rw [Matrix.one_fin_two]; norm_num)
    have h : P * A * P⁻¹ = B := by
      apply Units.ext
      simp only [Units.val_mul, hP, hPi, hA, hB]
      norm_num
    exact ⟨P, A, B, hP, hA, hB, Units.ext (hPi.trans hP.symm), h, isConj_iff.2 ⟨P, h⟩⟩
  · intro A B hA hB h
    have hB1 : B = 1 := Units.ext (by rw [hB, Units.val_one, Matrix.one_fin_two])
    rw [hB1] at h
    have : A = 1 := isConj_one_left.1 h
    rw [this, Units.val_one] at hA
    have := congrFun (congrFun hA 0) 1
    simp at this
  · intro A B hA hB h
    obtain ⟨P, hP⟩ := conj_iff A B h
    have hd := congrArg Matrix.det hP
    rw [Matrix.det_mul, Matrix.det_mul, hA, hB] at hd
    have hP0 : (P : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 P.isUnit).ne_zero
    rw [mul_comm] at hd
    have := mul_right_cancel₀ hP0 hd
    norm_num [Matrix.det_fin_two_of] at this
  · have mk2 : ∀ M N : Matrix (Fin 2) (Fin 2) (ZMod 2), M * N = 1 → N * M = 1 →
        ∃ u : GL (Fin 2) (ZMod 2), (u : Matrix (Fin 2) (Fin 2) (ZMod 2)) = M :=
      fun M N h1 h2 => ⟨⟨M, N, h1, h2⟩, rfl⟩
    obtain ⟨s, hs⟩ := mk2 !![0, 1; 1, 0] !![0, 1; 1, 0] (by decide) (by decide)
    obtain ⟨q, hq⟩ := mk2 !![1, 1; 0, 1] !![1, 1; 0, 1] (by decide) (by decide)
    obtain ⟨r, hr⟩ := mk2 !![1, 0; 1, 1] !![1, 0; 1, 1] (by decide) (by decide)
    obtain ⟨c, hc⟩ := mk2 !![0, 1; 1, 1] !![1, 1; 1, 0] (by decide) (by decide)
    obtain ⟨d, hd⟩ := mk2 !![1, 1; 1, 0] !![0, 1; 1, 1] (by decide) (by decide)
    have card : Fintype.card (GL (Fin 2) (ZMod 2)) = 6 := by decide +kernel
    have all : ∀ g : GL (Fin 2) (ZMod 2), g ∈ ({1, s, q, r, c, d} : Finset (GL (Fin 2) (ZMod 2))) := by
      have : ({1, s, q, r, c, d} : Finset (GL (Fin 2) (ZMod 2))) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [card]
        have es : s = ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩ := Units.ext hs
        have eq' : q = ⟨!![1, 1; 0, 1], !![1, 1; 0, 1], by decide, by decide⟩ := Units.ext hq
        have er : r = ⟨!![1, 0; 1, 1], !![1, 0; 1, 1], by decide, by decide⟩ := Units.ext hr
        have ec : c = ⟨!![0, 1; 1, 1], !![1, 1; 1, 0], by decide, by decide⟩ := Units.ext hc
        have ed : d = ⟨!![1, 1; 1, 0], !![0, 1; 1, 1], by decide, by decide⟩ := Units.ext hd
        rw [es, eq', er, ec, ed]; decide +kernel
      intro g; rw [this]; exact Finset.mem_univ _
    have es : s = ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩ := Units.ext hs
    have eq' : q = ⟨!![1, 1; 0, 1], !![1, 1; 0, 1], by decide, by decide⟩ := Units.ext hq
    have er : r = ⟨!![1, 0; 1, 1], !![1, 0; 1, 1], by decide, by decide⟩ := Units.ext hr
    have ec : c = ⟨!![0, 1; 1, 1], !![1, 1; 1, 0], by decide, by decide⟩ := Units.ext hc
    have ed : d = ⟨!![1, 1; 1, 0], !![0, 1; 1, 1], by decide, by decide⟩ := Units.ext hd
    have os : orderOf s = 2 := ord_prime s 2 (by norm_num) (by rw [es]; decide +kernel) (by rw [es]; decide +kernel)
    have oq : orderOf q = 2 := ord_prime q 2 (by norm_num) (by rw [eq']; decide +kernel) (by rw [eq']; decide +kernel)
    have or' : orderOf r = 2 := ord_prime r 2 (by norm_num) (by rw [er]; decide +kernel) (by rw [er]; decide +kernel)
    have oc : orderOf c = 3 := ord_prime c 3 (by norm_num) (by rw [ec]; decide +kernel) (by rw [ec]; decide +kernel)
    have od : orderOf d = 3 := ord_prime d 3 (by norm_num) (by rw [ed]; decide +kernel) (by rw [ed]; decide +kernel)
    have qinv : q⁻¹ = q := by rw [eq']; decide +kernel
    have c1 : q * s * q⁻¹ = r := by rw [es, eq', er]; decide +kernel
    have c2 : s * c * s⁻¹ = d := by rw [es, ec, ed]; decide +kernel
    have k1 : ∀ g : GL (Fin 2) (ZMod 2), IsConj 1 g ↔ g ∈ ({1} : Finset _) := by
      intro g; rw [Finset.mem_singleton]; exact isConj_one_right
    have k2 : ∀ g : GL (Fin 2) (ZMod 2), IsConj s g ↔ g ∈ ({s, q, r} : Finset _) := by
      intro g
      rw [isConj_iff, es, eq', er]; revert g; decide +kernel
    have k3 : ∀ g : GL (Fin 2) (ZMod 2), IsConj c g ↔ g ∈ ({c, d} : Finset _) := by
      intro g
      rw [isConj_iff, ec, ed]; revert g; decide +kernel
    have n1 : Nat.card {g : GL (Fin 2) (ZMod 2) | IsConj 1 g} = 1 :=
      (Nat.card_congr (Equiv.subtypeEquivRight k1)).trans
        ((Nat.card_eq_finsetCard _).trans (Finset.card_singleton _))
    have n2 : Nat.card {g : GL (Fin 2) (ZMod 2) | IsConj s g} = 3 :=
      (Nat.card_congr (Equiv.subtypeEquivRight k2)).trans
        ((Nat.card_eq_finsetCard _).trans (by rw [es, eq', er]; decide +kernel))
    have n3 : Nat.card {g : GL (Fin 2) (ZMod 2) | IsConj c g} = 2 :=
      (Nat.card_congr (Equiv.subtypeEquivRight k3)).trans
        ((Nat.card_eq_finsetCard _).trans (by rw [ec, ed]; decide +kernel))
    have ncl : Nat.card (ConjClasses (GL (Fin 2) (ZMod 2))) = 3 := by
      let f : Fin 3 → ConjClasses (GL (Fin 2) (ZMod 2)) :=
        fun i => ConjClasses.mk (![1, s, c] i)
      have hf : Function.Bijective f := by
        constructor
        · intro i j h
          have h' := ConjClasses.mk_eq_mk_iff_isConj.1 h
          have ord : ∀ i : Fin 3, orderOf (![1, s, c] i) = i.val + 1 := by
            intro i; fin_cases i
            · exact orderOf_one
            · exact os
            · exact oc
          obtain ⟨g, hg⟩ := isConj_iff.1 h'
          have e := ord j
          rw [← hg, show g * ![1, s, c] i * g⁻¹ = MulAut.conj g (![1, s, c] i) from rfl,
            MulEquiv.orderOf_eq, ord i] at e
          exact Fin.ext (by omega)
        · intro y
          obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective y
          have hg := all g
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          have cj : ∀ a b : GL (Fin 2) (ZMod 2), IsConj a b → ConjClasses.mk a = ConjClasses.mk b :=
            fun a b h => ConjClasses.mk_eq_mk_iff_isConj.2 h
          rcases hg with rfl | h | h | h | h | h
          · exact ⟨0, rfl⟩
          · exact ⟨1, cj _ _ ((k2 g).2 (by simp [h]))⟩
          · exact ⟨1, cj _ _ ((k2 g).2 (by simp [h]))⟩
          · exact ⟨1, cj _ _ ((k2 g).2 (by simp [h]))⟩
          · exact ⟨2, cj _ _ ((k3 g).2 (by simp [h]))⟩
          · exact ⟨2, cj _ _ ((k3 g).2 (by simp [h]))⟩
      rw [← Nat.card_eq_of_bijective f hf, Nat.card_fin]
    refine ⟨s, q, r, c, d, hs, hq, hr, hc, hd, by rw [Nat.card_eq_fintype_card, card],
      fun g => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; simpa using all g, os, oq, or', oc, od, qinv, c1, c2,
      Set.ext fun g => by simp, Set.ext fun g => by simpa using k2 g,
      Set.ext fun g => by simpa using k3 g, n1, n2, n3, ncl⟩
  · have k : ∀ a : Perm (Fin 3), Nat.card {g : Perm (Fin 3) | IsConj a g} =
        (Finset.univ.filter fun g => ∃ c, c * a * c⁻¹ = g).card := by
      intro a
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by simp [isConj_iff])
    refine ⟨by rw [k]; decide, by rw [k]; decide, by rw [k]; decide, ?_⟩
    let f : Fin 3 → ConjClasses (Perm (Fin 3)) :=
      fun i => ConjClasses.mk (![1, swap 0 1, swap 0 1 * swap 1 2] i)
    have hf : Function.Bijective f := by
      constructor
      · intro i j h
        have h' := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)
        revert h'; revert i j; decide
      · intro y
        obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective y
        have : ∀ g : Perm (Fin 3), ∃ i : Fin 3, ∃ c : Perm (Fin 3),
            c * ![1, swap 0 1, swap 0 1 * swap 1 2] i * c⁻¹ = g := by decide
        obtain ⟨i, hi⟩ := this g
        exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 hi)⟩
    rw [← Nat.card_eq_of_bijective f hf, Nat.card_fin]

/-! ### conjugation 18 -/

lemma conj18_a (G : Type u) [Group G] [Finite G] (hG : Odd (Nat.card G)) (x : G)
    (h : IsConj x x⁻¹) : x = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  have h2 : g ^ 2 * x = x * g ^ 2 := by
    have : g ^ 2 * x * (g ^ 2)⁻¹ = x := by
      have e : g ^ 2 * x * (g ^ 2)⁻¹ = g * (g * x * g⁻¹) * g⁻¹ := by rw [pow_two]; group
      have e' : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [e, hg, e', hg, inv_inv]
    calc g ^ 2 * x = g ^ 2 * x * (g ^ 2)⁻¹ * g ^ 2 := by group
      _ = x * g ^ 2 := by rw [this]
  obtain ⟨j, hj⟩ := hG.of_dvd_nat (orderOf_dvd_natCard g)
  have hgp : (g ^ 2) ^ (j + 1) = g := by
    rw [← pow_mul, show 2 * (j+1) = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
  have hc : g * x = x * g := by
    have := Commute.pow_left (show Commute (g^2) x from h2) (j+1)
    rwa [hgp] at this
  have hx : x⁻¹ = x := by rw [← hg, hc, mul_inv_cancel_right]
  have hx2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by
    rw [pow_two]; nth_rewrite 1 [← hx]; exact inv_mul_cancel x)
  rcases (Nat.dvd_prime Nat.prime_two).1 hx2 with h1 | h1
  · exact orderOf_eq_one_iff.1 h1
  · have := h1 ▸ hG.of_dvd_nat (orderOf_dvd_natCard x)
    exact absurd this (by decide)

lemma conj18_b (G : Type u) [Group G] [Finite G] (hG : Odd (Nat.card G)) :
    Odd (Nat.card (ConjClasses G)) := by
  classical
  have : Fintype (ConjClasses G) := Fintype.ofFinite _
  have inv : ∀ a b : G, IsConj a b → ConjClasses.mk a⁻¹ = ConjClasses.mk b⁻¹ := by
    intro a b h
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨c, by rw [← hc]; group⟩)
  let s : ConjClasses G → ConjClasses G :=
    Quotient.lift (fun a => ConjClasses.mk a⁻¹) inv
  have hs : ∀ a : G, s (ConjClasses.mk a) = ConjClasses.mk a⁻¹ := fun _ => rfl
  have hinv : Function.Involutive s := by
    intro c
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
    rw [hs, hs, inv_inv]
  let σ : Perm (ConjClasses G) := hinv.toPerm s
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1)
    (show (⇑σ)^[2 ^ 1] = id from funext fun c => hinv c)
  have one : Fintype.card (Function.fixedPoints σ) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨ConjClasses.mk 1, show s (ConjClasses.mk 1) = ConjClasses.mk 1 by rw [hs, inv_one]⟩, fun ⟨c, hc⟩ => ?_⟩
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
    have hc' : ConjClasses.mk a⁻¹ = ConjClasses.mk a := hc
    have : a = 1 := conj18_a G hG a (ConjClasses.mk_eq_mk_iff_isConj.1 hc').symm
    simp [this]
  rw [one] at this
  rw [Nat.card_eq_fintype_card, Nat.odd_iff]
  exact this

def affP (p : Fin 3 × ZMod 7) : Perm (ZMod 7) := xMap ^ p.2.val * aMap ^ p.1.val

/-- x.grp.cosets.conjugation.18.solution -/
theorem conjugation18 :
    (∀ (G : Type u) [Group G] [Finite G], Odd (Nat.card G) →
      (∀ x : G, IsConj x x⁻¹ → x = 1) ∧ Odd (Nat.card (ConjClasses G))) ∧
    (∃ a x : Perm (ZMod 7), (∀ q, a q = 2 * q) ∧ (∀ q, x q = q + 1) ∧
      let G : Subgroup (Perm (ZMod 7)) := Subgroup.closure {a, x};
      Nat.card G = 21 ∧
      ∃ α β : G, (α : Perm (ZMod 7)) = a ∧ (β : Perm (ZMod 7)) = x ∧
        {g : G | IsConj 1 g} = {1} ∧
        {g : G | IsConj β g} = {β, β ^ 2, β ^ 4} ∧
        {g : G | IsConj (β ^ 3) g} = {β ^ 3, β ^ 5, β ^ 6} ∧
        {g : G | IsConj α g} = {g : G | ∃ b : ZMod 7, ∀ q, (g : Perm (ZMod 7)) q = 2 * q + b} ∧
        {g : G | IsConj (α ^ 2) g} = {g : G | ∃ b : ZMod 7, ∀ q, (g : Perm (ZMod 7)) q = 4 * q + b} ∧
        Nat.card {g : G | IsConj 1 g} = 1 ∧ Nat.card {g : G | IsConj β g} = 3 ∧
        Nat.card {g : G | IsConj (β ^ 3) g} = 3 ∧ Nat.card {g : G | IsConj α g} = 7 ∧
        Nat.card {g : G | IsConj (α ^ 2) g} = 7 ∧
        Nat.card (ConjClasses G) = 5 ∧
        (∀ g : G, IsConj β g ↔ IsConj (β ^ 3) g⁻¹) ∧
        (∀ g : G, IsConj α g ↔ IsConj (α ^ 2) g⁻¹)) := by
  refine ⟨fun G _ _ hG => ⟨conj18_a G hG, conj18_b G hG⟩, aMap, xMap, fun _ => rfl, fun _ => rfl, ?_⟩
  intro G
  have app : ∀ p q, affP p q = 2 ^ p.1.val * q + p.2 := by unfold affP aMap xMap; decide +kernel
  have inj : Function.Injective affP := by unfold Function.Injective affP aMap xMap; decide +kernel
  let mul (p q : Fin 3 × ZMod 7) : Fin 3 × ZMod 7 := (p.1 + q.1, 2 ^ p.1.val * q.2 + p.2)
  have hmul : ∀ p q, affP p * affP q = affP (mul p q) := by
    unfold affP aMap xMap mul; decide +kernel
  let inv (p : Fin 3 × ZMod 7) : Fin 3 × ZMod 7 := (-p.1, -(2 ^ (-p.1).val * p.2))
  have hinv : ∀ p, mul p (inv p) = (0, 0) := by unfold mul inv; decide
  have h00 : affP (0, 0) = 1 := by unfold affP; simp
  have hinv' : ∀ p, (affP p)⁻¹ = affP (inv p) := fun p =>
    inv_eq_of_mul_eq_one_right (by rw [hmul, hinv, h00])
  have ha : affP (1, 0) = aMap := by unfold affP; simp
  have hx : affP (0, 1) = xMap := by
    unfold affP; rw [show (1 : ZMod 7).val = 1 from rfl]; simp
  let K : Subgroup (Perm (ZMod 7)) :=
    { carrier := Set.range affP
      one_mem' := ⟨_, h00⟩
      mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨_, (hmul p q).symm⟩
      inv_mem' := by rintro _ ⟨p, rfl⟩; exact ⟨_, (hinv' p).symm⟩ }
  have haG : aMap ∈ G := Subgroup.subset_closure (by simp)
  have hxG : xMap ∈ G := Subgroup.subset_closure (by simp)
  have mem : ∀ p, affP p ∈ G := fun p => mul_mem (pow_mem hxG _) (pow_mem haG _)
  have GK : G ≤ K := by
    refine (Subgroup.closure_le K).2 ?_
    rintro y (rfl | rfl)
    · exact ⟨_, ha⟩
    · exact ⟨_, hx⟩
  let e : Fin 3 × ZMod 7 → G := fun p => ⟨affP p, mem p⟩
  have ebij : Function.Bijective e := by
    constructor
    · intro p q h; exact inj (congrArg Subtype.val h)
    · rintro ⟨y, hy⟩
      obtain ⟨p, rfl⟩ := GK hy
      exact ⟨p, rfl⟩
  have cardG : Nat.card G = 21 := by
    rw [← Nat.card_eq_of_bijective e ebij]; simp
  let R (p q : Fin 3 × ZMod 7) : Prop := ∃ c : Fin 3 × ZMod 7, mul c p = mul q c
  have hR : ∀ p q, IsConj (e p) (e q) ↔ R p q := by
    intro p q
    rw [isConj_iff]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨c, rfl⟩ := ebij.2 c
      refine ⟨c, inj ?_⟩
      have := congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 hc)
      simpa only [Subgroup.coe_mul, e, hmul] using this
    · rintro ⟨c, hc⟩
      refine ⟨e c, mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)⟩
      simp only [Subgroup.coe_mul, e, hmul, hc]
  have epow : ∀ (p : Fin 3 × ZMod 7) (n : ℕ), (e p) ^ n = e ((mul p)^[n] (0,0)) := by
    intro p n
    induction n with
    | zero => exact Subtype.ext h00.symm
    | succ n ih =>
      rw [pow_succ', ih, Function.iterate_succ_apply']
      exact Subtype.ext (hmul _ _)
  have einv : ∀ p, (e p)⁻¹ = e (inv p) := fun p => Subtype.ext (hinv' p)
  have e1 : (1 : G) = e (0, 0) := Subtype.ext h00.symm
  have cls : ∀ (p : Fin 3 × ZMod 7) (T : Finset (Fin 3 × ZMod 7)), (∀ q, R p q ↔ q ∈ T) →
      {g : G | IsConj (e p) g} = e '' (T : Set _) ∧ Nat.card {g : G | IsConj (e p) g} = T.card := by
    intro p T h
    have hs : {g : G | IsConj (e p) g} = e '' (T : Set _) := by
      ext g
      obtain ⟨q, rfl⟩ := ebij.2 g
      rw [ebij.1.mem_set_image, Set.mem_ofPred_eq, hR, h, Finset.mem_coe]
    refine ⟨hs, ?_⟩
    rw [hs, Nat.card_image_of_injective ebij.1]
    exact Nat.card_eq_finsetCard T
  have c0 := cls (0,0) {(0,0)} (by unfold R mul; decide +kernel)
  have c1 := cls (0,1) {(0,1), (0,2), (0,4)} (by unfold R mul; decide +kernel)
  have c3 := cls (0,3) {(0,3), (0,5), (0,6)} (by unfold R mul; decide +kernel)
  have ca := cls (1,0) (Finset.univ.filter fun q => q.1 = 1) (by unfold R mul; decide +kernel)
  have ca2 := cls (2,0) (Finset.univ.filter fun q => q.1 = 2) (by unfold R mul; decide +kernel)
  have eβ : (⟨xMap, hxG⟩ : G) = e (0,1) := Subtype.ext hx.symm
  have eα : (⟨aMap, haG⟩ : G) = e (1,0) := Subtype.ext ha.symm
  have p2 : e (0,1) ^ 2 = e (0,2) := by rw [epow]; congr 1
  have p3 : e (0,1) ^ 3 = e (0,3) := by rw [epow]; congr 1
  have p4 : e (0,1) ^ 4 = e (0,4) := by rw [epow]; congr 1
  have p5 : e (0,1) ^ 5 = e (0,5) := by rw [epow]; congr 1
  have p6 : e (0,1) ^ 6 = e (0,6) := by rw [epow]; congr 1
  have a2 : e (1,0) ^ 2 = e (2,0) := by rw [epow]; congr 1
  have lin : ∀ (i : Fin 3) (m : ZMod 7), (2 : ZMod 7) ^ i.val = m →
      (∀ j : Fin 3, (2 : ZMod 7) ^ j.val = m → j = i) →
      e '' ((Finset.univ.filter fun q : Fin 3 × ZMod 7 => q.1 = i) : Set (Fin 3 × ZMod 7)) =
        {g : G | ∃ b : ZMod 7, ∀ q, (g : Perm (ZMod 7)) q = m * q + b} := by
    intro i m hm huni
    ext g
    obtain ⟨p, rfl⟩ := ebij.2 g
    rw [ebij.1.mem_set_image, Finset.coe_filter]
    simp only [Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨p.2, fun q => by rw [show (e p : Perm (ZMod 7)) = affP p from rfl, app, h, hm]⟩
    · rintro ⟨b, hb⟩
      apply huni
      have h0 := hb 0
      have h1 := hb 1
      rw [show (e p : Perm (ZMod 7)) = affP p from rfl, app] at h0 h1
      simp only [mul_zero, zero_add, mul_one] at h0 h1
      rw [h0] at h1
      exact add_right_cancel h1
  refine ⟨cardG, ⟨aMap, haG⟩, ⟨xMap, hxG⟩, rfl, rfl, ?_⟩
  simp only [eα, eβ, e1, p2, p3, p4, p5, p6, a2]
  have ncl : Nat.card (ConjClasses G) = 5 := by
    let rep : Fin 5 → Fin 3 × ZMod 7 := ![(0,0), (0,1), (0,3), (1,0), (2,0)]
    let f : Fin 5 → ConjClasses G := fun i => ConjClasses.mk (e (rep i))
    have hf : Function.Bijective f := by
      constructor
      · intro i j h
        have h' := (hR _ _).1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)
        have key : ∀ i j : Fin 5, R (rep i) (rep j) → i = j := by
          unfold R mul rep; decide +kernel
        exact key i j h'
      · intro y
        obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective y
        obtain ⟨q, rfl⟩ := ebij.2 g
        have key : ∀ q, ∃ i, R (rep i) q := by unfold R mul rep; decide +kernel
        obtain ⟨i, hi⟩ := key q
        exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.2 ((hR _ _).2 hi)⟩
    rw [← Nat.card_eq_of_bijective f hf, Nat.card_fin]
  refine ⟨?_, ?_, ?_, ?_, ?_, c0.2, c1.2.trans (by decide), c3.2.trans (by decide),
    ca.2.trans (by decide), ca2.2.trans (by decide), ncl, ?_, ?_⟩
  · rw [c0.1]; simp
  · rw [c1.1]; simp [Set.image_insert_eq]
  · rw [c3.1]; simp [Set.image_insert_eq]
  · rw [ca.1]; exact lin 1 2 (by decide) (by decide)
  · rw [ca2.1]; exact lin 2 4 (by decide) (by decide)
  · intro g
    obtain ⟨q, rfl⟩ := ebij.2 g
    rw [einv, hR, hR]
    have key : ∀ q, R (0,1) q ↔ R (0,3) (inv q) := by unfold R mul inv; decide +kernel
    exact key q
  · intro g
    obtain ⟨q, rfl⟩ := ebij.2 g
    rw [einv, hR, hR]
    have key : ∀ q, R (1,0) q ↔ R (2,0) (inv q) := by unfold R mul inv; decide +kernel
    exact key q

/-! ### conjugation 19 -/

/-- x.grp.cosets.conjugation.19.solution -/
theorem conjugation19 :
    (∀ (G : Type u) [Group G] (H K : Subgroup G) (g : G),
      let H' : Subgroup G := H.map (MulAut.conj g).toMonoidHom;
      let K' : Subgroup G := K.map (MulAut.conj g).toMonoidHom;
      MulAut.conj g '' ((H : Set G) * K) = (H' : Set G) * K' ∧
      ((∃ L : Subgroup G, (L : Set G) = (H : Set G) * K) →
        ∃ L : Subgroup G, (L : Set G) = (H' : Set G) * K') ∧
      ((H : Set G) * K = K * H ↔ (H' : Set G) * K' = K' * H')) ∧
    (let H : Set (Perm (Fin 3)) := Subgroup.zpowers (swap (0 : Fin 3) 1);
     let K : Set (Perm (Fin 3)) := Subgroup.zpowers (swap (0 : Fin 3) 2);
     let c := MulAut.conj (swap (1 : Fin 3) 2);
     c '' H = K ∧ c '' K = H ∧ c '' (H * K) = K * H ∧
     Nat.card (H * K : Set (Perm (Fin 3))) = 4 ∧ Nat.card (K * H : Set (Perm (Fin 3))) = 4 ∧
     (¬ ∃ L : Subgroup (Perm (Fin 3)), (L : Set (Perm (Fin 3))) = H * K) ∧
     (¬ ∃ L : Subgroup (Perm (Fin 3)), (L : Set (Perm (Fin 3))) = K * H)) := by
  constructor
  · intro G _ H K g H' K'
    have key : ∀ A B : Set G, MulAut.conj g '' (A * B) = (MulAut.conj g '' A) * (MulAut.conj g '' B) :=
      fun A B => Set.image_mul (MulAut.conj g)
    have hH : (H' : Set G) = MulAut.conj g '' H := rfl
    have hK : (K' : Set G) = MulAut.conj g '' K := rfl
    refine ⟨by rw [key, hH, hK], ?_, ?_⟩
    · rintro ⟨L, hL⟩
      refine ⟨L.map (MulAut.conj g).toMonoidHom, ?_⟩
      change MulAut.conj g '' (L : Set G) = _
      rw [hL, key, hH, hK]
    · rw [hH, hK, ← key, ← key]
      exact (Set.image_injective.mpr (MulAut.conj g).injective).eq_iff.symm
  · intro H K c
    have hH : H = (({1, swap 0 1} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) :=
      coe_zpowers_invol _ (swap_mul_self _ _)
    have hK : K = (({1, swap 0 2} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) :=
      coe_zpowers_invol _ (swap_mul_self _ _)
    have nosub : ∀ S : Finset (Perm (Fin 3)), (¬ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
        ¬ ∃ L : Subgroup (Perm (Fin 3)), (L : Set (Perm (Fin 3))) = S := by
      rintro S h ⟨L, hL⟩
      apply h
      intro a ha b hb
      have ha' : a ∈ L := by rw [← SetLike.mem_coe, hL]; exact ha
      have hb' : b ∈ L := by rw [← SetLike.mem_coe, hL]; exact hb
      have := mul_mem ha' hb'
      rwa [← SetLike.mem_coe, hL] at this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hH, hK, ← Finset.coe_image, Finset.coe_inj]; decide
    · rw [hH, hK, ← Finset.coe_image, Finset.coe_inj]; decide
    · rw [hH, hK, ← Finset.coe_mul, ← Finset.coe_mul, ← Finset.coe_image, Finset.coe_inj]; decide
    · rw [hH, hK, ← Finset.coe_mul]; exact (Nat.card_eq_finsetCard _).trans (by decide)
    · rw [hH, hK, ← Finset.coe_mul]; exact (Nat.card_eq_finsetCard _).trans (by decide)
    · rw [hH, hK, ← Finset.coe_mul]; exact nosub _ (by decide)
    · rw [hH, hK, ← Finset.coe_mul]; exact nosub _ (by decide)

/-! ### cosets 01 -/

/-- x.grp.cosets.cosets.01.solution -/
theorem cosets01 :
    (let H : Set (ZMod 12) := AddSubgroup.zmultiples (8 : ZMod 12);
     H = {0, 4, 8} ∧
     (∀ a : ZMod 12, a +ᵥ H = {0, 4, 8} ∨ a +ᵥ H = {1, 5, 9} ∨ a +ᵥ H = {2, 6, 10} ∨
       a +ᵥ H = {3, 7, 11}) ∧
     (0 : ZMod 12) +ᵥ H = {0, 4, 8} ∧ (1 : ZMod 12) +ᵥ H = {1, 5, 9} ∧
     (2 : ZMod 12) +ᵥ H = {2, 6, 10} ∧ (3 : ZMod 12) +ᵥ H = {3, 7, 11}) ∧
    (∃ u1 u2 u4 u7 u8 u11 u13 u14 : (ZMod 15)ˣ,
      (u1 : ZMod 15) = 1 ∧ (u2 : ZMod 15) = 2 ∧ (u4 : ZMod 15) = 4 ∧ (u7 : ZMod 15) = 7 ∧
      (u8 : ZMod 15) = 8 ∧ (u11 : ZMod 15) = 11 ∧ (u13 : ZMod 15) = 13 ∧ (u14 : ZMod 15) = 14 ∧
      (∀ v : (ZMod 15)ˣ, v ∈ ({u1, u2, u4, u7, u8, u11, u13, u14} : Set (ZMod 15)ˣ)) ∧
      ∃ H : Subgroup (ZMod 15)ˣ, (H : Set (ZMod 15)ˣ) = {u1, u4} ∧
        (∀ a : (ZMod 15)ˣ, a • (H : Set (ZMod 15)ˣ) = {u1, u4} ∨ a • (H : Set (ZMod 15)ˣ) = {u2, u8} ∨
          a • (H : Set (ZMod 15)ˣ) = {u7, u13} ∨ a • (H : Set (ZMod 15)ˣ) = {u11, u14}) ∧
        u1 • (H : Set (ZMod 15)ˣ) = {u1, u4} ∧ u2 • (H : Set (ZMod 15)ˣ) = {u2, u8} ∧
        u7 • (H : Set (ZMod 15)ˣ) = {u7, u13} ∧ u11 • (H : Set (ZMod 15)ˣ) = {u11, u14} ∧
        ¬ Subgroup.IsComplement ({u1, u2, u4, u8} : Set (ZMod 15)ˣ) (H : Set (ZMod 15)ˣ)) := by
  constructor
  · intro H
    have hH : H = (({0, 4, 8} : Finset (ZMod 12)) : Set (ZMod 12)) := by
      let K : AddSubgroup (ZMod 12) :=
        { carrier := {g | g ∈ ({0, 4, 8} : Finset (ZMod 12))}
          zero_mem' := by change (0 : ZMod 12) ∈ ({0, 4, 8} : Finset (ZMod 12)); decide
          add_mem' := by
            intro a b ha hb
            have : ∀ a ∈ ({0, 4, 8} : Finset (ZMod 12)), ∀ b ∈ ({0, 4, 8} : Finset (ZMod 12)),
              a + b ∈ ({0, 4, 8} : Finset (ZMod 12)) := by decide
            exact this a ha b hb
          neg_mem' := by
            intro a ha
            have : ∀ a ∈ ({0, 4, 8} : Finset (ZMod 12)), -a ∈ ({0, 4, 8} : Finset (ZMod 12)) := by
              decide
            exact this a ha }
      have e : AddSubgroup.zmultiples (8 : ZMod 12) = K := by
        apply le_antisymm
        · rw [AddSubgroup.zmultiples_le]
          change (8 : ZMod 12) ∈ ({0, 4, 8} : Finset (ZMod 12)); decide
        · intro g hg
          change g ∈ ({0, 4, 8} : Finset (ZMod 12)) at hg
          have : ∀ g ∈ ({0, 4, 8} : Finset (ZMod 12)), ∃ k : Fin 3, g = k.val • (8 : ZMod 12) := by
            decide
          obtain ⟨k, rfl⟩ := this g hg
          exact AddSubgroup.nsmul_mem_zmultiples _ _
      simp only [H, e]; rfl
    have h3 : ∀ a : ZMod 12, a +ᵥ H = ((a +ᵥ ({0, 4, 8} : Finset (ZMod 12)) : Finset _) : Set (ZMod 12)) := by
      intro a; rw [hH, Finset.coe_vadd_finset]
    have c : ∀ (a b c : ZMod 12), ({a, b, c} : Set (ZMod 12)) = (({a, b, c} : Finset (ZMod 12)) : Set _) := by
      intros; simp
    refine ⟨by rw [hH, c], fun a => ?_, ?_, ?_, ?_, ?_⟩
    · have : ∀ a : ZMod 12, a +ᵥ ({0, 4, 8} : Finset (ZMod 12)) = {0, 4, 8} ∨
          a +ᵥ ({0, 4, 8} : Finset (ZMod 12)) = {1, 5, 9} ∨
          a +ᵥ ({0, 4, 8} : Finset (ZMod 12)) = {2, 6, 10} ∨
          a +ᵥ ({0, 4, 8} : Finset (ZMod 12)) = {3, 7, 11} := by decide
      simp only [h3, c, Finset.coe_inj]; exact this a
    all_goals rw [h3, c, Finset.coe_inj]; decide
  · refine ⟨1, ⟨2, 8, by decide, by decide⟩, ⟨4, 4, by decide, by decide⟩,
      ⟨7, 13, by decide, by decide⟩, ⟨8, 2, by decide, by decide⟩, ⟨11, 11, by decide, by decide⟩,
      ⟨13, 7, by decide, by decide⟩, ⟨14, 14, by decide, by decide⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      revert v; decide
    · let u4 : (ZMod 15)ˣ := ⟨4, 4, by decide, by decide⟩
      have h4 : u4 * u4 = 1 := by decide
      refine ⟨Subgroup.zpowers u4, ?_⟩
      have hH := coe_zpowers_invol u4 h4
      have h3 : ∀ a : (ZMod 15)ˣ, a • (Subgroup.zpowers u4 : Set (ZMod 15)ˣ) =
          ((a • ({1, u4} : Finset (ZMod 15)ˣ) : Finset _) : Set (ZMod 15)ˣ) := by
        intro a; rw [hH, Finset.coe_smul_finset]
      simp only [h3, ← Finset.coe_pair, Finset.coe_inj]
      refine ⟨by rw [hH], ?_, by decide, by decide, by decide, by decide, ?_⟩
      · decide
      · intro hc
        have := hc.1 (a₁ := (⟨1, by simp⟩, ⟨u4, Subgroup.mem_zpowers _⟩))
          (a₂ := (⟨u4, by simp [u4]⟩, ⟨1, one_mem _⟩)) (by simp [u4])
        have := congrArg (fun p => (p.1 : (ZMod 15)ˣ)) this
        revert this; simp only [u4]; decide

/-! ### cosets 02 -/

/-- x.grp.cosets.cosets.02.solution -/
theorem cosets02 :
    let H : Set (Perm (Fin 3)) := Subgroup.zpowers (swap (0 : Fin 3) 1);
    let K : Set (Perm (Fin 3)) := Subgroup.zpowers (swap (0 : Fin 3) 2);
    let t12 : Perm (Fin 3) := swap 0 1;
    let t13 : Perm (Fin 3) := swap 0 2;
    let t23 : Perm (Fin 3) := swap 1 2;
    let c123 : Perm (Fin 3) := swap 0 1 * swap 1 2;
    let c132 : Perm (Fin 3) := swap 0 2 * swap 2 1;
    H = {1, t12} ∧ K = {1, t13} ∧
    K * H = {1, t12, t13, c123} ∧
    K * H = H ∪ t13 • H ∧ Disjoint H (t13 • H) ∧
    {S : Set (Perm (Fin 3)) | ∃ a ∈ K * H, S = a • H} = {H, t13 • H} ∧
    Nat.card {S : Set (Perm (Fin 3)) | ∃ a ∈ K * H, S = a • H} = 2 ∧
    Nat.card (K * H : Set (Perm (Fin 3))) = 2 * Nat.card H ∧ Nat.card H = 2 ∧
    (¬ ∃ L : Subgroup (Perm (Fin 3)), (L : Set (Perm (Fin 3))) = K * H) ∧
    t12 * t13 = c132 ∧ c132 ∉ K * H ∧
    H * K = {1, t12, t13, c132} ∧ Nat.card (H * K : Set (Perm (Fin 3))) = 4 ∧
    (¬ ∃ A : Set (Perm (Fin 3)), H * K = ⋃ a ∈ A, a • H) ∧
    {S : Set (Perm (Fin 3)) | ∃ a : Perm (Fin 3), S = a • H ∧ (S ∩ (H * K)).Nonempty}
      = {H, t13 • H, c132 • H} ∧
    c132 • H = {c132, t23} ∧
    Nat.card {S : Set (Perm (Fin 3)) |
      ∃ a : Perm (Fin 3), S = a • H ∧ (S ∩ (H * K)).Nonempty} = 3 ∧
    H * K = H ∪ MulOpposite.op t13 • H := by
  intro H K t12 t13 t23 c123 c132
  have hH : H = (({1, t12} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) :=
    coe_zpowers_invol _ (swap_mul_self _ _)
  have hK : K = (({1, t13} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) :=
    coe_zpowers_invol _ (swap_mul_self _ _)
  set F : Finset (Perm (Fin 3)) := {1, t12} with hF
  set E : Finset (Perm (Fin 3)) := {1, t13} with hE
  have hs : ∀ a : Perm (Fin 3), a • H = ((a • F : Finset _) : Set (Perm (Fin 3))) := by
    intro a; rw [hH, Finset.coe_smul_finset]
  have hKH : K * H = ((E * F : Finset _) : Set (Perm (Fin 3))) := by rw [hH, hK, Finset.coe_mul]
  have hHK : H * K = ((F * E : Finset _) : Set (Perm (Fin 3))) := by rw [hH, hK, Finset.coe_mul]
  have hu : K * H = H ∪ t13 • H := by
    rw [hKH, hs, hH, ← Finset.coe_union, Finset.coe_inj]; decide
  have hd : Disjoint H (t13 • H) := by
    rw [hs, hH, Finset.disjoint_coe]; decide
  have hmem : ∀ a ∈ E * F, a • F = F ∨ a • F = t13 • F := by decide
  have hset : {S : Set (Perm (Fin 3)) | ∃ a ∈ K * H, S = a • H} = {H, t13 • H} := by
    ext S
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [hKH] at ha
      rcases hmem a ha with h | h
      · left; rw [hs, h, hH]
      · right; rw [Set.mem_singleton_iff, hs, h, ← hs]
    · rintro (rfl | rfl)
      · refine ⟨1, ?_, (one_smul _ _).symm⟩
        rw [hKH, Finset.mem_coe]; decide
      · refine ⟨t13, ?_, rfl⟩
        rw [hKH, Finset.mem_coe]; decide
  have hne : H ≠ t13 • H := by
    rw [hs, hH, Ne, Finset.coe_inj]; decide
  have cardH : Nat.card H = 2 := by
    rw [hH]; exact (Nat.card_eq_finsetCard _).trans (by decide)
  have hthree : {S : Set (Perm (Fin 3)) | ∃ a : Perm (Fin 3), S = a • H ∧ (S ∩ (H * K)).Nonempty}
      = {H, t13 • H, c132 • H} := by
    have hmeet : ∀ a : Perm (Fin 3), (a • F ∩ (F * E)).Nonempty →
        a • F = F ∨ a • F = t13 • F ∨ a • F = c132 • F := by decide
    have ne' : ∀ b : Perm (Fin 3), (b • F ∩ (F * E)).Nonempty →
        ((b • H) ∩ (H * K)).Nonempty := by
      intro b h
      rw [hs, hHK, ← Finset.coe_inter, Finset.coe_nonempty]; exact h
    ext S
    constructor
    · rintro ⟨a, rfl, h⟩
      rw [hs, hHK, ← Finset.coe_inter, Finset.coe_nonempty] at h
      rcases hmeet a h with h | h | h
      · left; rw [hs, h, hH]
      · right; left; rw [hs, h, ← hs]
      · right; right; rw [Set.mem_singleton_iff, hs, h, ← hs]
    · rintro (rfl | rfl | rfl)
      · refine ⟨1, (one_smul _ _).symm, ?_⟩
        have := ne' 1 (by decide)
        rwa [one_smul] at this
      · exact ⟨t13, rfl, ne' _ (by decide)⟩
      · exact ⟨c132, rfl, ne' _ (by decide)⟩
  have hne2 : H ≠ c132 • H := by rw [hs, hH, Ne, Finset.coe_inj]; decide
  have hne3 : t13 • H ≠ c132 • H := by rw [hs, hs, Ne, Finset.coe_inj]; decide
  refine ⟨by rw [hH, hF]; simp, by rw [hK, hE]; simp, ?_, hu, hd, hset, ?_, ?_, cardH, ?_,
    by decide, ?_, ?_, ?_, ?_, hthree, ?_, ?_, ?_⟩
  · have : ({1, t12, t13, c123} : Set (Perm (Fin 3))) =
        (({1, t12, t13, c123} : Finset (Perm (Fin 3))) : Set _) := by simp
    rw [hKH, this, Finset.coe_inj]; decide
  · rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hne]
  · rw [cardH, hKH]; exact (Nat.card_eq_finsetCard _).trans (by decide)
  · rintro ⟨L, hL⟩
    have ha : t12 ∈ L := by rw [← SetLike.mem_coe, hL, hKH, Finset.mem_coe]; decide
    have hb : t13 ∈ L := by rw [← SetLike.mem_coe, hL, hKH, Finset.mem_coe]; decide
    have := mul_mem ha hb
    rw [← SetLike.mem_coe, hL, hKH, Finset.mem_coe] at this
    revert this; decide
  · rw [hKH, Finset.mem_coe]; decide
  · have : ({1, t12, t13, c132} : Set (Perm (Fin 3))) =
        (({1, t12, t13, c132} : Finset (Perm (Fin 3))) : Set _) := by simp
    rw [hHK, this, Finset.coe_inj]; decide
  · rw [hHK]; exact (Nat.card_eq_finsetCard _).trans (by decide)
  · rintro ⟨A, hA⟩
    have h1 : t13 ∈ H * K := by rw [hHK, Finset.mem_coe]; decide
    rw [hA] at h1
    simp only [Set.mem_iUnion] at h1
    obtain ⟨a, ha, h⟩ := h1
    have sub : a • H ⊆ H * K := by
      rw [hA]; exact Set.subset_biUnion_of_mem (u := fun a => a • H) ha
    rw [hs, Finset.mem_coe] at h
    rw [hs, hHK, Finset.coe_subset] at sub
    have : ∀ a : Perm (Fin 3), t13 ∈ a • F → ¬ a • F ⊆ F * E := by decide
    exact this a h sub
  · rw [hs, ← Finset.coe_pair, Finset.coe_inj]; decide
  · rw [hthree, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem, Set.ncard_pair hne3]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hne, hne2⟩
  · have : MulOpposite.op t13 • H = ((F.image (· * t13) : Finset _) : Set (Perm (Fin 3))) := by
      rw [hH, Finset.coe_image]; rfl
    rw [hHK, this, hH, ← Finset.coe_union, Finset.coe_inj]; decide

/-! ### cosets 04 -/

/-- x.grp.cosets.cosets.04.solution -/
theorem cosets04 (G : Type u) [Group G] (H : Subgroup G) (a : G) :
    (∀ h ∈ H, (1 : G) = a * h → a = h⁻¹ ∧ h⁻¹ ∈ H) ∧
    (a ∈ H → a • (H : Set G) = H) ∧
    ((∃ L : Subgroup G, (L : Set G) = a • (H : Set G)) ↔ a ∈ H) ∧
    (∀ L : Subgroup G, (L : Set G) = a • (H : Set G) → L = H) := by
  have step : ∀ h ∈ H, (1 : G) = a * h → a = h⁻¹ ∧ h⁻¹ ∈ H := fun h hh e =>
    ⟨eq_inv_of_mul_eq_one_left e.symm, inv_mem hh⟩
  have conv : a ∈ H → a • (H : Set G) = H := fun ha => leftCoset_mem_leftCoset H ha
  have mem : ∀ L : Subgroup G, (L : Set G) = a • (H : Set G) → a ∈ H := by
    intro L hL
    have : (1 : G) ∈ a • (H : Set G) := by rw [← hL]; exact one_mem L
    obtain ⟨h, hh, e⟩ := this
    obtain ⟨e1, e2⟩ := step h hh e.symm
    rw [e1]; exact e2
  refine ⟨step, conv, ⟨fun ⟨L, hL⟩ => mem L hL, fun ha => ⟨H, (conv ha).symm⟩⟩, ?_⟩
  intro L hL
  exact SetLike.coe_injective (hL.trans (conv (mem L hL)))

/-! ### cosets 05 -/

/-- x.grp.cosets.cosets.05.solution -/
theorem cosets05 :
    let S : Set (Perm (Fin 3)) := {swap 0 1, swap 0 2};
    let c123 : Perm (Fin 3) := swap 0 1 * swap 1 2;
    let c132 : Perm (Fin 3) := swap 0 2 * swap 2 1;
    (fun s => s ^ 2) '' S = {1} ∧
    S * S = {1, c123, c132} ∧
    S * S = (alternatingGroup (Fin 3) : Set (Perm (Fin 3))) ∧
    S * S = (Subgroup.zpowers c123 : Set (Perm (Fin 3))) ∧
    S * S * S = {swap 0 1, swap 0 2, swap 1 2} ∧
    (fun s => s ^ 3) '' S = S ∧
    (fun s => s ^ 2) '' S ⊂ S * S ∧
    (fun s => s ^ 3) '' S ⊂ S * S * S := by
  intro S c123 c132
  have hS : S = (({swap 0 1, swap 0 2} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) := by
    simp [S]
  have h1 : (fun s => s ^ 2) '' S = (({1} : Finset (Perm (Fin 3))) : Set _) := by
    rw [hS, ← Finset.coe_image, Finset.coe_inj]; decide
  have h2 : S * S = (({1, c123, c132} : Finset (Perm (Fin 3))) : Set _) := by
    rw [hS, ← Finset.coe_mul, Finset.coe_inj]; decide
  have h3 : S * S * S = (({swap 0 1, swap 0 2, swap 1 2} : Finset (Perm (Fin 3))) : Set _) := by
    rw [h2, hS, ← Finset.coe_mul, Finset.coe_inj]; decide
  have h4 : (fun s => s ^ 3) '' S = S := by
    rw [hS, ← Finset.coe_image, Finset.coe_inj]; decide
  refine ⟨by rw [h1]; simp, by rw [h2]; simp, ?_, ?_, by rw [h3]; simp, h4, ?_, ?_⟩
  · ext g
    rw [h2, Finset.mem_coe, SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
    revert g; decide
  · have : c123 * c123 = c132 := by decide
    rw [h2, coe_zpowers_three c123 (by decide), this]
  · rw [h1, h2, Finset.coe_ssubset]; decide
  · rw [h4, h3, hS, Finset.coe_ssubset]; decide

/-! ### cosets 06 -/

open QuaternionGroup in
/-- x.grp.cosets.cosets.06.solution (a) -/
lemma cosets06a :
    let i : QuaternionGroup 2 := a 1;
    let j : QuaternionGroup 2 := xa 0;
    let k : QuaternionGroup 2 := xa 3;
    let m : QuaternionGroup 2 := a 2;
    i * i = m ∧ j * j = m ∧ k * k = m ∧ m * m = 1 ∧ m ≠ 1 ∧ i * j = k ∧ j * k = i ∧ k * i = j ∧
    j * i = m * k ∧ k * j = m * i ∧ i * k = m * j ∧
    (∀ g : QuaternionGroup 2, g ∈ ({1, i, j, k, m, m * i, m * j, m * k} : Set (QuaternionGroup 2))) ∧
    (Subgroup.zpowers i : Set (QuaternionGroup 2)) = {1, i, m, m * i} ∧
    (∀ g : QuaternionGroup 2,
      g • (Subgroup.zpowers i : Set (QuaternionGroup 2)) = {1, i, m, m * i} ∨
      g • (Subgroup.zpowers i : Set (QuaternionGroup 2)) = {j, m * j, k, m * k}) ∧
    (∀ g : QuaternionGroup 2,
      MulOpposite.op g • (Subgroup.zpowers i : Set (QuaternionGroup 2)) = {1, i, m, m * i} ∨
      MulOpposite.op g • (Subgroup.zpowers i : Set (QuaternionGroup 2)) = {j, m * j, k, m * k}) ∧
    j • (Subgroup.zpowers i : Set (QuaternionGroup 2)) = {j, m * j, k, m * k} ∧
    MulOpposite.op j • (Subgroup.zpowers i : Set (QuaternionGroup 2)) = {j, m * j, k, m * k} := by
  intro i j k m
  set F : Finset (QuaternionGroup 2) := {1, i, m, m * i} with hF
  set E : Finset (QuaternionGroup 2) := {j, m * j, k, m * k} with hE
  have hH : (Subgroup.zpowers i : Set (QuaternionGroup 2)) = (F : Set (QuaternionGroup 2)) := by
    let K : Subgroup (QuaternionGroup 2) :=
      { carrier := {g | g ∈ F}
        one_mem' := by change (1 : QuaternionGroup 2) ∈ F; decide
        mul_mem' := by
          intro x y hx hy
          have : ∀ x ∈ F, ∀ y ∈ F, x * y ∈ F := by decide
          exact this x hx y hy
        inv_mem' := by
          intro x hx
          have : ∀ x ∈ F, x⁻¹ ∈ F := by decide
          exact this x hx }
    have e : Subgroup.zpowers i = K := by
      apply le_antisymm
      · rw [Subgroup.zpowers_le]; change i ∈ F; decide
      · intro g hg
        change g ∈ F at hg
        have : ∀ g ∈ F, ∃ n : Fin 4, g = i ^ n.val := by decide
        obtain ⟨n, rfl⟩ := this g hg
        exact Subgroup.npow_mem_zpowers _ _
    rw [e]; rfl
  have hl : ∀ g : QuaternionGroup 2, g • (Subgroup.zpowers i : Set (QuaternionGroup 2)) =
      ((g • F : Finset _) : Set (QuaternionGroup 2)) := by
    intro g; rw [hH, Finset.coe_smul_finset]
  have hr : ∀ g : QuaternionGroup 2, MulOpposite.op g • (Subgroup.zpowers i : Set (QuaternionGroup 2)) =
      ((F.image (· * g) : Finset _) : Set (QuaternionGroup 2)) := by
    intro g; rw [hH, Finset.coe_image]; rfl
  have cF : ({1, i, m, m * i} : Set (QuaternionGroup 2)) = (F : Set _) := by simp [hF]
  have cE : ({j, m * j, k, m * k} : Set (QuaternionGroup 2)) = (E : Set _) := by simp [hE]
  have a1 : ∀ g : QuaternionGroup 2, g • F = F ∨ g • F = E := by decide
  have a2 : ∀ g : QuaternionGroup 2, F.image (· * g) = F ∨ F.image (· * g) = E := by decide
  have a3 : j • F = E := by decide
  have a4 : F.image (· * j) = E := by decide
  have a5 : ∀ g : QuaternionGroup 2,
      g ∈ ({1, i, j, k, m, m * i, m * j, m * k} : Finset (QuaternionGroup 2)) := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, fun g => by simpa using a5 g, by rw [hH, cF], ?_, ?_, ?_, ?_⟩
  · intro g; simp only [hl, cF, cE, Finset.coe_inj]; exact a1 g
  · intro g; simp only [hr, cF, cE, Finset.coe_inj]; exact a2 g
  · rw [hl, cE, a3]
  · rw [hr, cE, a4]

/-- x.grp.cosets.cosets.06.solution (b) -/
lemma cosets06b :
    let c : Perm (Fin 4) := swap 0 1 * swap 1 2;
    let H : Set (Perm (Fin 4)) := Subgroup.zpowers c;
    let x : Perm (Fin 4) := swap 0 1 * swap 2 3;
    let y : Perm (Fin 4) := swap 0 2 * swap 1 3;
    let z : Perm (Fin 4) := swap 0 3 * swap 1 2;
    let p (a b d : Fin 4) : Perm (Fin 4) := swap a b * swap b d;
    let A : Set (Perm (Fin 4)) := alternatingGroup (Fin 4);
    let V : Finset (Perm (Fin 4)) := {1, x, y, z};
    c ∈ A ∧
    H = {1, p 0 1 2, p 0 2 1} ∧
    x • H = {x, p 1 3 2, p 0 3 2} ∧
    y • H = {y, p 0 3 1, p 1 2 3} ∧
    z • H = {z, p 0 2 3, p 0 1 3} ∧
    MulOpposite.op x • H = {x, p 0 2 3, p 1 2 3} ∧
    MulOpposite.op y • H = {y, p 0 1 3, p 1 3 2} ∧
    MulOpposite.op z • H = {z, p 0 3 1, p 0 3 2} ∧
    (∀ g ∈ A, g • H = H ∨ g • H = x • H ∨ g • H = y • H ∨ g • H = z • H) ∧
    (∀ g ∈ A, MulOpposite.op g • H = H ∨ MulOpposite.op g • H = MulOpposite.op x • H ∨
      MulOpposite.op g • H = MulOpposite.op y • H ∨ MulOpposite.op g • H = MulOpposite.op z • H) ∧
    (∀ g ∈ A, ((∃ k ∈ A, g • H = MulOpposite.op k • H) ↔ g • H = H)) ∧
    (∃ k ∈ A, H = MulOpposite.op k • H) ∧
    (V : Set (Perm (Fin 4))) ⊆ A ∧
    (∀ g ∈ A, ∃! v, v ∈ V ∧ v ∈ g • H) ∧
    (∀ g ∈ A, ∃! v, v ∈ V ∧ v ∈ MulOpposite.op g • H) := by
  intro c H x y z p A V
  set F : Finset (Perm (Fin 4)) := {1, c, c * c} with hF
  have hH : H = (F : Set (Perm (Fin 4))) := coe_zpowers_three c (by decide)
  have hl : ∀ g : Perm (Fin 4), g • H = ((g • F : Finset _) : Set (Perm (Fin 4))) := by
    intro g; rw [hH, Finset.coe_smul_finset]
  have hr : ∀ g : Perm (Fin 4), MulOpposite.op g • H =
      ((F.image (· * g) : Finset _) : Set (Perm (Fin 4))) := by
    intro g; rw [hH, Finset.coe_image]; rfl
  have c3 : ∀ a b d : Perm (Fin 4), ({a, b, d} : Set (Perm (Fin 4))) =
      (({a, b, d} : Finset (Perm (Fin 4))) : Set _) := by intros; simp
  have hA : ∀ g : Perm (Fin 4), g ∈ A ↔ Perm.sign g = 1 := fun g => Perm.mem_alternatingGroup
  have a1 : ∀ g : Perm (Fin 4), Perm.sign g = 1 →
      g • F = F ∨ g • F = x • F ∨ g • F = y • F ∨ g • F = z • F := by decide +kernel
  have a2 : ∀ g : Perm (Fin 4), Perm.sign g = 1 →
      F.image (· * g) = F ∨ F.image (· * g) = F.image (· * x) ∨
      F.image (· * g) = F.image (· * y) ∨ F.image (· * g) = F.image (· * z) := by decide +kernel
  have a3 : ∀ g : Perm (Fin 4), Perm.sign g = 1 → ∀ k : Perm (Fin 4), Perm.sign k = 1 →
      g • F = F.image (· * k) → g • F = F := by decide +kernel
  have a4 : ∀ g : Perm (Fin 4), Perm.sign g = 1 →
      (V.filter (· ∈ g • F)).card = 1 ∧ (V.filter (· ∈ F.image (· * g))).card = 1 := by
    decide +kernel
  have uniq : ∀ (T : Finset (Perm (Fin 4))), (V.filter (· ∈ T)).card = 1 →
      ∃! v, v ∈ V ∧ v ∈ T := by
    intro T h
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h
    refine ⟨v, ?_, fun w hw => ?_⟩
    · have : v ∈ V.filter (· ∈ T) := by rw [hv]; exact Finset.mem_singleton_self _
      exact Finset.mem_filter.1 this
    · have : w ∈ V.filter (· ∈ T) := Finset.mem_filter.2 hw
      rwa [hv, Finset.mem_singleton] at this
  refine ⟨(hA _).2 (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hH, c3, Finset.coe_inj]; decide
  · rw [hl, c3, Finset.coe_inj]; decide
  · rw [hl, c3, Finset.coe_inj]; decide
  · rw [hl, c3, Finset.coe_inj]; decide
  · rw [hr, c3, Finset.coe_inj]; decide
  · rw [hr, c3, Finset.coe_inj]; decide
  · rw [hr, c3, Finset.coe_inj]; decide
  · intro g hg
    rw [hl g, hl x, hl y, hl z, hH]; simp only [Finset.coe_inj]; exact a1 g ((hA g).1 hg)
  · intro g hg
    rw [hr g, hr x, hr y, hr z, hH]; simp only [Finset.coe_inj]; exact a2 g ((hA g).1 hg)
  · intro g hg
    constructor
    · rintro ⟨k, hk, e⟩
      rw [hl, hr, Finset.coe_inj] at e
      rw [hl, a3 g ((hA g).1 hg) k ((hA k).1 hk) e, hH]
    · intro e
      refine ⟨1, one_mem (alternatingGroup (Fin 4)), ?_⟩
      rw [e]; simp
  · exact ⟨1, one_mem (alternatingGroup (Fin 4)), by simp⟩
  · intro v hv
    rw [hA]
    have : ∀ v ∈ V, Perm.sign v = 1 := by decide
    exact this v hv
  · intro g hg
    simp only [hl, Finset.mem_coe]
    exact uniq _ (a4 g ((hA g).1 hg)).1
  · intro g hg
    simp only [hr, Finset.mem_coe]
    exact uniq _ (a4 g ((hA g).1 hg)).2

/-- x.grp.cosets.cosets.06.solution -/
theorem cosets06 :
    type_of% cosets06a ∧ type_of% cosets06b :=
  ⟨cosets06a, cosets06b⟩

end Arche.Lessons.Sol.L1.B36
