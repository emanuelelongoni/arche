import Mathlib

/-!
Certificates for witnesses on cosets and solutions on the centre and centralisers.
-/

namespace Arche.Lessons.Sol.L1.B34

universe u

open Equiv Subgroup
open scoped Pointwise

/-- grp.cosets.false-tower-without-containment.witness -/
theorem towerWithoutContainment :
    (let H : Subgroup (Perm (Fin 3)) := zpowers (swap 0 1);
     let K : Subgroup (Perm (Fin 3)) := zpowers (swap 0 2);
     H ⊓ K = ⊥ ∧ K.index = 3 ∧ H.index = 3 ∧ K.relIndex H = 2 ∧ H.index * K.relIndex H = 6 ∧
       (H ⊓ K).index = 6 ∧ H.relIndex K = 2 ∧ K.index ≠ H.index * K.relIndex H) ∧
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), K.index = H.index * K.relIndex H) ∧
    (∀ (G : Type u) [Group G] (H K : Subgroup G),
       H.index * K.relIndex H = (H ⊓ K).index ∧
       (H ⊓ K).index = K.index * H.relIndex K ∧
       ((H ⊓ K).index ≠ 0 →
         (K.index = H.index * K.relIndex H ↔ H.relIndex K = 1)) ∧
       (H.relIndex K = 1 ↔ K = H ⊓ K) ∧ (K = H ⊓ K ↔ K ≤ H)) := by
  have gen : ∀ (G : Type u) [Group G] (H K : Subgroup G),
       H.index * K.relIndex H = (H ⊓ K).index ∧
       (H ⊓ K).index = K.index * H.relIndex K ∧
       ((H ⊓ K).index ≠ 0 →
         (K.index = H.index * K.relIndex H ↔ H.relIndex K = 1)) ∧
       (H.relIndex K = 1 ↔ K = H ⊓ K) ∧ (K = H ⊓ K ↔ K ≤ H) := by
    intro G _ H K
    have h1 : H.index * K.relIndex H = (H ⊓ K).index := by
      have h := relIndex_mul_index (H := H ⊓ K) (K := H) inf_le_left
      rw [inf_relIndex_left] at h
      rw [mul_comm]; exact h
    have h2 : (H ⊓ K).index = K.index * H.relIndex K := by
      have h := relIndex_mul_index (H := H ⊓ K) (K := K) inf_le_right
      rw [inf_relIndex_right] at h
      rw [mul_comm]; exact h.symm
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · intro h0
      rw [h1, h2]
      rw [h2] at h0
      have hK : K.index ≠ 0 := left_ne_zero_of_mul h0
      constructor
      · intro h
        exact mul_left_cancel₀ hK (by rw [mul_one]; exact h.symm)
      · intro h; rw [h, mul_one]
    · rw [relIndex_eq_one]
      exact ⟨fun h => (inf_eq_right.mpr h).symm, fun h => inf_eq_right.mp h.symm⟩
    · exact ⟨fun h => inf_eq_right.mp h.symm, fun h => (inf_eq_right.mpr h).symm⟩
  have wit : (let H : Subgroup (Perm (Fin 3)) := zpowers (swap 0 1);
     let K : Subgroup (Perm (Fin 3)) := zpowers (swap 0 2);
     H ⊓ K = ⊥ ∧ K.index = 3 ∧ H.index = 3 ∧ K.relIndex H = 2 ∧ H.index * K.relIndex H = 6 ∧
       (H ⊓ K).index = 6 ∧ H.relIndex K = 2 ∧ K.index ≠ H.index * K.relIndex H) := by
    intro H K
    have mem : ∀ (t x : Perm (Fin 3)), t * t = 1 → x ∈ zpowers t → x = 1 ∨ x = t := by
      intro t x ht hx
      have : zpowers t ≤ (⟨⟨⟨{y | y = 1 ∨ y = t}, by
          rintro a b (rfl | rfl) (rfl | rfl) <;> simp [ht]⟩, Or.inl rfl⟩, by
          rintro a (rfl | rfl)
          · simp
          · right; exact inv_eq_of_mul_eq_one_right ht⟩ : Subgroup (Perm (Fin 3))) := by
        rw [zpowers_le]; exact Or.inr rfl
      exact this hx
    have hbot : H ⊓ K = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [mem_bot]
      rcases mem _ x (swap_mul_self 0 1) hx.1 with h | h
      · exact h
      rcases mem _ x (swap_mul_self 0 2) hx.2 with h' | h'
      · exact h'
      exact absurd (h.symm.trans h') (by decide)
    have hcard : ∀ i j : Fin 3, i ≠ j → Nat.card (zpowers (swap i j)) = 2 := by
      intro i j hij
      rw [Nat.card_zpowers]
      exact (Perm.IsSwap.orderOf ⟨i, j, hij, rfl⟩)
    have hG : Nat.card (Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hidx : ∀ i j : Fin 3, i ≠ j → (zpowers (swap i j)).index = 3 := by
      intro i j hij
      have h := card_mul_index (zpowers (swap i j))
      rw [hcard i j hij, hG] at h
      omega
    have hH : H.index = 3 := hidx 0 1 (by decide)
    have hK : K.index = 3 := hidx 0 2 (by decide)
    have hr1 : K.relIndex H = 2 := by
      rw [← inf_relIndex_right, inf_comm, hbot, relIndex_bot_left]
      exact hcard 0 1 (by decide)
    have hr2 : H.relIndex K = 2 := by
      rw [← inf_relIndex_right, hbot, relIndex_bot_left]
      exact hcard 0 2 (by decide)
    have hHK : (H ⊓ K).index = 6 := by rw [hbot, index_bot, hG]
    exact ⟨hbot, hK, hH, hr1, by rw [hH, hr1], hHK, hr2, by rw [hK, hH, hr1]; decide⟩
  refine ⟨wit, ?_, gen⟩
  intro h
  exact wit.2.2.2.2.2.2.2 (h (Perm (Fin 3)) _ _)

/-- grp.cosets.false-translates-of-a-submonoid-partition.witness -/
theorem translatesOfSubmonoid :
    (let S : Set ℤ := {n | 0 ≤ n};
     (0 : ℤ) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ (1 : ℤ) +ᵥ S ⊂ S ∧
       ¬ Disjoint ((1 : ℤ) +ᵥ S) S ∧ (1 : ℤ) +ᵥ S ≠ S ∧
       (∀ a b : ℤ, b - a ∈ S ↔ a ≤ b) ∧
       (∀ a : ℤ, a - a ∈ S) ∧ (∀ a b c : ℤ, b - a ∈ S → c - b ∈ S → c - a ∈ S) ∧
       ¬ (∀ a b : ℤ, b - a ∈ S → a - b ∈ S) ∧
       (∀ a b : ℤ, a +ᵥ S ⊆ b +ᵥ S ∨ b +ᵥ S ⊆ a +ᵥ S)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (S : Set G), 1 ∈ S → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
       ∀ x y : G, x • S = y • S ∨ Disjoint (x • S) (y • S)) := by
  constructor
  · intro S
    have hv : ∀ a x : ℤ, x ∈ a +ᵥ S ↔ a ≤ x := by
      intro a x
      rw [Set.mem_vadd_set_iff_neg_vadd_mem]
      simp [S]
    have hsub : (1 : ℤ) +ᵥ S ⊆ S := by
      intro x hx
      rw [hv] at hx
      show 0 ≤ x
      omega
    have h0 : (0 : ℤ) ∈ S := le_refl (0 : ℤ)
    have h0' : (0 : ℤ) ∉ (1 : ℤ) +ᵥ S := by rw [hv]; omega
    have hne : (1 : ℤ) +ᵥ S ≠ S := fun h => h0' (by rw [h]; exact h0)
    refine ⟨h0, fun a ha b hb => add_nonneg (a := a) (b := b) ha hb,
      ⟨hsub, fun h => h0' (h h0)⟩, ?_, hne, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Set.not_disjoint_iff]
      have h1 : (1 : ℤ) ∈ (1 : ℤ) +ᵥ S := by rw [hv]
      exact ⟨1, h1, hsub h1⟩
    · intro a b; show 0 ≤ b - a ↔ a ≤ b; omega
    · intro a; show 0 ≤ a - a; omega
    · intro a b c h1 h2
      change 0 ≤ b - a at h1
      change 0 ≤ c - b at h2
      show 0 ≤ c - a
      omega
    · intro h
      have := h 0 1 (show (0:ℤ) ≤ 1 - 0 by omega)
      change (0:ℤ) ≤ 0 - 1 at this
      omega
    · intro a b
      rcases le_total a b with h | h
      · right; intro x hx; rw [hv] at hx ⊢; omega
      · left; intro x hx; rw [hv] at hx ⊢; omega
  · intro G _ _ S h1 hmul x y
    let M : Submonoid G := ⟨⟨S, fun ha hb => hmul _ ha _ hb⟩, h1⟩
    have hinv : ∀ a ∈ S, a⁻¹ ∈ S := by
      intro a ha
      have : a⁻¹ ∈ Submonoid.powers a :=
        (mem_powers_iff_mem_zpowers).mpr (inv_mem (mem_zpowers a))
      obtain ⟨n, hn⟩ := this
      rw [← hn]
      exact pow_mem (show a ∈ M from ha) n
    by_cases hd : Disjoint (x • S) (y • S)
    · exact Or.inr hd
    left
    obtain ⟨z, ⟨a, ha, hax⟩, ⟨b, hb, hby⟩⟩ := Set.not_disjoint_iff.mp hd
    change x * a = z at hax
    change y * b = z at hby
    have key : ∀ (u v p q : G), p ∈ S → q ∈ S → u * p = v * q → u • S ⊆ v • S := by
      intro u v p q hp hq he w hw
      obtain ⟨s, hs, rfl⟩ := hw
      refine ⟨q * p⁻¹ * s, hmul _ (hmul _ hq _ (hinv _ hp)) _ hs, ?_⟩
      show v * (q * p⁻¹ * s) = u * s
      rw [show u = v * q * p⁻¹ by rw [← he]; group]
      group
    exact Set.Subset.antisymm (key x y a b ha hb (hax.trans hby.symm))
      (key y x b a hb ha (hby.trans hax.symm))

/-- grp.cosets.false-translates-of-any-subset-partition.witness -/
theorem translatesOfAnySubset :
    (let S : Set ℤ := {-1, 0, 1};
     (1 : ℤ) +ᵥ S = {0, 1, 2} ∧ ((1 : ℤ) +ᵥ S) ∩ S = {0, 1} ∧ (1 : ℤ) +ᵥ S ≠ S ∧
       ¬ Disjoint ((1 : ℤ) +ᵥ S) S ∧ S.Nonempty ∧ (0 : ℤ) ∈ S ∧ (∀ a ∈ S, -a ∈ S) ∧
       (1 : ℤ) ∈ S ∧ (1 : ℤ) + 1 = 2 ∧ (2 : ℤ) ∉ S ∧
       (∀ a : ℤ, a - a ∈ S) ∧ (∀ a b : ℤ, b - a ∈ S → a - b ∈ S) ∧
       (1 : ℤ) - 0 ∈ S ∧ (2 : ℤ) - 1 ∈ S ∧ (2 : ℤ) - 0 ∉ S ∧
       (∃ a b h k : ℤ, h ∈ S ∧ k ∈ S ∧ a + h = b + k ∧ k - h ∉ S)) ∧
    (∀ (G : Type*) [Group G] (S : Set G), 1 ∈ S →
       (∀ x y : G, x • S = y • S ∨ Disjoint (x • S) (y • S)) →
       ∃ H : Subgroup G, (H : Set G) = S) := by
  constructor
  · intro S
    have h1 : (1 : ℤ) +ᵥ S = {0, 1, 2} := by
      simp [S, ← Set.image_vadd, Set.image_insert_eq]
    have hmem : ∀ x : ℤ, x ∈ S ↔ x = -1 ∨ x = 0 ∨ x = 1 := fun x => by simp [S]
    have h2 : ((1 : ℤ) +ᵥ S) ∩ S = {0, 1} := by
      rw [h1]; ext x
      simp only [Set.mem_inter_iff, hmem, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    refine ⟨h1, h2, ?_, ?_, ⟨0, by simp [S]⟩, by simp [S], ?_, by simp [S], by norm_num,
      by simp [S], ?_, ?_, by simp [S], by simp [S], by simp [S], ?_⟩
    · intro h
      have : (2 : ℤ) ∈ (1 : ℤ) +ᵥ S := by rw [h1]; simp
      rw [h] at this
      simp [S] at this
    · rw [Set.not_disjoint_iff]
      have : (0 : ℤ) ∈ ((1 : ℤ) +ᵥ S) ∩ S := by rw [h2]; simp
      exact ⟨0, this.1, this.2⟩
    · intro a ha; rw [hmem] at ha ⊢; omega
    · intro a; rw [hmem]; omega
    · intro a b h; rw [hmem] at h ⊢; omega
    · refine ⟨0, -2, -1, 1, by simp [S], by simp [S], by norm_num, by simp [S]⟩
  · intro G _ S h1 hpart
    have key : ∀ s ∈ S, s • S = S := by
      intro s hs
      rcases hpart s 1 with h | h
      · rwa [one_smul] at h
      · rw [one_smul] at h
        exact absurd hs (Set.disjoint_left.mp h ⟨1, h1, mul_one s⟩)
    have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
      intro a ha b hb
      have : a * b ∈ a • S := ⟨b, hb, rfl⟩
      rwa [key a ha] at this
    have hinv : ∀ a ∈ S, a⁻¹ ∈ S := by
      intro a ha
      have : (1 : G) ∈ a • S := by rw [key a ha]; exact h1
      obtain ⟨t, ht, he⟩ := this
      change a * t = 1 at he
      rwa [inv_eq_of_mul_eq_one_right he]
    exact ⟨⟨⟨⟨S, fun ha hb => hmul _ ha _ hb⟩, h1⟩, fun ha => hinv _ ha⟩, rfl⟩

/-- grp.cosets.false-union-of-classes-is-normal-subgroup.witness -/
theorem unionOfClasses :
    (let S : Set (Multiplicative (ZMod 4)) := {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1};
     (∀ x : Multiplicative (ZMod 4), conjugatesOf x = {x}) ∧ (∀ x ∈ S, conjugatesOf x ⊆ S) ∧
       (1 : Multiplicative (ZMod 4)) ∈ S ∧ Nat.card S = 2 ∧
       Nat.card S ∣ Nat.card (Multiplicative (ZMod 4)) ∧
       (Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 2) ∧
       ¬ ∃ H : Subgroup (Multiplicative (ZMod 4)), (H : Set _) = S) ∧
    (let s : DihedralGroup 6 := DihedralGroup.sr 0;
     let r : DihedralGroup 6 := DihedralGroup.r 1;
     let T : Set (DihedralGroup 6) := {1, s, s * r ^ 2, s * r ^ 4};
     Nat.card (DihedralGroup 6) = 12 ∧ conjugatesOf s = {s, s * r ^ 2, s * r ^ 4} ∧
       (∀ g : DihedralGroup 6, (∃ j : ZMod 6, g = DihedralGroup.r j) ∨
          ∃ j : ZMod 6, g = DihedralGroup.sr j) ∧
       (∀ j : Fin 6, r ^ (j : ℕ) * s * (r ^ (j : ℕ))⁻¹ = r ^ (2 * (j : ℕ)) * s ∧
          r ^ (2 * (j : ℕ)) * s = s * (r ^ (2 * (j : ℕ)))⁻¹ ∧
          (r ^ (j : ℕ) * s) * s * (r ^ (j : ℕ) * s)⁻¹ = r ^ (j : ℕ) * s * (r ^ (j : ℕ))⁻¹) ∧
       (∀ x ∈ T, conjugatesOf x ⊆ T) ∧ (1 : DihedralGroup 6) ∈ T ∧ Nat.card T = 4 ∧
       Nat.card T ∣ Nat.card (DihedralGroup 6) ∧ s * (s * r ^ 2) = r ^ 2 ∧ r ^ 2 ∉ T ∧
       ¬ ∃ H : Subgroup (DihedralGroup 6), (H : Set _) = T) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (S : Set G), (∀ x ∈ S, conjugatesOf x ⊆ S) →
       (1 : G) ∈ S → Nat.card S ∣ Nat.card G → ∃ H : Subgroup G, H.Normal ∧ (H : Set G) = S) := by
  have p1 : (let S : Set (Multiplicative (ZMod 4)) := {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1};
     (∀ x : Multiplicative (ZMod 4), conjugatesOf x = {x}) ∧ (∀ x ∈ S, conjugatesOf x ⊆ S) ∧
       (1 : Multiplicative (ZMod 4)) ∈ S ∧ Nat.card S = 2 ∧
       Nat.card S ∣ Nat.card (Multiplicative (ZMod 4)) ∧
       (Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 2) ∧
       ¬ ∃ H : Subgroup (Multiplicative (ZMod 4)), (H : Set _) = S) := by
    intro S
    have hc : ∀ x : Multiplicative (ZMod 4), conjugatesOf x = {x} := by
      intro x
      ext y
      show IsConj x y ↔ y ∈ ({x} : Set _)
      rw [isConj_iff_eq, Set.mem_singleton_iff, eq_comm]
    have hcard : Nat.card S = 2 := by
      rw [Nat.card_coe_set_eq]; exact Set.ncard_pair (by decide)
    refine ⟨hc, ?_, Or.inl rfl, hcard, ?_, by decide, ?_⟩
    · intro x hx; rw [hc]; exact Set.singleton_subset_iff.mpr hx
    · rw [hcard, Nat.card_eq_fintype_card]; decide
    · rintro ⟨H, hH⟩
      have h1 : Multiplicative.ofAdd (1 : ZMod 4) ∈ H := by
        rw [← SetLike.mem_coe, hH]; exact Or.inr rfl
      have h2 := mul_mem h1 h1
      rw [← SetLike.mem_coe, hH] at h2
      rcases h2 with h | h
      · exact absurd h (by decide)
      · exact absurd (Set.mem_singleton_iff.mp h) (by decide)
  have p2 : (let s : DihedralGroup 6 := DihedralGroup.sr 0;
     let r : DihedralGroup 6 := DihedralGroup.r 1;
     let T : Set (DihedralGroup 6) := {1, s, s * r ^ 2, s * r ^ 4};
     Nat.card (DihedralGroup 6) = 12 ∧ conjugatesOf s = {s, s * r ^ 2, s * r ^ 4} ∧
       (∀ g : DihedralGroup 6, (∃ j : ZMod 6, g = DihedralGroup.r j) ∨
          ∃ j : ZMod 6, g = DihedralGroup.sr j) ∧
       (∀ j : Fin 6, r ^ (j : ℕ) * s * (r ^ (j : ℕ))⁻¹ = r ^ (2 * (j : ℕ)) * s ∧
          r ^ (2 * (j : ℕ)) * s = s * (r ^ (2 * (j : ℕ)))⁻¹ ∧
          (r ^ (j : ℕ) * s) * s * (r ^ (j : ℕ) * s)⁻¹ = r ^ (j : ℕ) * s * (r ^ (j : ℕ))⁻¹) ∧
       (∀ x ∈ T, conjugatesOf x ⊆ T) ∧ (1 : DihedralGroup 6) ∈ T ∧ Nat.card T = 4 ∧
       Nat.card T ∣ Nat.card (DihedralGroup 6) ∧ s * (s * r ^ 2) = r ^ 2 ∧ r ^ 2 ∉ T ∧
       ¬ ∃ H : Subgroup (DihedralGroup 6), (H : Set _) = T) := by
    intro s r T
    have hG : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
    have conj : ∀ x y : DihedralGroup 6, y ∈ conjugatesOf x ↔ ∃ g, g * x * g⁻¹ = y := by
      intro x y; exact isConj_iff
    have h1 : ∀ g : DihedralGroup 6, g * s * g⁻¹ = s ∨ g * s * g⁻¹ = s * r ^ 2 ∨
        g * s * g⁻¹ = s * r ^ 4 := by simp only [s, r]; decide
    have h2 : ∀ x ∈ [(1 : DihedralGroup 6), s, s * r ^ 2, s * r ^ 4], ∀ g : DihedralGroup 6,
        g * x * g⁻¹ ∈ [(1 : DihedralGroup 6), s, s * r ^ 2, s * r ^ 4] := by
      simp only [s, r]; decide
    have hT : ∀ x, x ∈ T ↔ x ∈ [(1 : DihedralGroup 6), s, s * r ^ 2, s * r ^ 4] := by
      intro x; simp [T]
    have h3 : r ^ 2 ∉ T := by rw [hT]; simp only [s, r]; decide
    have hcard : Nat.card T = 4 := by
      have : T = ↑([(1 : DihedralGroup 6), s, s * r ^ 2, s * r ^ 4].toFinset) := by
        ext x; rw [Finset.mem_coe, List.mem_toFinset, hT]
      rw [Nat.card_coe_set_eq, this, Set.ncard_coe_finset]
      simp only [s, r]; decide
    have h4 : s * (s * r ^ 2) = r ^ 2 := by simp only [s, r]; decide
    refine ⟨hG, ?_, ?_, ?_, ?_, Or.inl rfl, hcard, ?_, h4, h3, ?_⟩
    · ext y
      rw [conj]
      constructor
      · rintro ⟨g, rfl⟩; exact h1 g
      · rintro (rfl | rfl | h)
        · exact ⟨1, by simp⟩
        · exact ⟨DihedralGroup.r 5, by simp only [s, r]; decide⟩
        · rw [Set.mem_singleton_iff] at h
          subst h
          exact ⟨DihedralGroup.r 4, by simp only [s, r]; decide⟩
    · rintro (j | j)
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · simp only [s, r]; decide
    · intro x hx y hy
      rw [conj] at hy
      obtain ⟨g, rfl⟩ := hy
      rw [hT] at hx ⊢
      exact h2 x hx g
    · rw [hcard, hG]; decide
    · rintro ⟨H, hH⟩
      have a : s ∈ H := by rw [← SetLike.mem_coe, hH]; simp [T]
      have b : s * r ^ 2 ∈ H := by rw [← SetLike.mem_coe, hH]; simp [T]
      have c := mul_mem a b
      rw [h4, ← SetLike.mem_coe, hH] at c
      exact h3 c
  refine ⟨p1, p2, ?_⟩
  intro h
  obtain ⟨H, _, hH⟩ := h (Multiplicative (ZMod 4)) _ p1.2.1 p1.2.2.1 p1.2.2.2.2.1
  exact p1.2.2.2.2.2.2 ⟨H, hH⟩

lemma mem_cent {G : Type*} [Group G] {x g : G} : g ∈ centralizer {x} ↔ g * x = x * g := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact Iff.rfl

lemma center_eq_bot_of_two {G : Type*} [Group G] (a b : G)
    (h : ∀ z : G, z * a = a * z → z * b = b * z → z = 1) : center G = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [mem_bot]
  rw [mem_center_iff] at hz
  exact h z (hz a).symm (hz b).symm

/-- x.grp.cosets.centre-and-centralisers.01.solution -/
theorem centreA4S4 :
    center (alternatingGroup (Fin 4)) = ⊥ ∧ center (Perm (Fin 4)) = ⊥ ∧
    (let a : Perm (Fin 4) := swap 0 1 * swap 1 2;
     let b : Perm (Fin 4) := swap 0 1 * swap 2 3;
     let t : Perm (Fin 4) := swap 0 1;
     let c : Perm (Fin 4) := swap 0 1 * swap 1 2 * swap 2 3;
     a * b ≠ b * a ∧ a * b = swap 0 2 * swap 2 3 ∧ b * a = swap 1 3 * swap 3 2 ∧
     a * b * a⁻¹ = swap 0 3 * swap 1 2 ∧
     Nat.card (conjugatesOf t) = 6 ∧ Nat.card (conjugatesOf c) = 6 ∧
     (∀ g : Perm (Fin 4), Perm.sign g = 1 → (g * a = a * g ↔ g = 1 ∨ g = a ∨ g = a ^ 2)) ∧
     closure {a, b} = alternatingGroup (Fin 4) ∧
     (∀ g : Perm (Fin 4), g * t = t * g ↔
        g = 1 ∨ g = swap 0 1 ∨ g = swap 2 3 ∨ g = swap 0 1 * swap 2 3) ∧
     (∀ g : Perm (Fin 4), g * c = c * g ↔ g = 1 ∨ g = c ∨ g = c ^ 2 ∨ g = c ^ 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine center_eq_bot_of_two (⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.mpr (by decide)⟩ :
        alternatingGroup (Fin 4))
      ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.mpr (by decide)⟩ ?_
    decide
  · refine center_eq_bot_of_two (swap 0 1 : Perm (Fin 4)) (swap 0 1 * swap 1 2 * swap 2 3) ?_
    decide
  · intro a b t c
    have six : ∀ y : Perm (Fin 4),
        (Finset.univ.image fun g : Perm (Fin 4) => g * y * g⁻¹).card = 6 →
        Nat.card (conjugatesOf y) = 6 := by
      intro y hy
      have : conjugatesOf y = ↑(Finset.univ.image fun g : Perm (Fin 4) => g * y * g⁻¹) := by
        ext z
        show IsConj y z ↔ _
        rw [isConj_iff]; simp
      rw [Nat.card_coe_set_eq, this, Set.ncard_coe_finset, hy]
    refine ⟨by simp only [a, b]; decide, by simp only [a, b]; decide, by simp only [a, b]; decide,
      by simp only [a, b]; decide, six t (by simp only [t]; decide),
      six c (by simp only [c]; decide), by simp only [a]; decide, ?_,
      by simp only [t]; decide, by simp only [c]; decide⟩
    apply le_antisymm
    · rw [closure_le]
      rintro x (rfl | rfl)
      · exact Perm.mem_alternatingGroup.mpr (by simp only [a]; decide)
      · exact Perm.mem_alternatingGroup.mpr (show Perm.sign b = 1 by simp only [b]; decide)
    · intro x hx
      rw [Perm.mem_alternatingGroup] at hx
      have key : ∀ x : Perm (Fin 4), Perm.sign x = 1 →
          ∃ i : Fin 3, ∃ j : Fin 3, ∃ k : Fin 2,
            x = a ^ (i : ℕ) * b * a ^ (j : ℕ) * b ^ (k : ℕ) ∨ x = a ^ (i : ℕ) * b ^ (k : ℕ) := by
        simp only [a, b]; decide
      have ha : a ∈ closure ({a, b} : Set (Perm (Fin 4))) := subset_closure (Or.inl rfl)
      have hb : b ∈ closure ({a, b} : Set (Perm (Fin 4))) := subset_closure (Or.inr rfl)
      obtain ⟨i, j, k, h | h⟩ := key x hx
      · rw [h]
        exact mul_mem (mul_mem (mul_mem (pow_mem ha _) hb) (pow_mem ha _)) (pow_mem hb _)
      · rw [h]; exact mul_mem (pow_mem ha _) (pow_mem hb _)

/-- x.grp.cosets.centre-and-centralisers.02.solution -/
theorem classesA4 :
    let v1 : Perm (Fin 4) := swap 0 1 * swap 2 3;
    let v2 : Perm (Fin 4) := swap 0 2 * swap 1 3;
    let v3 : Perm (Fin 4) := swap 0 3 * swap 1 2;
    let V : List (Perm (Fin 4)) := [1, v1, v2, v3];
    -- the two classes of 3-cycles
    let T1 : List (Perm (Fin 4)) :=
      [swap 0 1 * swap 1 2, swap 0 2 * swap 2 3, swap 0 3 * swap 3 1, swap 1 3 * swap 3 2];
    let T2 : List (Perm (Fin 4)) :=
      [swap 0 2 * swap 2 1, swap 0 3 * swap 3 2, swap 0 1 * swap 1 3, swap 1 2 * swap 2 3];
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    (∀ x : Perm (Fin 4), Perm.sign x = 1 ↔ x ∈ V ∨ x ∈ T1 ∨ x ∈ T2) ∧
    (V.Nodup ∧ T1.Nodup ∧ T2.Nodup ∧ (V ++ T1 ++ T2).Nodup) ∧
    (∀ x ∈ T1, x⁻¹ ∈ T2) ∧
    (∀ x : alternatingGroup (Fin 4), (x : Perm (Fin 4)) = 1 →
       (∀ g, g ∈ centralizer {x}) ∧ (∀ y, y ∈ conjugatesOf x ↔ y = 1) ∧
       Nat.card (conjugatesOf x) * Nat.card (centralizer {x}) = 1 * 12) ∧
    (∀ x : alternatingGroup (Fin 4), (x : Perm (Fin 4)) ∈ [v1, v2, v3] →
       (∀ g, g ∈ centralizer {x} ↔ (g : Perm (Fin 4)) ∈ V) ∧
       (∀ y, y ∈ conjugatesOf x ↔ (y : Perm (Fin 4)) ∈ [v1, v2, v3]) ∧
       Nat.card (conjugatesOf x) * Nat.card (centralizer {x}) = 3 * 4) ∧
    (∀ x : alternatingGroup (Fin 4), (x : Perm (Fin 4)) ∈ T1 ++ T2 →
       (∀ g, g ∈ centralizer {x} ↔ g = 1 ∨ g = x ∨ g = x ^ 2) ∧
       (∀ y, y ∈ conjugatesOf x ↔ ∃ v : alternatingGroup (Fin 4),
          (v : Perm (Fin 4)) ∈ V ∧ v * x * v⁻¹ = y) ∧
       (∀ y, y ∈ conjugatesOf x ↔
          (((x : Perm (Fin 4)) ∈ T1 ∧ (y : Perm (Fin 4)) ∈ T1) ∨
           ((x : Perm (Fin 4)) ∈ T2 ∧ (y : Perm (Fin 4)) ∈ T2))) ∧
       Nat.card (conjugatesOf x) * Nat.card (centralizer {x}) = 4 * 3) := by
  intro v1 v2 v3 V T1 T2
  have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have conj : ∀ x y : alternatingGroup (Fin 4), y ∈ conjugatesOf x ↔ ∃ g, g * x * g⁻¹ = y :=
    fun x y => isConj_iff
  have cardC : ∀ x : alternatingGroup (Fin 4), Nat.card (centralizer {x}) =
      (Finset.univ.filter fun g : alternatingGroup (Fin 4) => g * x = x * g).card := by
    intro x
    have : (centralizer {x} : Set (alternatingGroup (Fin 4))) =
        ↑(Finset.univ.filter fun g : alternatingGroup (Fin 4) => g * x = x * g) := by
      ext g; simp [mem_cent]
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, this, Set.ncard_coe_finset]
  have cardK : ∀ x : alternatingGroup (Fin 4), Nat.card (conjugatesOf x) =
      (Finset.univ.image fun g : alternatingGroup (Fin 4) => g * x * g⁻¹).card := by
    intro x
    have : conjugatesOf x =
        ↑(Finset.univ.image fun g : alternatingGroup (Fin 4) => g * x * g⁻¹) := by
      ext y; rw [conj]; simp
    rw [Nat.card_coe_set_eq, this, Set.ncard_coe_finset]
  refine ⟨h12, by simp only [V, T1, T2, v1, v2, v3]; decide,
    by simp only [V, T1, T2, v1, v2, v3]; decide, by simp only [T1, T2]; decide, ?_, ?_, ?_⟩
  · intro x hx
    have hx1 : x = 1 := Subtype.ext hx
    subst hx1
    refine ⟨fun g => by simp [mem_cent], fun y => ?_, ?_⟩
    · rw [conj]; simp [eq_comm]
    · rw [cardC, cardK]; decide
  · have A : ∀ x : alternatingGroup (Fin 4), (x : Perm (Fin 4)) ∈ [v1, v2, v3] →
        (∀ g : alternatingGroup (Fin 4), g * x = x * g ↔ (g : Perm (Fin 4)) ∈ V) ∧
        (∀ y : alternatingGroup (Fin 4), (∃ g, g * x * g⁻¹ = y) ↔
          (y : Perm (Fin 4)) ∈ [v1, v2, v3]) ∧
        (Finset.univ.image fun g : alternatingGroup (Fin 4) => g * x * g⁻¹).card = 3 ∧
        (Finset.univ.filter fun g : alternatingGroup (Fin 4) => g * x = x * g).card = 4 := by
      simp only [V, v1, v2, v3]; decide
    intro x hx
    obtain ⟨a, b, c, d⟩ := A x hx
    refine ⟨fun g => ?_, fun y => ?_, ?_⟩
    · rw [mem_cent]; exact a g
    · rw [conj]; exact b y
    · rw [cardC, cardK, c, d]
  · have A1 : ∀ x : alternatingGroup (Fin 4), (x : Perm (Fin 4)) ∈ T1 ++ T2 →
        ∀ g : alternatingGroup (Fin 4), g * x = x * g ↔ g = 1 ∨ g = x ∨ g = x ^ 2 := by
      simp only [T1, T2]; decide
    have A2 : ∀ x : alternatingGroup (Fin 4), (x : Perm (Fin 4)) ∈ T1 ++ T2 →
        ∀ y : alternatingGroup (Fin 4), (∃ g, g * x * g⁻¹ = y) ↔
          ∃ v : alternatingGroup (Fin 4), (v : Perm (Fin 4)) ∈ V ∧ v * x * v⁻¹ = y := by
      simp only [V, T1, T2, v1, v2, v3]; decide
    have A3 : ∀ x : alternatingGroup (Fin 4), (x : Perm (Fin 4)) ∈ T1 ++ T2 →
        ∀ y : alternatingGroup (Fin 4), (∃ g, g * x * g⁻¹ = y) ↔
          (((x : Perm (Fin 4)) ∈ T1 ∧ (y : Perm (Fin 4)) ∈ T1) ∨
           ((x : Perm (Fin 4)) ∈ T2 ∧ (y : Perm (Fin 4)) ∈ T2)) := by
      simp only [T1, T2]; decide
    have A4 : ∀ x : alternatingGroup (Fin 4), (x : Perm (Fin 4)) ∈ T1 ++ T2 →
        (Finset.univ.image fun g : alternatingGroup (Fin 4) => g * x * g⁻¹).card = 4 ∧
        (Finset.univ.filter fun g : alternatingGroup (Fin 4) => g * x = x * g).card = 3 := by
      simp only [T1, T2]; decide
    intro x hx
    obtain ⟨c, d⟩ := A4 x hx
    refine ⟨fun g => ?_, fun y => ?_, fun y => ?_, ?_⟩
    · rw [mem_cent]; exact A1 x hx g
    · rw [conj]; exact A2 x hx y
    · rw [conj]; exact A3 x hx y
    · rw [cardC, cardK, c, d]

def M3 {F : Type*} [Field F] (a b c : F) : Matrix (Fin 3) (Fin 3) F :=
  !![1, a, b; 0, 1, c; 0, 0, 1]

lemma M3_mul {F : Type*} [Field F] (a b c a' b' c' : F) :
    M3 a b c * M3 a' b' c' = M3 (a + a') (b + b' + a * c') (c + c') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma M3_det {F : Type*} [Field F] (a b c : F) : (M3 a b c).det = 1 := by
  simp [M3, Matrix.det_fin_three]

lemma M3_inj {F : Type*} [Field F] {a b c a' b' c' : F} (h : M3 a b c = M3 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [M3] using congr_fun (congr_fun h 0) 1
  · simpa [M3] using congr_fun (congr_fun h 0) 2
  · simpa [M3] using congr_fun (congr_fun h 1) 2

def E3 {F : Type*} [Field F] (a b c : F) : Matrix.SpecialLinearGroup (Fin 3) F :=
  ⟨M3 a b c, M3_det a b c⟩

def UT3 (F : Type*) [Field F] : Subgroup (Matrix.SpecialLinearGroup (Fin 3) F) where
  carrier := {A | ∃ a b c : F, (A : Matrix (Fin 3) (Fin 3) F) = M3 a b c}
  mul_mem' := by
    rintro A B ⟨a, b, c, hA⟩ ⟨a', b', c', hB⟩
    exact ⟨_, _, _, by rw [Matrix.SpecialLinearGroup.coe_mul, hA, hB, M3_mul]⟩
  one_mem' := ⟨0, 0, 0, by
    rw [Matrix.SpecialLinearGroup.coe_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M3]⟩
  inv_mem' := by
    rintro A ⟨a, b, c, hA⟩
    have h : A * E3 (-a) (a * c - b) (-c) = 1 := by
      apply Subtype.ext
      show (A : Matrix (Fin 3) (Fin 3) F) * M3 (-a) (a * c - b) (-c) = 1
      rw [hA, M3_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [M3]
    rw [inv_eq_of_mul_eq_one_right h]
    exact ⟨_, _, _, rfl⟩

lemma UT3_center {F : Type*} [Field F] (z : UT3 F) :
    z ∈ center (UT3 F) ↔ ∃ b : F, (z.1 : Matrix (Fin 3) (Fin 3) F) = M3 0 b 0 := by
  obtain ⟨a, b, c, hz⟩ := z.2
  have comm : ∀ (g : UT3 F) (a' b' c' : F), (g.1 : Matrix (Fin 3) (Fin 3) F) = M3 a' b' c' →
      (g * z = z * g ↔ a' * c = a * c') := by
    intro g a' b' c' hg
    have e : g * z = z * g ↔
        (g.1 : Matrix (Fin 3) (Fin 3) F) * z.1.1 = z.1.1 * g.1.1 :=
      ⟨fun h => congrArg (fun A : UT3 F => (A.1 : Matrix (Fin 3) (Fin 3) F)) h,
        fun h => Subtype.ext (Subtype.ext h)⟩
    rw [e, hz, hg, M3_mul, M3_mul]
    constructor
    · intro h
      have := (M3_inj h).2.1
      linear_combination this
    · intro h
      rw [show b' + b + a' * c = b + b' + a * c' by rw [h]; ring, add_comm a', add_comm c']
  rw [mem_center_iff]
  constructor
  · intro h
    have h1 := (comm ⟨E3 1 0 0, 1, 0, 0, rfl⟩ 1 0 0 rfl).mp (h _)
    have h2 := (comm ⟨E3 0 0 1, 0, 0, 1, rfl⟩ 0 0 1 rfl).mp (h _)
    have hc : c = 0 := by simpa using h1
    have ha : a = 0 := by simpa using h2.symm
    exact ⟨b, by rw [hz, ha, hc]⟩
  · rintro ⟨b0, hb⟩ g
    obtain ⟨a', b', c', hg⟩ := g.2
    rw [hz] at hb
    obtain ⟨ha, -, hc⟩ := M3_inj hb
    exact (comm g a' b' c' hg).mpr (by rw [ha, hc]; ring)

lemma M3_comm {F : Type*} [Field F] (a b c a' b' c' : F) :
    M3 a b c * M3 a' b' c' = M3 a' b' c' * M3 a b c ↔ a * c' = a' * c := by
  rw [M3_mul, M3_mul]
  constructor
  · intro h
    have e : b + b' + a * c' = b' + b + a' * c := (M3_inj h).2.1
    rw [add_comm b' b] at e
    exact add_left_cancel e
  · intro h
    rw [h, add_comm a', add_comm b', add_comm c']

/-- x.grp.cosets.centre-and-centralisers.03.solution -/
theorem centreUT3 :
    (∀ (F : Type*) [Field F],
      (∀ A : Matrix.SpecialLinearGroup (Fin 3) F,
        A ∈ UT3 F ↔ ∃ a b c : F, (A : Matrix (Fin 3) (Fin 3) F) = M3 a b c) ∧
      (∀ a b c a' b' c' : F, M3 a b c * M3 a' b' c' = M3 (a + a') (b + b' + a * c') (c + c')) ∧
      (∀ a b c a' b' c' : F, M3 a b c * M3 a' b' c' = M3 a' b' c' * M3 a b c ↔
        a * c' = a' * c) ∧
      (∀ z : UT3 F, z ∈ center (UT3 F) ↔ ∃ b : F, (z.1 : Matrix (Fin 3) (Fin 3) F) = M3 0 b 0) ∧
      M3 (1 : F) 0 0 * M3 0 0 1 ≠ M3 0 0 1 * M3 (1 : F) 0 0) ∧
    (∀ (p : ℕ) [Fact p.Prime], Nat.card (UT3 (ZMod p)) = p ^ 3 ∧
      Nat.card (center (UT3 (ZMod p))) = p) := by
  constructor
  · intro F _
    refine ⟨fun A => Iff.rfl, M3_mul, M3_comm, UT3_center, ?_⟩
    intro h
    rw [M3_comm] at h
    simp at h
  · intro p _
    constructor
    · let f : ZMod p × ZMod p × ZMod p → UT3 (ZMod p) :=
        fun t => ⟨E3 t.1 t.2.1 t.2.2, _, _, _, rfl⟩
      have hf : Function.Bijective f := by
        constructor
        · intro s t h
          obtain ⟨h1, h2, h3⟩ := M3_inj (congrArg (fun A : UT3 (ZMod p) =>
            (A.1 : Matrix (Fin 3) (Fin 3) (ZMod p))) h)
          exact Prod.ext h1 (Prod.ext h2 h3)
        · intro A
          obtain ⟨a, b, c, h⟩ := A.2
          exact ⟨(a, b, c), Subtype.ext (Subtype.ext h.symm)⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
      ring
    · let f : ZMod p → center (UT3 (ZMod p)) :=
        fun b => ⟨⟨E3 0 b 0, _, _, _, rfl⟩, (UT3_center _).mpr ⟨b, rfl⟩⟩
      have hf : Function.Bijective f := by
        constructor
        · intro s t h
          exact (M3_inj (congrArg (fun A : center (UT3 (ZMod p)) =>
            (A.1.1 : Matrix (Fin 3) (Fin 3) (ZMod p))) h)).2.1
        · intro A
          obtain ⟨b, h⟩ := (UT3_center _).mp A.2
          exact ⟨b, Subtype.ext (Subtype.ext (Subtype.ext h.symm))⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_zmod]

lemma commUL {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) :
    (A * !![1, 1; 0, 1] = !![1, 1; 0, 1] * A ↔ A 1 0 = 0 ∧ A 0 0 = A 1 1) ∧
    (A * !![1, 0; 1, 1] = !![1, 0; 1, 1] * A ↔ A 0 1 = 0 ∧ A 0 0 = A 1 1) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, A = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two A⟩
  simp only [Matrix.mul_fin_two, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  constructor
  · constructor
    · rintro ⟨⟨h1, h2⟩, -, -⟩
      exact ⟨by linear_combination -h1, by linear_combination h2⟩
    · rintro ⟨h1, h2⟩
      subst h1 h2
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> first | rfl | ac_rfl | ring | simp [add_comm]
  · constructor
    · rintro ⟨⟨h1, -⟩, h3, -⟩
      exact ⟨by linear_combination h1, by linear_combination -h3⟩
    · rintro ⟨h1, h2⟩
      subst h1 h2
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> first | rfl | ac_rfl | ring | simp [add_comm]

lemma scalar_of_commUL {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F)
    (h1 : A * !![1, 1; 0, 1] = !![1, 1; 0, 1] * A)
    (h2 : A * !![1, 0; 1, 1] = !![1, 0; 1, 1] * A) : ∃ a : F, A = a • 1 := by
  obtain ⟨hc, had⟩ := (commUL A).1.mp h1
  obtain ⟨hb, -⟩ := (commUL A).2.mp h2
  refine ⟨A 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hb, hc, ← had]

/-- x.grp.cosets.centre-and-centralisers.04.solution -/
theorem centreGL2SL2 (F : Type*) [Field F] :
    (∀ A : Matrix (Fin 2) (Fin 2) F,
      (A * !![1, 1; 0, 1] = !![1, 1; 0, 1] * A ↔ A 1 0 = 0 ∧ A 0 0 = A 1 1) ∧
      (A * !![1, 0; 1, 1] = !![1, 0; 1, 1] * A ↔ A 0 1 = 0 ∧ A 0 0 = A 1 1)) ∧
    (∀ z : GL (Fin 2) F, z ∈ center (GL (Fin 2) F) ↔
      ∃ a : F, a ≠ 0 ∧ (z : Matrix (Fin 2) (Fin 2) F) = a • 1) ∧
    (∀ a : F, a ≠ 0 → ∃ z : GL (Fin 2) F, (z : Matrix (Fin 2) (Fin 2) F) = a • 1) ∧
    (∀ z : Matrix.SpecialLinearGroup (Fin 2) F,
      z ∈ center (Matrix.SpecialLinearGroup (Fin 2) F) ↔ z = 1 ∨ z = -1) ∧
    (ringChar F = 2 → Nat.card (center (Matrix.SpecialLinearGroup (Fin 2) F)) = 1) ∧
    (ringChar F ≠ 2 → Nat.card (center (Matrix.SpecialLinearGroup (Fin 2) F)) = 2) := by
  have dU : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) F).det = 1 := by simp [Matrix.det_fin_two]
  have dL : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) F).det = 1 := by simp [Matrix.det_fin_two]
  have hSL : ∀ z : Matrix.SpecialLinearGroup (Fin 2) F,
      z ∈ center (Matrix.SpecialLinearGroup (Fin 2) F) ↔ z = 1 ∨ z = -1 := by
    intro z
    rw [mem_center_iff]
    constructor
    · intro h
      have e1 := congrArg Subtype.val (h ⟨_, dU⟩)
      have e2 := congrArg Subtype.val (h ⟨_, dL⟩)
      change !![1, 1; 0, 1] * z.1 = z.1 * !![1, 1; 0, 1] at e1
      change !![1, 0; 1, 1] * z.1 = z.1 * !![1, 0; 1, 1] at e2
      obtain ⟨a, ha⟩ := scalar_of_commUL z.1 e1.symm e2.symm
      have hd := z.2
      rw [ha] at hd
      simp [Matrix.det_smul] at hd
      rcases hd with rfl | rfl
      · left; apply Subtype.ext; rw [ha]; simp
      · right; apply Subtype.ext; rw [ha]; simp
    · rintro (rfl | rfl) g
      · simp
      · simp
  have neg : (ringChar F = 2 ↔ (-1 : Matrix.SpecialLinearGroup (Fin 2) F) = 1) := by
    constructor
    · intro h
      haveI : CharP F 2 := h ▸ ringChar.charP F
      apply Subtype.ext
      ext i j
      simp [CharTwo.neg_eq]
    · intro h
      have h' := congr_fun (congr_fun (congrArg Subtype.val h) 0) 0
      simp at h'
      have h2 : ((2 : ℕ) : F) = 0 := by
        push_cast; linear_combination -h'
      have := (ringChar.spec F 2).mp h2
      exact ((Nat.dvd_prime Nat.prime_two).mp this).resolve_left (CharP.ringChar_ne_one)
  have hset : (center (Matrix.SpecialLinearGroup (Fin 2) F) :
      Set (Matrix.SpecialLinearGroup (Fin 2) F)) = {1, -1} := by
    ext z; rw [SetLike.mem_coe, hSL]; simp
  have hcard : Nat.card (center (Matrix.SpecialLinearGroup (Fin 2) F)) =
      Set.ncard ({1, -1} : Set (Matrix.SpecialLinearGroup (Fin 2) F)) := by
    rw [← hset, ← Nat.card_coe_set_eq]; rfl
  refine ⟨commUL, ?_, ?_, hSL, ?_, ?_⟩
  · intro z
    constructor
    · intro h
      rw [mem_center_iff] at h
      have e1 := congrArg Units.val
        (h (Matrix.GeneralLinearGroup.mkOfDetNeZero _ (by rw [dU]; exact one_ne_zero)))
      have e2 := congrArg Units.val
        (h (Matrix.GeneralLinearGroup.mkOfDetNeZero _ (by rw [dL]; exact one_ne_zero)))
      obtain ⟨a, ha⟩ := scalar_of_commUL (z : Matrix (Fin 2) (Fin 2) F) e1.symm e2.symm
      refine ⟨a, ?_, ha⟩
      rintro rfl
      rw [zero_smul] at ha
      have h1 : (z : Matrix (Fin 2) (Fin 2) F) * (z⁻¹ : GL (Fin 2) F).val = 1 := Units.mul_inv z
      rw [ha, zero_mul] at h1
      exact zero_ne_one h1
    · rintro ⟨a, -, ha⟩
      rw [mem_center_iff]
      intro g
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, ha]
      simp
  · intro a ha
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (a • 1) ?_, rfl⟩
    simp [Matrix.det_smul, ha]
  · intro h
    rw [hcard, neg.mp h]; simp
  · intro h
    rw [hcard, Set.ncard_pair]
    exact fun e => h (neg.mpr e.symm)

/-- x.grp.cosets.centre-and-centralisers.06.solution -/
theorem centreInvStep {G : Type*} [Group G] (z g : G) (hz : z ∈ center G) :
    z⁻¹ * (z * g) = z⁻¹ * (g * z) ∧ z⁻¹ * (z * g) = g ∧ z⁻¹ * (g * z) = z⁻¹ * g * z ∧
    g = z⁻¹ * g * z ∧ g * z⁻¹ = (z⁻¹ * g * z) * z⁻¹ ∧ (z⁻¹ * g * z) * z⁻¹ = z⁻¹ * g ∧
    g * z⁻¹ = z⁻¹ * g := by
  have h : z * g = g * z := (mem_center_iff.mp hz g).symm
  have h1 : z⁻¹ * (z * g) = g := inv_mul_cancel_left z g
  have h2 : z⁻¹ * (g * z) = z⁻¹ * g * z := (mul_assoc _ _ _).symm
  have h3 : g = z⁻¹ * g * z := by rw [← h2, ← h, h1]
  have h4 : (z⁻¹ * g * z) * z⁻¹ = z⁻¹ * g := mul_inv_cancel_right _ _
  refine ⟨by rw [h], h1, h2, h3, congrArg (· * z⁻¹) h3, h4, ?_⟩
  exact (congrArg (· * z⁻¹) h3).trans h4

lemma ne_centralizer_of_nonabelian {G : Type*} [Group G] (h : ¬ ∀ a b : G, a * b = b * a)
    (g : G) : center G ≠ centralizer {g} := by
  intro e
  have hg : g ∈ center G := by
    rw [e, mem_cent]
  have : centralizer {g} = ⊤ := by
    rw [centralizer_eq_top_iff_subset]
    simpa using hg
  rw [this] at e
  apply h
  intro a b
  have : b ∈ center G := by rw [e]; trivial
  exact mem_center_iff.mp this a

lemma closure_eq_centralizer_of {G : Type*} [Group G] (g : G)
    (h : ∀ x : G, x * g = g * x → ∃ z : G, (∀ y, y * z = z * y) ∧ ∃ k : Fin 4, x = z * g ^ (k : ℕ)) :
    closure ((center G : Set G) ∪ {g}) = centralizer {g} := by
  apply le_antisymm
  · rw [closure_le]
    rintro x (hx | hx)
    · exact center_le_centralizer _ hx
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact mem_cent.mpr rfl
  · intro x hx
    rw [mem_cent] at hx
    obtain ⟨z, hz, k, rfl⟩ := h x hx
    exact mul_mem (subset_closure (Or.inl (mem_center_iff.mpr hz)))
      (pow_mem (subset_closure (Or.inr rfl)) _)

/-- x.grp.cosets.centre-and-centralisers.07.solution -/
theorem centreTrueFalse :
    -- (a) true
    (∀ (G : Type*) [Group G], (¬ ∀ a b : G, a * b = b * a) → ∀ g : G, center G ≠ centralizer {g}) ∧
    -- (b) false
    ((¬ ∀ a b : DihedralGroup 4, a * b = b * a) ∧
      centralizer {(DihedralGroup.r 2 : DihedralGroup 4)} = ⊤ ∧
      centralizer {(1 : DihedralGroup 4)} = ⊤) ∧
    (∀ (G : Type*) [Group G] (g : G), g ∉ center G → centralizer {g} ≠ ⊤) ∧
    (∀ (G : Type*) [Group G] (g : G), g ∈ center G → centralizer {g} = ⊤) ∧
    (∀ (G : Type*) [Group G], (∀ a b : G, a * b = b * a) →
      center G = ⊤ ∧ ∀ g : G, centralizer {g} = ⊤) ∧
    -- (c) false
    (¬ ∀ g : Multiplicative (ZMod 4), center (Multiplicative (ZMod 4)) < centralizer {g}) ∧
    (∀ (G : Type*) [Group G],
      (∀ g : G, center G < centralizer {g}) ↔ ¬ ∀ a b : G, a * b = b * a) ∧
    -- (d) false
    (let g : alternatingGroup (Fin 4) := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.mpr (by decide)⟩;
      center (alternatingGroup (Fin 4)) = ⊥ ∧
      (∀ h : alternatingGroup (Fin 4), h ∈ centralizer {g} ↔
        (h : Perm (Fin 4)) = 1 ∨ (h : Perm (Fin 4)) = swap 0 1 * swap 2 3 ∨
        (h : Perm (Fin 4)) = swap 0 2 * swap 1 3 ∨ (h : Perm (Fin 4)) = swap 0 3 * swap 1 2) ∧
      g ∉ center (alternatingGroup (Fin 4)) ∧
      (closure ((center (alternatingGroup (Fin 4)) : Set _) ∪ {g}) : Set _) = {1, g} ∧
      Nat.card (centralizer {g}) = 4 ∧
      closure ((center (alternatingGroup (Fin 4)) : Set _) ∪ {g}) ≠ centralizer {g}) ∧
    (∀ g : Perm (Fin 3), g ∉ center (Perm (Fin 3)) →
      closure ((center (Perm (Fin 3)) : Set _) ∪ {g}) = centralizer {g}) ∧
    (∀ g : DihedralGroup 4, g ∉ center (DihedralGroup 4) →
      closure ((center (DihedralGroup 4) : Set _) ∪ {g}) = centralizer {g}) ∧
    (∀ g : QuaternionGroup 2, g ∉ center (QuaternionGroup 2) →
      closure ((center (QuaternionGroup 2) : Set _) ∪ {g}) = centralizer {g}) ∧
    (∀ (G : Type*) [Group G] (g : G), closure ((center G : Set G) ∪ {g}) ≤ centralizer {g}) := by
  refine ⟨fun G _ h g => ne_centralizer_of_nonabelian h g, ⟨by decide, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [centralizer_eq_top_iff_subset, Set.singleton_subset_iff, SetLike.mem_coe, mem_center_iff]
    decide
  · rw [centralizer_eq_top_iff_subset, Set.singleton_subset_iff]; exact one_mem _
  · intro G _ g hg h
    rw [centralizer_eq_top_iff_subset, Set.singleton_subset_iff] at h
    exact hg h
  · intro G _ g hg
    rw [centralizer_eq_top_iff_subset, Set.singleton_subset_iff]; exact hg
  · intro G _ hab
    have h1 : center G = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact mem_center_iff.mpr fun y => hab y x
    refine ⟨h1, fun g => ?_⟩
    rw [centralizer_eq_top_iff_subset, Set.singleton_subset_iff, h1]; trivial
  · intro h
    have := (h 1).ne
    rw [CommGroup.center_eq_top] at this
    exact this (top_le_iff.mp (center_le_centralizer _ |>.trans' (by rw [CommGroup.center_eq_top]))).symm
  · intro G _
    constructor
    · intro h hab
      have h1 : center G = ⊤ := by
        rw [eq_top_iff]
        intro x _
        exact mem_center_iff.mpr fun y => hab y x
      have := h 1
      rw [h1] at this
      exact not_top_lt this
    · intro h g
      exact lt_of_le_of_ne (center_le_centralizer _) (ne_centralizer_of_nonabelian h g)
  · intro g
    have hZ : center (alternatingGroup (Fin 4)) = ⊥ := centreA4S4.1
    have hg2 : g * g = 1 := by simp only [g]; decide
    have hg1 : g ≠ 1 := by simp only [g]; decide
    have hcl : (closure ((center (alternatingGroup (Fin 4)) : Set _) ∪ {g}) : Set _) = {1, g} := by
      rw [hZ, coe_bot, Subgroup.closure_union, closure_singleton_one, bot_sup_eq,
        ← zpowers_eq_closure]
      ext x
      rw [SetLike.mem_coe, ← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
      constructor
      · rintro ⟨n, rfl⟩
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · left; rw [pow_mul, pow_two, hg2, one_pow]
        · right; rw [Set.mem_singleton_iff, pow_succ, pow_mul, pow_two, hg2, one_pow, one_mul]
      · rintro (rfl | h)
        · exact ⟨0, pow_zero _⟩
        · rw [Set.mem_singleton_iff] at h; exact ⟨1, by rw [h, pow_one]⟩
    have hC : Nat.card (centralizer {g}) = 4 := by
      have : (Finset.univ.filter fun h : alternatingGroup (Fin 4) => h * g = g * h).card = 4 := by
        simp only [g]; decide
      have e : (centralizer {g} : Set (alternatingGroup (Fin 4))) =
          ↑(Finset.univ.filter fun h : alternatingGroup (Fin 4) => h * g = g * h) := by
        ext x; simp [mem_cent]
      rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, e, Set.ncard_coe_finset, this]
    have hV : ∀ h : alternatingGroup (Fin 4), h ∈ centralizer {g} ↔
        (h : Perm (Fin 4)) = 1 ∨ (h : Perm (Fin 4)) = swap 0 1 * swap 2 3 ∨
        (h : Perm (Fin 4)) = swap 0 2 * swap 1 3 ∨ (h : Perm (Fin 4)) = swap 0 3 * swap 1 2 := by
      intro h
      rw [mem_cent]
      revert h; simp only [g]; decide
    refine ⟨hZ, hV, by rw [hZ, mem_bot]; exact hg1, hcl, hC, ?_⟩
    intro e
    rw [← e] at hC
    have : Nat.card (closure ((center (alternatingGroup (Fin 4)) : Set _) ∪ {g})) = 2 := by
      rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hcl, Set.ncard_pair hg1.symm]
    omega
  · intro g hg
    refine closure_eq_centralizer_of g fun x hx => ?_
    have key : ∀ g : Perm (Fin 3), ¬ (∀ y, y * g = g * y) → ∀ x : Perm (Fin 3), x * g = g * x →
        ∃ z : Perm (Fin 3), (∀ y, y * z = z * y) ∧ ∃ k : Fin 4, x = z * g ^ (k : ℕ) := by decide
    exact key g (fun h => hg (mem_center_iff.mpr h)) x hx
  · intro g hg
    refine closure_eq_centralizer_of g fun x hx => ?_
    have key : ∀ g : DihedralGroup 4, ¬ (∀ y, y * g = g * y) → ∀ x : DihedralGroup 4,
        x * g = g * x → ∃ z : DihedralGroup 4, (∀ y, y * z = z * y) ∧
          ∃ k : Fin 4, x = z * g ^ (k : ℕ) := by decide
    exact key g (fun h => hg (mem_center_iff.mpr h)) x hx
  · intro g hg
    refine closure_eq_centralizer_of g fun x hx => ?_
    have key : ∀ g : QuaternionGroup 2, ¬ (∀ y, y * g = g * y) → ∀ x : QuaternionGroup 2,
        x * g = g * x → ∃ z : QuaternionGroup 2, (∀ y, y * z = z * y) ∧
          ∃ k : Fin 4, x = z * g ^ (k : ℕ) := by decide
    exact key g (fun h => hg (mem_center_iff.mpr h)) x hx
  · intro G _ g
    rw [closure_le]
    rintro x (hx | hx)
    · exact center_le_centralizer _ hx
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact mem_cent.mpr rfl

lemma centralizer_le_pow {G : Type*} [Group G] (x : G) (k : ℤ) :
    centralizer {x} ≤ centralizer {x ^ k} := by
  intro g hg
  rw [mem_cent] at hg ⊢
  exact (Commute.zpow_right hg k).eq

/-- x.grp.cosets.centre-and-centralisers.08.solution -/
theorem centraliserTrueFalse :
    (∀ (G : Type*) [Group G] (x : G), centralizer {x} = centralizer {x⁻¹}) ∧
    (∀ (G : Type u) [Group G] (x : G), centralizer {x} ≤ centralizer {x ^ 2}) ∧
    (centralizer {(DihedralGroup.r 1 : DihedralGroup 4)} ≠
        centralizer {(DihedralGroup.r 1 : DihedralGroup 4) ^ 2} ∧
      (∀ g : DihedralGroup 4, g ∈ centralizer {(DihedralGroup.r 1 : DihedralGroup 4)} ↔
        g ∈ [(1 : DihedralGroup 4), .r 1, .r 2, .r 3]) ∧
      centralizer {(DihedralGroup.r 1 : DihedralGroup 4) ^ 2} = ⊤) ∧
    (∀ (G : Type u) [Group G] (x : G), Odd (orderOf x) →
      centralizer {x} = centralizer {x ^ 2}) := by
  have b : ∀ (G : Type u) [Group G] (x : G), centralizer {x} ≤ centralizer {x ^ 2} := by
    intro G _ x
    have := centralizer_le_pow x 2
    rwa [zpow_ofNat] at this
  have h1 : ∀ g : DihedralGroup 4, g * .r 1 = .r 1 * g ↔
      g ∈ [(1 : DihedralGroup 4), .r 1, .r 2, .r 3] := by decide
  have h2 : centralizer {(DihedralGroup.r 1 : DihedralGroup 4) ^ 2} = ⊤ := by
    rw [centralizer_eq_top_iff_subset, Set.singleton_subset_iff, SetLike.mem_coe, mem_center_iff]
    decide
  refine ⟨?_, b, ⟨?_, fun g => by rw [mem_cent, h1], h2⟩, ?_⟩
  · intro G _ x
    ext g
    simp only [mem_cent]
    exact ⟨fun h => (Commute.inv_right h).eq,
      fun h => by simpa using (Commute.inv_right h).eq⟩
  · intro h
    rw [h2] at h
    have : (DihedralGroup.sr 0 : DihedralGroup 4) ∈ centralizer {(DihedralGroup.r 1)} := by
      rw [h]; trivial
    rw [mem_cent] at this
    exact absurd this (by decide)
  · intro G _ x hx
    refine le_antisymm (b G x) ?_
    obtain ⟨m, hm⟩ := hx
    have e : (x ^ 2) ^ ((m : ℤ) + 1) = x := by
      rw [← zpow_natCast x 2, ← zpow_mul]
      rw [show ((2 : ℕ) : ℤ) * ((m : ℤ) + 1) = (orderOf x : ℤ) + 1 by rw [hm]; push_cast; ring]
      rw [zpow_add_one, zpow_natCast, pow_orderOf_eq_one, one_mul]
    have := centralizer_le_pow (x ^ 2) ((m : ℤ) + 1)
    rwa [e] at this

/-- x.grp.cosets.centre-and-centralisers.09.solution -/
theorem centraliserPowers :
    (∀ (G : Type*) [Group G] (x : G) (k : ℤ), centralizer {x} ≤ centralizer {x ^ k}) ∧
    (∀ (G : Type*) [Group G] (x : G) (k : ℤ), 0 < orderOf x → Int.gcd k (orderOf x) = 1 →
      centralizer {x} = centralizer {x ^ k}) ∧
    (let c : Perm (Fin 3) := swap 0 1 * swap 1 2;
     let x : Multiplicative ℤ × Perm (Fin 3) := (Multiplicative.ofAdd 1, c);
     orderOf x = 0 ∧
     (∀ m σ, (m, σ) ∈ centralizer {x} ↔ σ ∈ alternatingGroup (Fin 3)) ∧
     x ^ (3 : ℤ) = (Multiplicative.ofAdd 3, 1) ∧
     centralizer {x ^ (3 : ℤ)} = ⊤ ∧
     centralizer {x ^ (3 : ℤ)} ≠ centralizer {x} ∧
     centralizer {x ^ (2 : ℤ)} = centralizer {x}) ∧
    (∀ (G : Type*) [Group G] (x : G) (k : ℤ), orderOf x = 0 →
      ((∃ a : ℤ, (x ^ k) ^ a = x) ↔ k = 1 ∨ k = -1)) ∧
    (∀ (G : Type*) [Group G] (x : G), centralizer {x ^ (0 : ℤ)} = ⊤) := by
  refine ⟨fun G _ x k => centralizer_le_pow x k, ?_, ?_, ?_, ?_⟩
  · intro G _ x k _ hk
    refine le_antisymm (centralizer_le_pow x k) ?_
    have e : (x ^ k) ^ (Int.gcdA k (orderOf x)) = x := by
      have h := Int.gcd_eq_gcd_ab k (orderOf x)
      rw [hk] at h
      rw [← zpow_mul]
      conv_rhs => rw [← zpow_one x, ← Nat.cast_one, h]
      rw [zpow_add, zpow_mul x (orderOf x : ℤ), zpow_natCast x (orderOf x), pow_orderOf_eq_one,
        one_zpow, mul_one]
    have := centralizer_le_pow (x ^ k) (Int.gcdA k (orderOf x))
    rwa [e] at this
  · intro c x
    have hinf : orderOf x = 0 := by
      rw [orderOf_eq_zero_iff']
      intro n hn h
      have h1 := congrArg (fun p => Multiplicative.toAdd p.1) h
      simp [x] at h1
      omega
    have hmem : ∀ (y : Multiplicative ℤ × Perm (Fin 3)) m σ,
        (m, σ) ∈ centralizer {y} ↔ σ * y.2 = y.2 * σ := by
      intro y m σ
      rw [mem_cent, Prod.ext_iff]
      simp [mul_comm]
    have key : ∀ σ : Perm (Fin 3), (σ * c = c * σ ↔ Perm.sign σ = 1) ∧
        (σ * c ^ 2 = c ^ 2 * σ ↔ σ * c = c * σ) := by simp only [c]; decide
    have h3 : x ^ (3 : ℤ) = (Multiplicative.ofAdd 3, 1) := by
      rw [zpow_ofNat]
      refine Prod.ext ?_ ?_
      · show (Multiplicative.ofAdd (1 : ℤ)) ^ 3 = Multiplicative.ofAdd 3
        rw [← ofAdd_nsmul]; rfl
      · show c ^ 3 = 1
        simp only [c]; decide
    have htop : centralizer {x ^ (3 : ℤ)} = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨m, σ⟩ _
      rw [hmem, h3]
      simp
    refine ⟨hinf, ?_, h3, htop, ?_, ?_⟩
    · intro m σ
      rw [hmem, Perm.mem_alternatingGroup]
      exact (key σ).1
    · intro h
      rw [htop] at h
      have : ((1 : Multiplicative ℤ), (swap 0 1 : Perm (Fin 3))) ∈ centralizer {x} := by
        rw [← h]; trivial
      rw [hmem] at this
      exact absurd this (show ¬ (swap 0 1 : Perm (Fin 3)) * c = c * swap 0 1 by
        simp only [c]; decide)
    · ext ⟨m, σ⟩
      rw [hmem, hmem]
      rw [show (x ^ (2 : ℤ)).2 = c ^ 2 by rw [zpow_ofNat]; rfl]
      exact (key σ).2
  · intro G _ x k hx
    constructor
    · rintro ⟨a, ha⟩
      have h1 : x ^ (k * a - 1) = 1 := by
        rw [zpow_sub_one, zpow_mul, ha, mul_inv_cancel]
      have h2 := orderOf_dvd_iff_zpow_eq_one.mpr h1
      rw [hx, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at h2
      exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one a h2)
    · rintro (rfl | rfl)
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
  · intro G _ x
    rw [zpow_zero, centralizer_eq_top_iff_subset, Set.singleton_subset_iff]
    exact one_mem _

lemma center_prod_eq (G H : Type*) [Group G] [Group H] :
    center (G × H) = (center G).prod (center H) := by
  ext ⟨g, h⟩
  rw [Subgroup.mem_prod, mem_center_iff, mem_center_iff, mem_center_iff]
  constructor
  · intro hz
    exact ⟨fun g' => congrArg Prod.fst (hz (g', 1)), fun h' => congrArg Prod.snd (hz (1, h'))⟩
  · rintro ⟨hg, hh⟩ ⟨g', h'⟩
    exact Prod.ext (hg g') (hh h')

/-- x.grp.cosets.centre-and-centralisers.11.solution -/
theorem centreProduct :
    (∀ (G H : Type*) [Group G] [Group H], center (G × H) = (center G).prod (center H)) ∧
    (center (Perm (Fin 3) × Multiplicative (ZMod 4)) = (⊥ : Subgroup (Perm (Fin 3))).prod ⊤ ∧
      Nat.card (center (Perm (Fin 3) × Multiplicative (ZMod 4))) = 4 ∧
      IsCyclic (center (Perm (Fin 3) × Multiplicative (ZMod 4)))) ∧
    ((∀ z : DihedralGroup 4 × QuaternionGroup 2, z ∈ center (DihedralGroup 4 × QuaternionGroup 2) ↔
        (z.1 = 1 ∨ z.1 = .r 2) ∧ (z.2 = 1 ∨ z.2 = .a 2)) ∧
      Nat.card (center (DihedralGroup 4 × QuaternionGroup 2)) = 4 ∧
      ¬ IsCyclic (center (DihedralGroup 4 × QuaternionGroup 2))) := by
  refine ⟨fun G H _ _ => center_prod_eq G H, ?_, ?_⟩
  · have hS : center (Perm (Fin 3)) = ⊥ := by
      refine center_eq_bot_of_two (swap 0 1) (swap 1 2) ?_
      decide
    have h : center (Perm (Fin 3) × Multiplicative (ZMod 4)) =
        (⊥ : Subgroup (Perm (Fin 3))).prod ⊤ := by
      rw [center_prod_eq, hS, CommGroup.center_eq_top]
    let f : Multiplicative (ZMod 4) →* (⊥ : Subgroup (Perm (Fin 3))).prod
        (⊤ : Subgroup (Multiplicative (ZMod 4))) :=
      (MonoidHom.inr _ _).codRestrict _ fun x => ⟨one_mem _, trivial⟩
    have hf : Function.Bijective f := by
      constructor
      · intro s t e
        exact congrArg (fun p => p.1.2) e
      · rintro ⟨⟨p, q⟩, hp, -⟩
        replace hp : p = 1 := mem_bot.mp hp
        subst hp
        exact ⟨q, rfl⟩
    refine ⟨h, ?_, ?_⟩
    · rw [h, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]; decide
    · rw [h]
      exact isCyclic_of_surjective f hf.2
  · have hz : ∀ z : DihedralGroup 4 × QuaternionGroup 2,
        z ∈ center (DihedralGroup 4 × QuaternionGroup 2) ↔
        (z.1 = 1 ∨ z.1 = .r 2) ∧ (z.2 = 1 ∨ z.2 = .a 2) := by
      intro z
      have h1 : ∀ x : DihedralGroup 4, (∀ y, y * x = x * y) ↔ x = 1 ∨ x = .r 2 := by decide
      have h2 : ∀ x : QuaternionGroup 2, (∀ y, y * x = x * y) ↔ x = 1 ∨ x = .a 2 := by decide
      rw [center_prod_eq, Subgroup.mem_prod, mem_center_iff, mem_center_iff, h1, h2]
    have hcard : Nat.card (center (DihedralGroup 4 × QuaternionGroup 2)) = 4 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
        (Finset.univ.filter fun z : DihedralGroup 4 × QuaternionGroup 2 =>
          (z.1 = 1 ∨ z.1 = .r 2) ∧ (z.2 = 1 ∨ z.2 = .a 2))]
      · decide
      · intro z; rw [hz]; simp
    refine ⟨hz, hcard, ?_⟩
    intro hc
    obtain ⟨g, hg⟩ := hc.exists_generator
    have ho := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [hcard] at ho
    have h2 : g ^ 2 = 1 := by
      have key : ∀ z : DihedralGroup 4 × QuaternionGroup 2,
          (z.1 = 1 ∨ z.1 = .r 2) ∧ (z.2 = 1 ∨ z.2 = .a 2) → z ^ 2 = 1 := by decide
      apply Subtype.ext
      rw [SubgroupClass.coe_pow]
      exact key _ ((hz _).mp g.2)
    have := orderOf_le_of_pow_eq_one two_pos h2
    omega

/-- x.grp.cosets.centre-and-centralisers.12.solution -/
theorem centraliserNotNormal :
    (let t : Perm (Fin 3) := swap 0 1;
     let g : Perm (Fin 3) := swap 0 2;
     (∀ c : Perm (Fin 3), c ∈ centralizer {t} ↔ c = 1 ∨ c = t) ∧
     g * t * g⁻¹ = swap 1 2 ∧ g * t * g⁻¹ ∉ centralizer {t} ∧
     g⁻¹ * t * g ≠ t ∧ ¬ (centralizer {t}).Normal) ∧
    (∀ (G : Type*) [Group G] (x c g : G),
      (g * c * g⁻¹)⁻¹ = g * c⁻¹ * g⁻¹ ∧
      (g * c * g⁻¹) * x * (g * c * g⁻¹)⁻¹ = g * c * g⁻¹ * x * g * c⁻¹ * g⁻¹ ∧
      (g⁻¹ * x * g = x →
        g * c * g⁻¹ * x * g * c⁻¹ * g⁻¹ = g * c * x * c⁻¹ * g⁻¹) ∧
      (c ∈ centralizer {x} → c * x * c⁻¹ = x ∧ g * c * x * c⁻¹ * g⁻¹ = g * x * g⁻¹) ∧
      (g⁻¹ * x * g = x → g * x * g⁻¹ = g * (g⁻¹ * x * g) * g⁻¹ ∧ g * (g⁻¹ * x * g) * g⁻¹ = x)) ∧
    (∀ (G : Type*) [Group G] (x : G), (∀ g : G, g⁻¹ * x * g = x) ↔ x ∈ center G) ∧
    (∀ (G : Type*) [Group G] (x : G), x ∈ center G →
      centralizer {x} = ⊤ ∧ (centralizer {x}).Normal) ∧
    (∀ (G : Type*) [Group G] (x g : G),
      (centralizer {x}).map (MulAut.conj g).toMonoidHom = centralizer {g * x * g⁻¹}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t g
    have h1 : ∀ c : Perm (Fin 3), c * t = t * c ↔ c = 1 ∨ c = t := by simp only [t]; decide
    have h2 : g * t * g⁻¹ = swap 1 2 := by simp only [t, g]; decide
    have h3 : g * t * g⁻¹ ∉ centralizer {t} := by
      rw [mem_cent, h2]; simp only [t]; decide
    refine ⟨fun c => by rw [mem_cent, h1], h2, h3,
      by simp only [t, g]; decide, ?_⟩
    intro hn
    exact h3 (hn.conj_mem t (mem_cent.mpr rfl) g)
  · intro G _ x c g
    have i : (g * c * g⁻¹)⁻¹ = g * c⁻¹ * g⁻¹ := by group
    refine ⟨i, by rw [i]; group, ?_, ?_, ?_⟩
    · intro h
      have : g * c * g⁻¹ * x * g * c⁻¹ * g⁻¹ = g * c * (g⁻¹ * x * g) * c⁻¹ * g⁻¹ := by group
      rw [this, h]
    · intro h
      rw [mem_cent] at h
      have e : c * x * c⁻¹ = x := by rw [h, mul_inv_cancel_right]
      refine ⟨e, ?_⟩
      have : g * c * x * c⁻¹ * g⁻¹ = g * (c * x * c⁻¹) * g⁻¹ := by group
      rw [this, e]
    · intro h
      exact ⟨by rw [h], by group⟩
  · intro G _ x
    rw [mem_center_iff]
    refine forall_congr' fun g => ?_
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]
  · intro G _ x hx
    have : centralizer {x} = ⊤ := by
      rw [centralizer_eq_top_iff_subset, Set.singleton_subset_iff]; exact hx
    exact ⟨this, by rw [this]; infer_instance⟩
  · intro G _ x g
    ext y
    rw [mem_map_equiv, mem_cent, mem_cent,
      MulAut.conj_symm_apply]
    constructor
    · intro h
      have := congrArg (fun z => g * z * g⁻¹) h
      simpa [mul_assoc] using this
    · intro h
      have := congrArg (fun z => g⁻¹ * z * g) h
      simpa [mul_assoc] using this

end Arche.Lessons.Sol.L1.B34
