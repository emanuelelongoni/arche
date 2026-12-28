import Mathlib

/-!
# Worked solutions: Sylow subgroups in concrete groups

Certificates for the solutions of exercises 04, 05, 06, 07, 09, 10, 11, 12, 13 and 14 of
`x.grp.sylow.sylow-in-concrete-groups`.
-/

set_option Elab.async false

namespace Arche.Lessons.Sol.L5.C13

open Equiv Equiv.Perm Matrix

/-! ## Exercise 04 -/

abbrev GL32 := GL (Fin 3) (ZMod 2)

def u3 (x y z : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, x, y; 0, 1, z; 0, 0, 1]

def U3 : Subgroup GL32 where
  carrier := {g | ∃ x y z, (g : Matrix (Fin 3) (Fin 3) (ZMod 2)) = u3 x y z}
  one_mem' := ⟨0, 0, 0, by decide⟩
  mul_mem' := by
    rintro a b ⟨x, y, z, ha⟩ ⟨x', y', z', hb⟩
    have h : ∀ x y z x' y' z' : ZMod 2,
        u3 x y z * u3 x' y' z' = u3 (x + x') (y + y' + x * z') (z + z') := by decide
    exact ⟨_, _, _, by rw [Units.val_mul, ha, hb, h]⟩
  inv_mem' := by
    rintro a ⟨x, y, z, ha⟩
    have h : ∀ x y z : ZMod 2, u3 x y z * u3 x (y + x * z) z = 1 := by decide
    refine ⟨x, y + x * z, z, ?_⟩
    exact Units.inv_eq_of_mul_eq_one_right (by rw [ha, h])

lemma card_U3 : Nat.card U3 = 8 := by
  have hdet : ∀ x y z : ZMod 2, (u3 x y z).det ≠ 0 := by decide
  let f : ZMod 2 × ZMod 2 × ZMod 2 → U3 := fun t =>
    ⟨GeneralLinearGroup.mkOfDetNeZero _ (hdet t.1 t.2.1 t.2.2), t.1, t.2.1, t.2.2, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro s t h
      have h' : u3 s.1 s.2.1 s.2.2 = u3 t.1 t.2.1 t.2.2 :=
        congrArg (fun g : U3 => ((g : GL32) : Matrix (Fin 3) (Fin 3) (ZMod 2))) h
      have hinj : ∀ a b c d e g : ZMod 2, u3 a b c = u3 d e g → a = d ∧ b = e ∧ c = g := by decide
      obtain ⟨h1, h2, h3⟩ := hinj _ _ _ _ _ _ h'
      exact Prod.ext h1 (Prod.ext h2 h3)
    · rintro ⟨g, x, y, z, hg⟩
      exact ⟨(x, y, z), Subtype.ext (Units.ext hg.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp

lemma card_GL32 : Nat.card GL32 = 168 := by
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_three, ZMod.card]

set_option maxRecDepth 100000 in
lemma normalizer_entries : ∀ a b c d e f g h i : ZMod 2,
    let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![a, b, c; d, e, f; g, h, i]
    M.det ≠ 0 → (∃ x y z, M * u3 1 0 0 = u3 x y z * M) → (∃ x y z, M * u3 0 0 1 = u3 x y z * M) →
      ∃ x y z, M = u3 x y z := by
  decide +kernel

lemma normalizer_U3 : Subgroup.normalizer (U3 : Set GL32) = U3 := by
  refine le_antisymm (fun g hg => ?_) Subgroup.le_normalizer
  have hdet : ∀ x y z : ZMod 2, (u3 x y z).det ≠ 0 := by decide
  have key : ∀ x y z : ZMod 2, ∃ x' y' z',
      (g : Matrix (Fin 3) (Fin 3) (ZMod 2)) * u3 x y z
        = u3 x' y' z' * (g : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
    intro x y z
    have hu : GeneralLinearGroup.mkOfDetNeZero _ (hdet x y z) ∈ U3 := ⟨x, y, z, rfl⟩
    obtain ⟨x', y', z', h⟩ := (Subgroup.mem_normalizer_iff.1 hg _).1 hu
    refine ⟨x', y', z', ?_⟩
    have : g * GeneralLinearGroup.mkOfDetNeZero _ (hdet x y z)
        = (g * GeneralLinearGroup.mkOfDetNeZero _ (hdet x y z) * g⁻¹) * g := by group
    have := congrArg Units.val this
    rw [Units.val_mul, Units.val_mul, h] at this
    exact this
  have hg0 : (g : Matrix (Fin 3) (Fin 3) (ZMod 2)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have hM := eta_fin_three (g : Matrix (Fin 3) (Fin 3) (ZMod 2))
  have h1 := key 1 0 0
  have h2 := key 0 0 1
  rw [hM] at hg0 h1 h2
  obtain ⟨x, y, z, h⟩ := normalizer_entries _ _ _ _ _ _ _ _ _ hg0 h1 h2
  exact ⟨x, y, z, hM.trans h⟩

/-- `x.grp.sylow.sylow-in-concrete-groups.04.solution`. -/
theorem sol04 :
    Nat.card GL32 = 168 ∧ (∀ P : Sylow 2 GL32, Nat.card P = 8) ∧ Nat.card (Sylow 2 GL32) = 21 ∧
      (∀ P : Sylow 2 GL32, Nat.card (Subgroup.normalizer (P : Set GL32)) = 8) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac : (168 : ℕ).factorization 2 = 3 := by
    rw [show (168 : ℕ) = 2 ^ 3 * 21 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 21)]
  have hsyl : ∀ P : Sylow 2 GL32, Nat.card P = 8 := by
    intro P
    rw [P.card_eq_multiplicity, card_GL32, hfac]; norm_num
  let P0 : Sylow 2 GL32 := Sylow.ofCard U3 (by rw [card_U3, card_GL32, hfac]; norm_num)
  have hP0 : Nat.card (Subgroup.normalizer (P0 : Set GL32)) = 8 := by
    show Nat.card (Subgroup.normalizer (U3 : Set GL32)) = 8
    rw [normalizer_U3, card_U3]
  have hn : Nat.card (Sylow 2 GL32) = 21 := by
    rw [P0.card_eq_index_normalizer]
    have := (Subgroup.normalizer (P0 : Set GL32)).card_mul_index
    rw [hP0, card_GL32] at this
    omega
  refine ⟨card_GL32, hsyl, hn, fun P => ?_⟩
  have h1 := P.card_eq_index_normalizer
  have h2 := (Subgroup.normalizer (P : Set GL32)).card_mul_index
  rw [← h1, hn, card_GL32] at h2
  omega

/-! ## Exercise 05 -/

section Dihedral

open DihedralGroup

lemma r_mem_of_odd {n p : ℕ} [NeZero n] (hp : p.Prime) (hp2 : p ≠ 2) (P : Sylow p (DihedralGroup n))
    {g : DihedralGroup n} (hg : g ∈ P) : ∃ i, g = r i := by
  have : Fact p.Prime := ⟨hp⟩
  cases g with
  | r i => exact ⟨i, rfl⟩
  | sr i =>
    exfalso
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 P.isPGroup') ⟨sr i, hg⟩
    rw [Subgroup.orderOf_mk, orderOf_sr] at hk
    cases k with
    | zero => simp at hk
    | succ k =>
      have : p ∣ 2 := by rw [hk]; exact dvd_pow_self p (Nat.succ_ne_zero k)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)

lemma normal_of_odd {n p : ℕ} [NeZero n] (hp : p.Prime) (hp2 : p ≠ 2)
    (P : Sylow p (DihedralGroup n)) : (P : Subgroup (DihedralGroup n)).Normal := by
  constructor
  intro x hx g
  obtain ⟨i, rfl⟩ := r_mem_of_odd hp hp2 P hx
  cases g with
  | r j =>
    have : r j * r i * (r j)⁻¹ = r i := by
      rw [inv_r, r_mul_r, r_mul_r]; congr 1; ring
    rw [this]; exact hx
  | sr j =>
    have : sr j * r i * (sr j)⁻¹ = (r i)⁻¹ := by
      rw [inv_sr, inv_r, sr_mul_r, sr_mul_sr]; congr 1; ring
    rw [this]; exact inv_mem hx

lemma odd_card {n : ℕ} [NeZero n] (hn : Odd n) (P : Sylow 2 (DihedralGroup n)) : Nat.card P = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn0 : n ≠ 0 := NeZero.ne n
  rw [P.card_eq_multiplicity, DihedralGroup.nat_card, Nat.factorization_mul two_ne_zero hn0,
    Finsupp.add_apply, Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hn.not_two_dvd_nat]
  norm_num

lemma odd_count {n : ℕ} [NeZero n] (hn : Odd n) : Nat.card (Sylow 2 (DihedralGroup n)) = n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : ∀ i : ZMod n, Nat.card (Subgroup.zpowers (sr i)) =
      2 ^ (Nat.card (DihedralGroup n)).factorization 2 := by
    intro i
    obtain ⟨Q⟩ : Nonempty (Sylow 2 (DihedralGroup n)) := inferInstance
    rw [← Q.card_eq_multiplicity, odd_card hn Q, Nat.card_zpowers, orderOf_sr]
  let f : ZMod n → Sylow 2 (DihedralGroup n) := fun i => Sylow.ofCard _ (hcard i)
  have h2 : ∀ (P : Sylow 2 (DihedralGroup n)) (i : ZMod n), sr i ∈ P →
      (P : Subgroup (DihedralGroup n)) = Subgroup.zpowers (sr i) := by
    intro P i hi
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hi)
    rw [Nat.card_zpowers, orderOf_sr]; exact (odd_card hn P).le
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      have hmem : sr j ∈ f i := by rw [h]; exact Subgroup.mem_zpowers (sr j)
      have h' : sr j ∈ Subgroup.zpowers (sr i) := hmem
      rw [← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf, orderOf_sr] at h'
      simp [Finset.range_add_one] at h'
      rcases h' with h | h
      · exact h.symm
      · rw [DihedralGroup.one_def] at h; cases h
    · intro P
      have h2P : 2 ∣ Nat.card P := by rw [odd_card hn P]
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h2P
      have hx' : orderOf (x : DihedralGroup n) = 2 := by rw [Subgroup.orderOf_coe, hx]
      have hxP : (x : DihedralGroup n) ∈ P := x.2
      generalize (x : DihedralGroup n) = y at hx' hxP
      cases y with
      | r i =>
        exfalso
        have : orderOf (r i : DihedralGroup n) ∣ n := by
          apply orderOf_dvd_of_pow_eq_one
          rw [r_pow, ZMod.natCast_self, mul_zero, r_zero]
        rw [hx'] at this
        exact hn.not_two_dvd_nat this
      | sr i =>
        refine ⟨i, ?_⟩
        apply Sylow.ext
        exact (h2 P i hxP).symm
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_zmod]

def h12 (j : ZMod 12) : DihedralGroup 12 → Bool
  | .r i => decide (4 * i = 0)
  | .sr m => decide (4 * (m - j) = 0)

def H12 (j : ZMod 12) : Finset (DihedralGroup 12) := Finset.univ.filter fun g => h12 j g = true

lemma mem_H12 (j : ZMod 12) (g : DihedralGroup 12) : g ∈ H12 j ↔ h12 j g = true := by
  simp only [H12, Finset.mem_filter, Finset.mem_univ, true_and]

lemma D12 : (∀ P : Sylow 2 (DihedralGroup 12), Nat.card P = 8) ∧
    Nat.card (Sylow 2 (DihedralGroup 12)) = 3 ∧
    (∀ P : Sylow 2 (DihedralGroup 12), ¬ (P : Subgroup (DihedralGroup 12)).Normal) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac : (Nat.card (DihedralGroup 12)).factorization 2 = 3 := by
    rw [DihedralGroup.nat_card, show 2 * 12 = 2 ^ 3 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
  have h8 : ∀ P : Sylow 2 (DihedralGroup 12), Nat.card P = 8 := by
    intro P; rw [P.card_eq_multiplicity, hfac]; norm_num
  have hH : ∀ j : ZMod 12, ∃ H : Subgroup (DihedralGroup 12),
      (H : Set (DihedralGroup 12)) = H12 j := by
    have hm : ∀ j : ZMod 12, (1 : DihedralGroup 12) ∈ H12 j ∧
        ∀ a ∈ H12 j, ∀ b ∈ H12 j, a * b ∈ H12 j := by decide +kernel
    have hi : ∀ j : ZMod 12, ∀ a ∈ H12 j, a⁻¹ ∈ H12 j := by decide +kernel
    intro j
    exact ⟨{ carrier := H12 j, one_mem' := (hm j).1,
             mul_mem' := fun ha hb => (hm j).2 _ ha _ hb, inv_mem' := fun ha => hi j _ ha }, rfl⟩
  choose H hH using hH
  have hcH : ∀ j, Nat.card (H j) = 8 := by
    intro j
    have h : ∀ j : ZMod 12, (H12 j).card = 8 := by decide +kernel
    have : Nat.card (H j) = Nat.card (H12 j : Set (DihedralGroup 12)) := by
      rw [← hH j]; rfl
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, h]
  let S : ZMod 12 → Sylow 2 (DihedralGroup 12) := fun j =>
    Sylow.ofCard (H j) (by rw [hcH, hfac]; norm_num)
  have memS : ∀ j g, g ∈ S j ↔ g ∈ H12 j := fun j g => by
    show g ∈ (H j : Set (DihedralGroup 12)) ↔ _
    rw [hH j]; rfl
  have hex : ∀ P : Sylow 2 (DihedralGroup 12), ∃ j : ZMod 12, (j = 0 ∨ j = 1 ∨ j = 2) ∧ P = S j := by
    intro P
    have hpow : ∀ g ∈ P, g ^ 8 = 1 := by
      intro g hg
      have := pow_card_eq_one' (G := P) (x := ⟨g, hg⟩)
      rw [h8 P] at this
      exact congrArg Subtype.val this
    have hr : ∀ i : ZMod 12, r i ∈ P → 4 * i = 0 := by
      intro i hi
      have h : ∀ i : ZMod 12, (r i : DihedralGroup 12) ^ 8 = 1 → 4 * i = 0 := by decide +kernel
      exact h i (hpow _ hi)
    have hsr : ∃ m : ZMod 12, sr m ∈ P := by
      by_contra hc
      have hsub : ∀ g ∈ P, g ∈ Subgroup.zpowers (r 3 : DihedralGroup 12) := by
        intro g hg
        cases g with
        | r i =>
          have h : ∀ i : ZMod 12, 4 * i = 0 → ∃ k : Fin 4, (r i : DihedralGroup 12) = r 3 ^ (k : ℕ) := by
            decide +kernel
          obtain ⟨k, hk⟩ := h i (hr i hg)
          rw [hk]; exact pow_mem (Subgroup.mem_zpowers _) _
        | sr m => exact absurd ⟨m, hg⟩ hc
      have := Subgroup.card_le_of_le (show (P : Subgroup (DihedralGroup 12)) ≤ _ from hsub)
      have ho : orderOf (r 3 : DihedralGroup 12) = 4 := by
        rw [orderOf_r]; rfl
      rw [h8 P, Nat.card_zpowers, ho] at this
      omega
    obtain ⟨m, hm⟩ := hsr
    have h3 : ∀ m : ZMod 12, ∃ j : ZMod 12, (j = 0 ∨ j = 1 ∨ j = 2) ∧ 4 * (m - j) = 0 := by
      decide +kernel
    obtain ⟨j, hj, hmj⟩ := h3 m
    refine ⟨j, hj, Sylow.ext ?_⟩
    apply Subgroup.eq_of_le_of_card_ge
    · intro g hg
      change g ∈ S j
      rw [memS]
      cases g with
      | r i => rw [mem_H12]; exact decide_eq_true (hr i hg)
      | sr m' =>
        have h1 : r (m' - m) ∈ P := by
          rw [← sr_mul_sr]; exact mul_mem hm hg
        have h2 := hr _ h1
        rw [mem_H12]; refine decide_eq_true ?_
        linear_combination h2 + hmj
    · change Nat.card (S j) ≤ Nat.card P
      rw [h8, h8]
  have h3 : Nat.card (Sylow 2 (DihedralGroup 12)) = 3 := by
    let f : Fin 3 → Sylow 2 (DihedralGroup 12) := fun k => S ((k : ℕ) : ZMod 12)
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        have hmem : sr ((b : ℕ) : ZMod 12) ∈ f a := by
          rw [hab]
          show _ ∈ S _
          rw [memS, mem_H12]; simp [h12]
        change _ ∈ S _ at hmem
        rw [memS] at hmem
        have h : ∀ a b : Fin 3, sr ((b : ℕ) : ZMod 12) ∈ H12 ((a : ℕ) : ZMod 12) → a = b := by
          decide +kernel
        exact h a b hmem
      · intro P
        obtain ⟨j, hj, rfl⟩ := hex P
        rcases hj with rfl | rfl | rfl
        · exact ⟨0, by simp [f]⟩
        · exact ⟨1, by simp [f]⟩
        · exact ⟨2, by simp [f]⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]
  refine ⟨h8, h3, fun P hP => ?_⟩
  have := Sylow.unique_of_normal P hP
  rw [Nat.card_unique] at h3
  omega

lemma cyclic_iff {n : ℕ} (hn : 3 ≤ n) :
    (∀ p : ℕ, p.Prime → ∀ P : Sylow p (DihedralGroup n), IsCyclic P) ↔ Odd n := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro h
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨m, hm⟩ := hodd
    set z : DihedralGroup n := r (m : ZMod n) with hz
    have hmm : (m : ZMod n) + m = 0 := by
      rw [← Nat.cast_add, ← hm, ZMod.natCast_self]
    have hz1 : z ≠ 1 := by
      intro hc
      rw [hz, DihedralGroup.one_def] at hc
      have := r.inj hc
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by omega) this
      omega
    have hz2 : z * z = 1 := by rw [hz, r_mul_r, hmm, DihedralGroup.one_def]
    set t : DihedralGroup n := sr 0 with ht
    have ht2 : t * t = 1 := by rw [ht, sr_mul_self]
    have ht1 : t ≠ 1 := by rw [ht, DihedralGroup.one_def]; exact fun h => by cases h
    have hzt : z ≠ t := by rw [hz, ht]; exact fun h => by cases h
    have hcomm : Commute z t := by
      show z * t = t * z
      rw [hz, ht, r_mul_sr, sr_mul_r]
      congr 1
      rw [zero_add, zero_sub]
      exact neg_eq_of_add_eq_zero_right hmm
    let K : Subgroup (DihedralGroup n) :=
      { carrier := {1, z, t, z * t}
        one_mem' := by simp
        mul_mem' := by
          have h1 : t * z = z * t := hcomm.eq.symm
          have h2 : z * (z * t) = t := by rw [← mul_assoc, hz2, one_mul]
          have h3 : t * (z * t) = z := by rw [← mul_assoc, h1, mul_assoc, ht2, mul_one]
          have h4 : z * t * z = t := by rw [mul_assoc, h1, h2]
          have h5 : z * t * t = z := by rw [mul_assoc, ht2, mul_one]
          have h6 : z * t * (z * t) = 1 := by rw [← mul_assoc, h4, ht2]
          rintro a b ha hb
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
            simp only [one_mul, mul_one, hz2, ht2, h1, h2, h3, h4, h5, h6, true_or, or_true]
        inv_mem' := by
          have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz2
          have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
          have h1 : (z * t)⁻¹ = z * t := by rw [_root_.mul_inv_rev, hzi, hti, hcomm.eq]
          rintro a ha
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
          rcases ha with rfl | rfl | rfl | rfl <;>
            simp only [inv_one, hzi, hti, h1, true_or, or_true] }
    have hK : IsPGroup 2 K := by
      intro ⟨g, hg⟩
      refine ⟨1, Subtype.ext ?_⟩
      show g ^ 2 ^ 1 = 1
      rw [pow_one, pow_two]
      change g ∈ ({1, z, t, z * t} : Set (DihedralGroup n)) at hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · simp
      · exact hz2
      · exact ht2
      · rw [mul_assoc, ← mul_assoc t, ← hcomm.eq, mul_assoc z, ht2, mul_one, hz2]
    obtain ⟨P, hP⟩ := hK.exists_le_sylow
    have hcyc := h 2 Nat.prime_two P
    have hzP : z ∈ P := hP (show z ∈ ({1, z, t, z * t} : Set (DihedralGroup n)) by simp)
    have htP : t ∈ P := hP (show t ∈ ({1, z, t, z * t} : Set (DihedralGroup n)) by simp)
    have o : ∀ (g : DihedralGroup n) (hg : g ∈ P), g * g = 1 → g ≠ 1 →
        orderOf (⟨g, hg⟩ : P) = 2 := by
      intro g hg h2 h1
      rw [Subgroup.orderOf_mk]
      exact orderOf_eq_prime (by rw [pow_two, h2]) h1
    classical
    have : Fintype P := Fintype.ofFinite P
    have hd : 2 ∣ Fintype.card P := by
      have h := orderOf_dvd_card (x := (⟨z, hzP⟩ : P))
      rwa [o z hzP hz2 hz1] at h
    have hc := IsCyclic.card_orderOf_eq_totient (α := P) hd
    rw [Nat.totient_two] at hc
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
    have h1 : (⟨z, hzP⟩ : P) = a := by
      apply Finset.mem_singleton.1; rw [← ha]; simp [o z hzP hz2 hz1]
    have h2 : (⟨t, htP⟩ : P) = a := by
      apply Finset.mem_singleton.1; rw [← ha]; simp [o t htP ht2 ht1]
    exact hzt (congrArg Subtype.val (h1.trans h2.symm))
  · intro hodd p hp P
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      exact isCyclic_of_prime_card (p := 2) (odd_card hodd P)
    · have hle : (P : Subgroup (DihedralGroup n)) ≤ Subgroup.zpowers (r 1) := by
        intro g hg
        obtain ⟨i, rfl⟩ := r_mem_of_odd hp hp2 P hg
        refine ⟨(i.val : ℤ), ?_⟩
        simp [r_one_zpow]
      exact Subgroup.isCyclic_of_le hle

/-- `x.grp.sylow.sylow-in-concrete-groups.05.solution`. -/
theorem sol05 :
    (∀ n : ℕ, 3 ≤ n → Odd n → Nat.card (Sylow 2 (DihedralGroup n)) = n ∧
        ∀ P : Sylow 2 (DihedralGroup n), Nat.card P = 2) ∧
    (¬ (∃ P : Sylow 2 (DihedralGroup 12), (P : Subgroup (DihedralGroup 12)).Normal) ∧
        Nat.card (Sylow 2 (DihedralGroup 12)) = 3 ∧
        ∀ P : Sylow 2 (DihedralGroup 12), Nat.card P = 8) ∧
    (∀ n : ℕ, 3 ≤ n →
        ((∀ p : ℕ, p.Prime → ∀ P : Sylow p (DihedralGroup n), IsCyclic P) ↔ Odd n)) ∧
    (∀ n p : ℕ, 3 ≤ n → p.Prime → Odd p → p ∣ n →
        ∀ P : Sylow p (DihedralGroup n), (P : Subgroup (DihedralGroup n)).Normal) := by
  refine ⟨fun n hn hodd => ?_, ⟨fun ⟨P, hP⟩ => D12.2.2 P hP, D12.2.1, D12.1⟩,
    fun n hn => cyclic_iff hn, fun n p hn hp hodd _ P => ?_⟩
  · have : NeZero n := ⟨by omega⟩
    exact ⟨odd_count hodd, odd_card hodd⟩
  · have : NeZero n := ⟨by omega⟩
    refine normal_of_odd hp ?_ P
    rintro rfl
    exact absurd hodd (by decide)

end Dihedral

/-! ## Exercise 06 -/

/-- `x.grp.sylow.sylow-in-concrete-groups.06.solution`. -/
theorem sol06 (p n : ℕ) (hp : p.Prime) (P : Sylow p (Perm (Fin n))) (hc : IsCyclic P) :
    Nat.card P = 1 ∨ Nat.card P = p := by
  have : Fact p.Prime := ⟨hp⟩
  set e := (Nat.card (Perm (Fin n))).factorization p with he
  have hP : Nat.card P = p ^ e := P.card_eq_multiplicity
  rcases Nat.lt_or_ge e 2 with h | h
  · interval_cases e
    · left; simpa using hP
    · right; simpa using hP
  exfalso
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
  set σ : Perm (Fin n) := g.1 with hσ
  have hord : orderOf σ = p ^ e := by rw [hσ, Subgroup.orderOf_coe, hg, hP]
  have hpn : p ^ e ≤ n := by
    by_contra hlt
    have hdvd : σ.cycleType.lcm ∣ p ^ (e - 1) := by
      rw [Multiset.lcm_dvd]
      intro c hc'
      have h1 : c ∣ p ^ e := by
        rw [← hord, ← lcm_cycleType]; exact Multiset.dvd_lcm hc'
      obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).1 h1
      have h2 : p ^ k ≤ n := by
        have := (le_card_support_of_mem_cycleType hc').trans (Finset.card_le_univ _)
        simpa using this
      have : k ≠ e := by rintro rfl; exact hlt h2
      exact pow_dvd_pow p (by omega)
    rw [lcm_cycleType, hord, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hdvd
    omega
  have hp2 : p ^ 2 ≤ n := (Nat.pow_le_pow_right hp.pos h).trans hpn
  have hm : n / p + 1 ≤ e := by
    have h1 : e = multiplicity p n.factorial := by
      rw [Nat.multiplicity_eq_factorization hp, he, Nat.card_perm,
        Nat.card_fin]
    have h2 : 2 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hp2
    rw [h1, multiplicity_factorial (p := p) (b := Nat.log p n + 1) (Nat.lt_succ_self _)]
    have h3 : ∑ i ∈ ({1, 2} : Finset ℕ), n / p ^ i ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i := by
      apply Finset.sum_le_sum_of_subset
      intro i hi
      simp at hi ⊢
      omega
    rw [Finset.sum_pair (by norm_num), pow_one] at h3
    have h4 : 1 ≤ n / p ^ 2 := (Nat.one_le_div_iff (pow_pos hp.pos _)).2 hp2
    omega
  have h5 : n < p * (n / p + 1) := Nat.lt_mul_div_succ n hp.pos
  have h6 : n / p + 1 ≤ p ^ (n / p) := Nat.lt_pow_self hp.one_lt
  have h7 : p * (n / p + 1) ≤ p ^ e :=
    calc p * (n / p + 1) ≤ p * p ^ (n / p) := Nat.mul_le_mul_left _ h6
      _ = p ^ (n / p + 1) := by rw [pow_succ']
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos hm
  omega

/-! ## Exercise 07 -/

lemma sylowSp (p : ℕ) (hp : p.Prime) :
    (∀ P : Sylow p (Perm (Fin p)), Nat.card P = p) ∧
    (∀ σ : Perm (Fin p), orderOf σ = p ↔ σ.cycleType = {p}) ∧
    Nat.card {σ : Perm (Fin p) // orderOf σ = p} = (p - 1).factorial ∧
    (∀ P : Sylow p (Perm (Fin p)), Nat.card {x : P // orderOf x = p} = p - 1) ∧
    (∀ P Q : Sylow p (Perm (Fin p)), P ≠ Q →
      (P : Subgroup (Perm (Fin p))) ⊓ (Q : Subgroup (Perm (Fin p))) = ⊥) ∧
    Nat.card (Sylow p (Perm (Fin p))) = (p - 2).factorial := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hfac : (Nat.card (Perm (Fin p))).factorization p = 1 := by
    rw [Nat.card_perm, Nat.card_fin, ← Nat.mul_factorial_pred hp.ne_zero,
      Nat.factorization_mul hp.ne_zero (Nat.factorial_ne_zero _), Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd]
    rw [hp.dvd_factorial]; omega
  have hC : ∀ P : Sylow p (Perm (Fin p)), Nat.card P = p := by
    intro P; rw [P.card_eq_multiplicity, hfac, pow_one]
  have hB : ∀ σ : Perm (Fin p), orderOf σ = p ↔ σ.cycleType = {p} := by
    intro σ
    constructor
    · intro h
      have hcyc : σ.IsCycle := by
        apply isCycle_of_prime_order (by rw [h]; exact hp)
        refine lt_of_le_of_lt (Finset.card_le_univ _) ?_
        rw [Fintype.card_fin, h]; omega
      rw [hcyc.cycleType, ← hcyc.orderOf, h]
    · intro h
      rw [← lcm_cycleType, h, Multiset.lcm_singleton, normalize_eq]
  have hcount : Nat.card {σ : Perm (Fin p) // orderOf σ = p} = (p - 1).factorial := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hB), Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_of_cycleType_singleton hp2 (by simp), Fintype.card_fin, Nat.choose_self, mul_one]
  have hD : ∀ P : Sylow p (Perm (Fin p)), Nat.card {x : P // orderOf x = p} = p - 1 := by
    intro P
    classical
    have : Fintype P := Fintype.ofFinite P
    have hc : Fintype.card P = p := by rw [← Nat.card_eq_fintype_card, hC]
    have : IsCyclic P := isCyclic_of_prime_card (p := p) (hC P)
    have := IsCyclic.card_orderOf_eq_totient (α := P) (d := p) (by rw [hc])
    rw [Nat.totient_prime hp] at this
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    convert this
  have hgen : ∀ (P : Sylow p (Perm (Fin p))) (x : Perm (Fin p)), x ∈ P → x ≠ 1 →
      (P : Subgroup (Perm (Fin p))) = Subgroup.zpowers x := by
    intro P x hx h1
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hx)
    have hd : orderOf x ∣ p := by
      have := orderOf_dvd_natCard (⟨x, hx⟩ : P)
      rw [Subgroup.orderOf_mk] at this
      exact this.trans (dvd_of_eq (hC P))
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) h1
    · rw [Nat.card_zpowers, h]; exact (hC P).le
  have hint : ∀ P Q : Sylow p (Perm (Fin p)), P ≠ Q →
      (P : Subgroup (Perm (Fin p))) ⊓ (Q : Subgroup (Perm (Fin p))) = ⊥ := by
    intro P Q hPQ
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    by_contra h1
    exact hPQ (Sylow.ext ((hgen P x hx.1 h1).trans (hgen Q x hx.2 h1).symm))
  refine ⟨hC, hB, hcount, hD, hint, ?_⟩
  have key : Nat.card {σ : Perm (Fin p) // orderOf σ = p}
      = Nat.card (Sylow p (Perm (Fin p))) * (p - 1) := by
    have hex : ∀ σ : {σ : Perm (Fin p) // orderOf σ = p},
        ∃ P : Sylow p (Perm (Fin p)), σ.1 ∈ P := by
      intro σ
      have : IsPGroup p (Subgroup.zpowers σ.1) :=
        IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, σ.2, pow_one])
      obtain ⟨P, hP⟩ := this.exists_le_sylow
      exact ⟨P, hP (Subgroup.mem_zpowers _)⟩
    choose f hf using hex
    have hfib : ∀ P, Nat.card {σ // f σ = P} = p - 1 := by
      intro P
      rw [← hD P]
      apply Nat.card_congr
      refine
        { toFun := fun σ => ⟨⟨σ.1.1, by have := hf σ.1; rwa [σ.2] at this⟩, by rw [Subgroup.orderOf_mk]; exact σ.1.2⟩
          invFun := fun x => ⟨⟨x.1.1, by rw [Subgroup.orderOf_coe]; exact x.2⟩, ?_⟩
          left_inv := fun σ => rfl
          right_inv := fun x => rfl }
      have h1 : (x.1 : Perm (Fin p)) ≠ 1 := by
        intro h
        have : orderOf (x.1 : Perm (Fin p)) = p := by rw [Subgroup.orderOf_coe]; exact x.2
        rw [h, orderOf_one] at this
        omega
      by_contra hne
      have := hint _ _ hne
      rw [Subgroup.eq_bot_iff_forall] at this
      exact h1 (this _ ⟨hf _, x.1.2⟩)
    have : Fintype (Sylow p (Perm (Fin p))) := Fintype.ofFinite _
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma, Finset.sum_congr rfl
      (fun P _ => hfib P), Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      smul_eq_mul]
  rw [hcount, ← Nat.mul_factorial_pred (show p - 1 ≠ 0 by omega), mul_comm] at key
  have := Nat.eq_of_mul_eq_mul_right (show 0 < p - 1 by omega) key
  rw [← this]; congr 1

/-- `x.grp.sylow.sylow-in-concrete-groups.07.solution`. -/
theorem sol07 (p : ℕ) (hp : p.Prime) :
    -- C
    (∀ P : Sylow p (Perm (Fin p)), Nat.card P = p) ∧
    -- B
    (∀ P : Sylow p (Perm (Fin p)), ∃ σ : Perm (Fin p), orderOf σ = p ∧
        (P : Subgroup (Perm (Fin p))) = Subgroup.zpowers σ) ∧
    (∀ σ : Perm (Fin p), orderOf σ = p ↔ σ.cycleType = {p}) ∧
    Nat.card {σ : Perm (Fin p) // σ.cycleType = {p}} = (p - 1).factorial ∧
    -- D
    (∀ P : Sylow p (Perm (Fin p)), Nat.card {x : P // orderOf x = p} = p - 1) ∧
    (∀ P Q : Sylow p (Perm (Fin p)), P ≠ Q →
      (P : Subgroup (Perm (Fin p))) ⊓ (Q : Subgroup (Perm (Fin p))) = ⊥) ∧
    -- A, E, F
    Nat.card (Sylow p (Perm (Fin p))) = (p - 2).factorial ∧
    (p - 2).factorial ≡ 1 [MOD p] ∧
    ((p - 1).factorial : ZMod p) = -1 ∧
    -- G
    (∀ P : Sylow p (Perm (Fin p)),
        Nat.card (Subgroup.normalizer (P : Set (Perm (Fin p)))) = p * (p - 1)) ∧
    (3 ≤ p → p < p * (p - 1) ∧ Nat.card (Sylow p (Perm (Fin p))) ≠ (p - 1).factorial) ∧
    (p = 2 → p * (p - 1) = p ∧ (p - 1).factorial = (p - 2).factorial) ∧
    -- H
    (∀ a : ℕ, a.Coprime p → a ^ (p - 1) ≡ 1 [MOD p]) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  obtain ⟨hC, hB, hcount, hD, hint, hA⟩ := sylowSp p hp
  have hE : (p - 2).factorial ≡ 1 [MOD p] := by
    rw [← hA]; exact card_sylow_modEq_one p (Perm (Fin p))
  have h1 : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
    rw [← Nat.mul_factorial_pred (show p - 1 ≠ 0 by omega)]; congr 1
  refine ⟨hC, fun P => ?_, hB, ?_, hD, hint, hA, hE, ?_, fun P => ?_, fun h3 => ?_, ?_, ?_⟩
  · have : IsCyclic P := isCyclic_of_prime_card (p := p) (hC P)
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
    have ho : orderOf (g : Perm (Fin p)) = p := by rw [Subgroup.orderOf_coe, hg, hC]
    refine ⟨g, ho, ?_⟩
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 g.2)
    rw [Nat.card_zpowers, ho]; exact (hC P).le
  · rw [← hcount]; exact Nat.card_congr (Equiv.subtypeEquivRight fun σ => (hB σ).symm)
  · have h2 : (((p - 2).factorial : ℕ) : ZMod p) = 1 := by
      rw [← Nat.cast_one]; exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hE
    rw [h1, Nat.cast_mul, h2, mul_one, Nat.cast_sub (by omega), ZMod.natCast_self]
    simp
  · have h2 := (Subgroup.normalizer (P : Set (Perm (Fin p)))).card_mul_index
    rw [← P.card_eq_index_normalizer, hA, Nat.card_perm, Nat.card_fin,
      ← Nat.mul_factorial_pred hp.ne_zero, h1, ← mul_assoc] at h2
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h2
  · constructor
    · calc p = p * 1 := (mul_one p).symm
        _ < p * (p - 1) := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
    · rw [hA, h1]
      intro h
      have : 1 * (p - 2).factorial < (p - 1) * (p - 2).factorial :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
      omega
  · rintro rfl; exact ⟨rfl, rfl⟩
  · intro a ha
    have := Nat.ModEq.pow_totient ha
    rwa [Nat.totient_prime hp] at this

/-! ## Exercise 09 -/

/-- `x.grp.sylow.sylow-in-concrete-groups.09.solution`. -/
theorem sol09 (p n r : ℕ) (hp : 2 ≤ p) (a : ℕ → ℕ) (ha : ∀ j, a j ≤ p - 1)
    (hn : n = ∑ j ∈ Finset.range (r + 1), a j * p ^ j) :
    (∀ i, 1 ≤ i → n / p ^ i = ∑ j ∈ Finset.Ico i (r + 1), a j * p ^ (j - i)) ∧
    ∀ b, r < b → (∑ i ∈ Finset.Ico 1 b, n / p ^ i) * (p - 1) = n - ∑ j ∈ Finset.range (r + 1), a j := by
  have hp0 : 0 < p := by omega
  have low : ∀ i, ∑ j ∈ Finset.range i, a j * p ^ j < p ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h1 : a i * p ^ i ≤ (p - 1) * p ^ i := Nat.mul_le_mul_right _ (ha i)
      have h2 : (p - 1) * p ^ i + p ^ i = p ^ i * p := by
        rw [Nat.sub_mul, one_mul, mul_comm (p ^ i)]
        exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp0)
      omega
  have step : ∀ i, n / p ^ i = ∑ j ∈ Finset.Ico i (r + 1), a j * p ^ (j - i) := by
    intro i
    rcases le_or_gt i (r + 1) with h | h
    · have split : n = (∑ j ∈ Finset.range i, a j * p ^ j)
          + p ^ i * ∑ j ∈ Finset.Ico i (r + 1), a j * p ^ (j - i) := by
        rw [hn, ← Finset.sum_range_add_sum_Ico _ h, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.1 hj).1]
      conv_lhs => rw [split]
      rw [Nat.add_mul_div_left _ _ (pow_pos hp0 _), Nat.div_eq_of_lt (low i), zero_add]
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      apply Nat.div_eq_of_lt
      rw [hn]
      exact (low (r + 1)).trans_le (Nat.pow_le_pow_right hp0 h.le)
  refine ⟨fun i _ => step i, fun b hb => ?_⟩
  have swap : ∑ i ∈ Finset.Ico 1 b, n / p ^ i
      = ∑ j ∈ Finset.range (r + 1), a j * ∑ k ∈ Finset.range j, p ^ k := by
    simp_rw [step, Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.range (r + 1)) (s' := fun j => Finset.Ico 1 (j + 1))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      rw [← Finset.sum_range_reflect (fun k => a j * p ^ k)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      congr 2; omega
    · intro i j
      simp only [Finset.mem_Ico, Finset.mem_range]
      omega
  have each : ∀ j, a j * (∑ k ∈ Finset.range j, p ^ k) * (p - 1) + a j = a j * p ^ j := by
    intro j
    have : (∑ k ∈ Finset.range j, p ^ k) * (p - 1) + 1 = p ^ j := by
      have h := geom_sum_mul_add (p - 1) j
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    rw [← this]; ring
  have total : (∑ i ∈ Finset.Ico 1 b, n / p ^ i) * (p - 1) + ∑ j ∈ Finset.range (r + 1), a j = n := by
    rw [swap, Finset.sum_mul, ← Finset.sum_add_distrib]
    conv_rhs => rw [hn]
    exact Finset.sum_congr rfl fun j _ => each j
  omega

/-! ## Exercise 10 -/

lemma mem_sylow_iff_order {G : Type*} [Group G] [Finite G] (g : G) :
    (∃ p, p.Prime ∧ ∃ P : Sylow p G, g ∈ P) ↔ ∃ p k : ℕ, p.Prime ∧ orderOf g = p ^ k := by
  constructor
  · rintro ⟨p, hp, P, hg⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 P.isPGroup') ⟨g, hg⟩
    rw [Subgroup.orderOf_mk] at hk
    exact ⟨p, k, hp, hk⟩
  · rintro ⟨p, k, hp, hk⟩
    have : Fact p.Prime := ⟨hp⟩
    have : IsPGroup p (Subgroup.zpowers g) := IsPGroup.of_card (by rw [Nat.card_zpowers, hk])
    obtain ⟨P, hP⟩ := this.exists_le_sylow
    exact ⟨p, hp, P, hP (Subgroup.mem_zpowers _)⟩

lemma not_prime_pow_six : ¬ ∃ p k : ℕ, p.Prime ∧ 6 = p ^ k := by
  rintro ⟨p, k, hp, h⟩
  have h2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (n := k) (h ▸ by norm_num)
  have h3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (n := k) (h ▸ by norm_num)
  have e2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
  have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3
  omega

lemma neg_order_six (g : GL (Fin 2) (ZMod 3)) (hg : orderOf g = 3) : orderOf (-g) = 6 := by
  have h3 : g ^ 3 = 1 := by
    have := pow_orderOf_eq_one g
    rwa [hg] at this
  have h2 : g ^ 2 ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hg] at this; omega
  have hI : (-1 : GL (Fin 2) (ZMod 3)) ≠ 1 := by
    intro h
    have h' := congrArg (fun u : GL (Fin 2) (ZMod 3) => (u : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0) h
    simp only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq] at h'
    exact absurd h' (by decide)
  refine orderOf_eq_of_pow_and_pow_div_prime (n := 6) ?_ ?_
  · have e6 : (-g) ^ 6 = g ^ 6 := Even.neg_pow (by decide) g
    rw [e6]
    exact (pow_mul g 3 2).trans (by rw [h3, one_pow])
  · intro q hq hq6
    have : q ≤ 6 := Nat.le_of_dvd (by norm_num) hq6
    have hq' : q = 2 ∨ q = 3 := by
      interval_cases q <;> first | omega | (norm_num at hq)
    rcases hq' with rfl | rfl
    · rw [show 6 / 2 = 3 from rfl, Odd.neg_pow (by decide), h3]; exact hI
    · rw [show 6 / 3 = 2 from rfl, Even.neg_pow (by decide)]; exact h2

set_option maxRecDepth 100000 in
/-- `x.grp.sylow.sylow-in-concrete-groups.10.solution`. -/
theorem sol10 :
    (∀ g : alternatingGroup (Fin 5), ∃ p, p.Prime ∧ ∃ P : Sylow p (alternatingGroup (Fin 5)), g ∈ P) ∧
    ¬ (∀ g : Perm (Fin 6), ∃ p, p.Prime ∧ ∃ P : Sylow p (Perm (Fin 6)), g ∈ P) ∧
    ¬ (∀ g : GL (Fin 2) (ZMod 3), ∃ p, p.Prime ∧ ∃ P : Sylow p (GL (Fin 2) (ZMod 3)), g ∈ P) ∧
    (∀ g : GL (Fin 2) (ZMod 3), orderOf g = 3 → orderOf (-g) = 6) := by
  refine ⟨fun g => ?_, fun h => ?_, fun h => ?_, neg_order_six⟩
  · rw [mem_sylow_iff_order]
    have key : ∀ σ : Perm (Fin 5), sign σ = 1 → σ ^ 2 = 1 ∨ σ ^ 3 = 1 ∨ σ ^ 5 = 1 := by
      decide +kernel
    have hg := key g.1 (mem_alternatingGroup.1 g.2)
    have aux : ∀ p : ℕ, p.Prime → g.1 ^ p = 1 → ∃ p k : ℕ, p.Prime ∧ orderOf g = p ^ k := by
      intro p hp h
      have h' : g ^ p = 1 := Subtype.ext h
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).1
        (show orderOf g ∣ p ^ 1 by rw [pow_one]; exact orderOf_dvd_of_pow_eq_one h')
      exact ⟨p, k, hp, hk⟩
    rcases hg with h | h | h
    · exact aux 2 Nat.prime_two h
    · exact aux 3 Nat.prime_three h
    · exact aux 5 Nat.prime_five h
  · have := h (c[0, 1] * c[2, 3, 4])
    rw [mem_sylow_iff_order] at this
    have ho : orderOf (c[0, 1] * c[2, 3, 4] : Perm (Fin 6)) = 6 := by
      refine orderOf_eq_of_pow_and_pow_div_prime (n := 6) ?_ ?_
      · decide +kernel
      · intro q hq hq6
        have : q ≤ 6 := Nat.le_of_dvd (by norm_num) hq6
        have hq' : q = 2 ∨ q = 3 := by
          interval_cases q <;> first | omega | (norm_num at hq)
        rcases hq' with rfl | rfl <;> decide +kernel
    rw [ho] at this
    exact not_prime_pow_six this
  · have hdet : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)).det ≠ 0 := by
      rw [det_fin_two_of]; decide
    set u := GeneralLinearGroup.mkOfDetNeZero _ hdet with hu
    have hu3 : orderOf u = 3 := by
      apply orderOf_eq_prime
      · apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 3 = 1
        decide
      · intro h1
        have : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 1 := congrArg Units.val h1
        exact absurd this (by decide)
    have := h (-u)
    rw [mem_sylow_iff_order, neg_order_six u hu3] at this
    exact not_prime_pow_six this

/-! ## Exercise 11 -/

section Sn

variable {p n : ℕ}

lemma fac_small (hp : p.Prime) (hn : n < p ^ 2) :
    (Nat.card (Perm (Fin n))).factorization p = n / p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_perm, Nat.card_fin, ← Nat.multiplicity_eq_factorization hp,
    multiplicity_factorial (p := p) (b := 2)]
  · rw [show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton, pow_one]
  · rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact Nat.log_lt_of_lt_pow h.ne' hn

lemma cycles_sylow (hp : p.Prime) (hn : n < p ^ 2) (c : Fin (n / p) → Perm (Fin n))
    (hc : ∀ t, (c t).IsCycle) (ho : ∀ t, orderOf (c t) = p)
    (hd : Pairwise fun s t => (c s).Disjoint (c t)) :
    (∃ P : Sylow p (Perm (Fin n)), (P : Subgroup (Perm (Fin n))) = Subgroup.closure (Set.range c)) ∧
    Nonempty (Subgroup.closure (Set.range c) ≃* (Fin (n / p) → Multiplicative (ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  have hcomm : Pairwise fun s t => ∀ x y : Perm (Fin n),
      x ∈ Subgroup.zpowers (c s) → y ∈ Subgroup.zpowers (c t) → Commute x y := by
    rintro s t hst x y ⟨i, rfl⟩ ⟨j, rfl⟩
    exact (hd hst).commute.zpow_zpow i j
  set φ := Subgroup.noncommPiCoprod hcomm with hφ
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro f hf
    funext t
    have hfix : ∀ x, c t x ≠ x → (f t : Perm (Fin n)) x = x := by
      intro x hx
      have hsplit : f = Pi.mulSingle t (f t) * Function.update f t 1 := by
        funext s
        by_cases h : s = t
        · subst h; simp
        · simp [h]
      have h1 : φ (Function.update f t 1) x = x := by
        rw [hφ, Subgroup.noncommPiCoprod_apply]
        refine Finset.noncommProd_induction _ _ _ (fun σ : Perm (Fin n) => σ x = x) ?_ rfl ?_
        · intro a b ha hb; simp [Perm.mul_apply, ha, hb]
        · intro s _
          by_cases h : s = t
          · subst h; simp
          · rw [Function.update_of_ne h]
            obtain ⟨i, hi⟩ := (f s).2
            rw [← hi]
            have : (c s) x = x := (hd h x).resolve_right hx
            exact zpow_apply_eq_self_of_apply_eq_self this i
      rw [hsplit, map_mul] at hf
      have h2 := congrArg (fun σ : Perm (Fin n) => σ x) hf
      simp only [Perm.mul_apply, h1, Perm.one_apply] at h2
      rw [hφ, Subgroup.noncommPiCoprod_mulSingle] at h2
      exact h2
    apply Subtype.ext
    obtain ⟨i, hi⟩ := (f t).2
    apply Equiv.ext
    intro x
    by_cases hx : c t x = x
    · rw [← hi]; exact zpow_apply_eq_self_of_apply_eq_self hx i
    · exact hfix x hx
  have hrange : φ.range = Subgroup.closure (Set.range c) := by
    rw [hφ, Subgroup.noncommPiCoprod_range, ← Set.iUnion_singleton_eq_range, Subgroup.closure_iUnion]
    simp [Subgroup.zpowers_eq_closure]
  have e1 : (∀ t, Subgroup.zpowers (c t)) ≃* Subgroup.closure (Set.range c) :=
    (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)
  have e2 : ∀ t, Subgroup.zpowers (c t) ≃* Multiplicative (ZMod p) := fun t =>
    (zmodCyclicMulEquiv (G := Subgroup.zpowers (c t)) inferInstance).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr (by rw [Nat.card_zpowers, ho])).toAddEquiv)
  have e : Subgroup.closure (Set.range c) ≃* (Fin (n / p) → Multiplicative (ZMod p)) :=
    e1.symm.trans (MulEquiv.piCongrRight e2)
  refine ⟨?_, ⟨e⟩⟩
  have hcard : Nat.card (Subgroup.closure (Set.range c))
      = p ^ (Nat.card (Perm (Fin n))).factorization p := by
    rw [Nat.card_congr e.toEquiv, fac_small hp hn, Nat.card_fun, Nat.card_fin]
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨Sylow.ofCard _ hcard, rfl⟩

lemma cycles_exist (hp : p.Prime) : ∃ c : Fin (n / p) → Perm (Fin n),
    (∀ t, (c t).IsCycle) ∧ (∀ t, orderOf (c t) = p) ∧ Pairwise fun s t => (c s).Disjoint (c t) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 := hp.two_le
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  obtain ⟨ι⟩ : Nonempty (Fin (n / p) × ZMod p ↪ Fin n) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin]
    exact Nat.div_mul_le_self n p
  let g : Fin (n / p) → Perm (Fin (n / p) × ZMod p) := fun t =>
    Equiv.prodShear (Equiv.refl _) (fun s => Equiv.addRight (if s = t then 1 else 0))
  have gapp : ∀ t x, g t x = (x.1, x.2 + if x.1 = t then 1 else 0) := fun t x => rfl
  let c : Fin (n / p) → Perm (Fin n) := fun t => (g t).viaFintypeEmbedding ι
  have himg : ∀ t a, c t (ι a) = ι (g t a) := fun t a => viaFintypeEmbedding_apply_image _ _ _
  have hout : ∀ t x, x ∉ Set.range ι → c t x = x := fun t x h =>
    viaFintypeEmbedding_apply_notMem_range _ _ h
  have hdis : Pairwise fun s t => (c s).Disjoint (c t) := by
    intro s t hst x
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hx
      by_cases h : a.1 = s
      · right
        have : a.1 ≠ t := h ▸ hst
        rw [himg, gapp, if_neg this, add_zero]
      · left
        rw [himg, gapp, if_neg h, add_zero]
    · left; exact hout s x hx
  have hgne : ∀ t, g t ≠ 1 := by
    intro t h
    have := congrArg (fun σ : Perm (Fin (n / p) × ZMod p) => (σ (t, 0)).2) h
    simp [gapp] at this
  have hgp : ∀ t, g t ^ p = 1 := by
    intro t
    have : ∀ (k : ℕ) x, (g t ^ k) x = (x.1, x.2 + if x.1 = t then (k : ZMod p) else 0) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ, Perm.mul_apply, ih, gapp]
        by_cases h : x.1 = t <;> simp [h]; ring
    apply Equiv.ext
    intro x
    rw [this]; simp
  have hog : ∀ t, orderOf (g t) = p := by
    intro t
    have : Fact p.Prime := ⟨hp⟩
    exact orderOf_eq_prime (hgp t) (hgne t)
  have hoc : ∀ t, orderOf (c t) = p := by
    intro t
    have : c t = Equiv.Perm.viaEmbeddingHom ι (g t) := by
      apply Equiv.ext
      intro x
      rw [viaEmbeddingHom_apply]
      by_cases hx : x ∈ Set.range ι
      · obtain ⟨a, rfl⟩ := hx
        rw [himg, viaEmbedding_apply]
      · rw [hout t x hx, viaEmbedding_apply_of_notMem _ _ _ hx]
    rw [this, orderOf_injective _ (viaEmbeddingHom_injective ι), hog]
  refine ⟨c, fun t => ?_, hoc, hdis⟩
  apply isCycle_of_prime_order (by rw [hoc]; exact hp)
  have hsub : (c t).support ⊆ Finset.univ.image (fun a : ZMod p => ι (t, a)) := by
    intro x hx
    replace hx := Equiv.Perm.mem_support.1 hx
    by_cases h : x ∈ Set.range ι
    · obtain ⟨⟨s, a⟩, rfl⟩ := h
      by_cases hs : s = t
      · subst hs; simp
      · exact absurd (by rw [himg, gapp, if_neg hs, add_zero]) hx
    · exact absurd (hout t x h) hx
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_univ, ZMod.card] at this
  refine lt_of_le_of_lt (le_of_eq_of_le (by congr) this) ?_
  rw [hoc]; omega

lemma nonabelian (hp : p.Prime) (hn : p ^ 2 ≤ n) (P : Sylow p (Perm (Fin n))) :
    ¬ ∀ a ∈ P, ∀ b ∈ P, a * b = b * a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : Fact p.Prime := ⟨hp⟩
  let W : Subgroup (Perm (ZMod p × ZMod p)) :=
    { carrier := {g | ∃ (u : ZMod p) (f : ZMod p → ZMod p), ∀ x, g x = (x.1 + u, x.2 + f x.1)}
      one_mem' := ⟨0, 0, fun x => by simp⟩
      mul_mem' := by
        rintro a b ⟨u, f, ha⟩ ⟨v, g, hb⟩
        refine ⟨v + u, fun y => g y + f (y + v), fun x => ?_⟩
        rw [Perm.mul_apply, hb, ha]
        exact Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
      inv_mem' := by
        rintro a ⟨u, f, ha⟩
        refine ⟨-u, fun y => -f (y - u), fun x => ?_⟩
        apply a.injective
        rw [show a (a⁻¹ x) = x from a.apply_symm_apply x, ha]
        refine Prod.ext (by simp) ?_
        simp [← sub_eq_add_neg] }
  have hW : IsPGroup p W := by
    rintro ⟨g, u, f, hg⟩
    refine ⟨2, Subtype.ext ?_⟩
    show g ^ p ^ 2 = 1
    have hpow : ∀ (k : ℕ) x, (g ^ k) x
        = (x.1 + k * u, x.2 + ∑ i ∈ Finset.range k, f (x.1 + i * u)) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Perm.mul_apply, ih, hg, Finset.sum_range_succ]
        refine Prod.ext ?_ ?_
        · push_cast; ring
        · simp only; ring
    have h1 : ∀ x, (g ^ p) x = (x.1, x.2 + ∑ i ∈ Finset.range p, f (x.1 + i * u)) := by
      intro x; rw [hpow]; simp
    have h2 : ∀ (k : ℕ) x, ((g ^ p) ^ k) x
        = (x.1, x.2 + k * ∑ i ∈ Finset.range p, f (x.1 + i * u)) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Perm.mul_apply, ih, h1]
        refine Prod.ext rfl ?_
        push_cast; ring
    apply Equiv.ext
    intro x
    rw [pow_two, pow_mul, h2]; simp
  obtain ⟨ι⟩ : Nonempty (ZMod p × ZMod p ↪ Fin n) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, ← pow_two]; exact hn
  let c : Perm (ZMod p × ZMod p) := Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _)
  let d : Perm (ZMod p × ZMod p) :=
    Equiv.prodShear (Equiv.refl _) (fun a => Equiv.addRight (if a = 0 then 1 else 0))
  have hc : c ∈ W := ⟨1, 0, fun x => by rw [Pi.zero_apply, add_zero]; rfl⟩
  have hd : d ∈ W := ⟨0, fun a => if a = 0 then 1 else 0, fun x => by
    rw [add_zero]; rfl⟩
  have hcd : c * d ≠ d * c := by
    intro h
    have := congrArg (fun σ : Perm (ZMod p × ZMod p) => (σ (0, 0)).2) h
    simp [c, d, Perm.mul_apply] at this
  have hQ : IsPGroup p (W.map (viaEmbeddingHom ι)) := hW.map _
  obtain ⟨R, hR⟩ := hQ.exists_le_sylow
  intro hab
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Perm (Fin n)) P R
  have mem : ∀ w ∈ W, g⁻¹ * viaEmbeddingHom ι w * g ∈ P := by
    intro w hw
    have h1 : viaEmbeddingHom ι w ∈ R := hR (Subgroup.mem_map_of_mem _ hw)
    rw [← hg] at h1
    change viaEmbeddingHom ι w ∈ ((g • P : Sylow p (Perm (Fin n))) : Subgroup (Perm (Fin n))) at h1
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h1
    have h2 : g⁻¹ * viaEmbeddingHom ι w * g ∈ (P : Subgroup (Perm (Fin n))) := by
      simpa [MulAut.smul_def, MulAut.conj_inv_apply] using h1
    exact h2
  have h := hab _ (mem c hc) _ (mem d hd)
  have e : ∀ x y : Perm (Fin n), (g⁻¹ * x * g) * (g⁻¹ * y * g) = g⁻¹ * (x * y) * g := by
    intro x y; group
  rw [e, e] at h
  have h' := mul_left_cancel (mul_right_cancel h)
  rw [← map_mul, ← map_mul] at h'
  exact hcd (viaEmbeddingHom_injective ι h')

/-- `x.grp.sylow.sylow-in-concrete-groups.11.solution`. -/
theorem sol11 (p n : ℕ) (hp : p.Prime) :
    (n < p ^ 2 →
      (∃ c : Fin (n / p) → Perm (Fin n), (∀ t, (c t).IsCycle) ∧ (∀ t, orderOf (c t) = p) ∧
          Pairwise fun s t => (c s).Disjoint (c t)) ∧
      ∀ c : Fin (n / p) → Perm (Fin n), (∀ t, (c t).IsCycle) → (∀ t, orderOf (c t) = p) →
        (Pairwise fun s t => (c s).Disjoint (c t)) →
        (∃ P : Sylow p (Perm (Fin n)),
            (P : Subgroup (Perm (Fin n))) = Subgroup.closure (Set.range c)) ∧
        Nonempty (Subgroup.closure (Set.range c) ≃* (Fin (n / p) → Multiplicative (ZMod p)))) ∧
    (p ^ 2 ≤ n → ∀ P : Sylow p (Perm (Fin n)), ¬ ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) ∧
    ((∀ P : Sylow p (Perm (Fin n)), ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) ↔ n < p ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun hn => ⟨cycles_exist hp, fun c hc ho hd => cycles_sylow hp hn c hc ho hd⟩,
    fun hn P => nonabelian hp hn P, ⟨fun h => ?_, fun hn P a ha b hb => ?_⟩⟩
  · by_contra hn
    obtain ⟨P⟩ : Nonempty (Sylow p (Perm (Fin n))) := inferInstance
    exact nonabelian hp (not_lt.1 hn) P (h P)
  · obtain ⟨c, hc, ho, hd⟩ := cycles_exist (n := n) hp
    obtain ⟨⟨Q, hQ⟩, ⟨e⟩⟩ := cycles_sylow hp hn c hc ho hd
    have e' : P ≃* Subgroup.closure (Set.range c) :=
      (Sylow.equiv P Q).trans (MulEquiv.subgroupCongr hQ)
    have e'' := e'.trans e
    have : (⟨a, ha⟩ : P) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ :=
      e''.injective (by rw [map_mul, map_mul, mul_comm])
    exact congrArg Subtype.val this

end Sn

/-! ## Exercise 12 -/

section Unitriangular

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

def IsUni (M : Matrix (Fin n) (Fin n) F) : Prop := M.BlockTriangular id ∧ ∀ i, M i i = 1

lemma IsUni.mul {A B : Matrix (Fin n) (Fin n) F} (hA : IsUni A) (hB : IsUni B) : IsUni (A * B) := by
  refine ⟨hA.1.mul hB.1, fun i => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hA.2, hB.2, one_mul]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA.1 h, zero_mul]
    · rw [hB.1 h, mul_zero]
  · simp

def U (F : Type*) [Field F] [Fintype F] (n : ℕ) : Subgroup (GL (Fin n) F) where
  carrier := {g | IsUni (g : Matrix (Fin n) (Fin n) F)}
  one_mem' := ⟨blockTriangular_one, fun i => by simp⟩
  mul_mem' ha hb := IsUni.mul ha hb
  inv_mem' := by
    classical
    intro a ha
    have hpow : ∀ k : ℕ, IsUni ((a ^ k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
      intro k
      induction k with
      | zero => simp only [pow_zero, Units.val_one]; exact ⟨blockTriangular_one, fun i => by simp⟩
      | succ k ih => rw [pow_succ, Units.val_mul]; exact ih.mul ha
    have : a⁻¹ = a ^ (orderOf a - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
    show IsUni _
    rw [this]; exact hpow _

lemma card_U : Nat.card (U F n) = Fintype.card F ^ (∑ i ∈ Finset.range n, i) := by
  classical
  let M : ({x : Fin n × Fin n // x.1 < x.2} → F) → Matrix (Fin n) (Fin n) F := fun f =>
    Matrix.of fun i j => if i = j then 1 else if h : i < j then f ⟨(i, j), h⟩ else 0
  have hM : ∀ f, IsUni (M f) := by
    intro f
    refine ⟨fun i j (h : j < i) => ?_, fun i => by simp [M]⟩
    simp only [M, Matrix.of_apply]
    rw [if_neg (ne_of_gt h), dif_neg (lt_asymm h)]
  have hdet : ∀ f, (M f).det ≠ 0 := by
    intro f
    rw [det_of_upperTriangular (hM f).1]
    simp [(hM f).2]
  let e : ({x : Fin n × Fin n // x.1 < x.2} → F) → U F n := fun f =>
    ⟨GeneralLinearGroup.mkOfDetNeZero (M f) (hdet f), hM f⟩
  have he : Function.Bijective e := by
    constructor
    · intro f g h
      have h' : M f = M g :=
        congrArg (fun u : U F n => ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) h
      funext ⟨⟨i, j⟩, hij⟩
      have := congrFun (congrFun h' i) j
      simpa [M, ne_of_lt hij, hij] using this
    · rintro ⟨g, hg⟩
      refine ⟨fun x => (g : Matrix (Fin n) (Fin n) F) x.1.1 x.1.2, Subtype.ext (Units.ext ?_)⟩
      show M (fun x => (g : Matrix (Fin n) (Fin n) F) x.1.1 x.1.2) = (g : Matrix (Fin n) (Fin n) F)
      ext i j
      simp only [M, Matrix.of_apply]
      split_ifs with h1 h2
      · subst h1; exact (hg.2 i).symm
      · rfl
      · exact (hg.1 (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1))).symm
  rw [← Nat.card_congr (Equiv.ofBijective e he), Nat.card_fun, Nat.card_eq_fintype_card (α := F)]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Fin.sum_univ_eq_sum_range (fun i => i)]
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.card_filter]
  simp [Finset.filter_gt_eq_Iio]

end Unitriangular

/-- `x.grp.sylow.sylow-in-concrete-groups.12.solution`. -/
theorem sol12 (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [CharP F p] (n : ℕ)
    (Q : Subgroup (GL (Fin n) F)) (hQ : IsPGroup p Q) :
    ∃ g : GL (Fin n) F,
      (∀ x ∈ Q, ((g⁻¹ * x * g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).BlockTriangular id ∧
        ∀ i, ((g⁻¹ * x * g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i = 1) ∧
      (0 < n → ∃ v : Fin n → F, v ≠ 0 ∧ ∀ x ∈ Q, (x : Matrix (Fin n) (Fin n) F) *ᵥ v = v) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨k, -, hk⟩ := FiniteField.card F p
  set N := ∑ i ∈ Finset.range n, i with hN
  have hUp : IsPGroup p (U F n) := IsPGroup.of_card (n := k * N) (by
    rw [card_U, hk, pow_mul])
  have hidx : ¬ p ∣ (U F n).index := by
    have h1 := (U F n).card_mul_index
    rw [card_U, Matrix.card_GL_field, ← hN] at h1
    have hfac : ∏ i : Fin n, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ))
        = Fintype.card F ^ N * ∏ i : Fin n, (Fintype.card F ^ (n - i) - 1) := by
      rw [hN, ← Fin.sum_univ_eq_sum_range (fun i => i), ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Nat.mul_sub, ← pow_add, mul_one, Nat.add_sub_cancel' i.2.le]
    rw [hfac] at h1
    have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos _) h1
    rw [h2]
    intro hd
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hd
    have h3 : p ∣ Fintype.card F ^ (n - (i : ℕ)) := by
      apply dvd_pow
      · rw [hk]; exact dvd_pow_self p k.ne_zero
      · have := i.2; omega
    have h4 : 1 ≤ Fintype.card F ^ (n - (i : ℕ)) := Nat.one_le_pow _ _ Fintype.card_pos
    have := Nat.dvd_sub h3 hi
    rw [Nat.sub_sub_self h4] at this
    exact hp.not_dvd_one this
  let S : Sylow p (GL (Fin n) F) := hUp.toSylow hidx
  obtain ⟨R, hR⟩ := hQ.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (GL (Fin n) F) S R
  have key : ∀ x ∈ Q, g⁻¹ * x * g ∈ U F n := by
    intro x hx
    have h1 : x ∈ R := hR hx
    rw [← hg] at h1
    change x ∈ ((g • S : Sylow p (GL (Fin n) F)) : Subgroup (GL (Fin n) F)) at h1
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h1
    have h2 : g⁻¹ * x * g ∈ (S : Subgroup (GL (Fin n) F)) := by
      simpa [MulAut.smul_def, MulAut.conj_inv_apply] using h1
    exact h2
  refine ⟨g, fun x hx => key x hx, fun hn => ?_⟩
  set i0 : Fin n := ⟨0, hn⟩
  set e : Fin n → F := Pi.single i0 1 with he
  refine ⟨(g : Matrix (Fin n) (Fin n) F) *ᵥ e, ?_, fun x hx => ?_⟩
  · intro h
    have := congrArg (fun v => ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ v) h
    simp only [mulVec_mulVec, mulVec_zero, Units.inv_mul, one_mulVec] at this
    have := congrFun this i0
    simp [he] at this
  · have hu := key x hx
    have hfix : ((g⁻¹ * x * g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ e = e := by
      funext i
      rw [he, mulVec_single_one]
      show ((g⁻¹ * x * g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i0 = _
      by_cases h : i = i0
      · subst h; rw [Pi.single_eq_same]; exact hu.2 _
      · rw [Pi.single_eq_of_ne h]
        apply hu.1
        show i0 < i
        rw [Fin.lt_def]
        have : (i : ℕ) ≠ 0 := fun h0 => h (Fin.ext h0)
        show 0 < (i : ℕ)
        omega
    have hxg : x * g = g * (g⁻¹ * x * g) := by group
    rw [mulVec_mulVec, ← Units.val_mul, hxg, Units.val_mul, ← mulVec_mulVec, hfix]

/-! ## Exercise 13 -/

def Q13 : Finset (Perm (Fin 6)) :=
  {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2], c[0, 1] * c[4, 5],
    c[2, 3] * c[4, 5], c[0, 2, 1, 3] * c[4, 5], c[0, 3, 1, 2] * c[4, 5]}

set_option maxRecDepth 100000 in
lemma Q13_mul : ∀ a ∈ Q13, ∀ b ∈ Q13, a * b ∈ Q13 := by decide +kernel

set_option maxRecDepth 100000 in
lemma Q13_inv : ∀ a ∈ Q13, a⁻¹ ∈ Q13 := by decide +kernel

set_option maxRecDepth 100000 in
lemma Q13_even : ∀ a ∈ Q13, sign a = 1 := by decide +kernel

set_option maxRecDepth 100000 in
lemma Q13_norm : ∀ g : Perm (Fin 6), g * (c[0, 2, 1, 3] * c[4, 5]) * g⁻¹ ∈ Q13 →
    g * (c[0, 1] * c[2, 3]) * g⁻¹ ∈ Q13 → g * (c[0, 1] * c[4, 5]) * g⁻¹ ∈ Q13 →
    g ∈ Q13 ∨ sign g ≠ 1 := by decide +kernel

def A13 : Subgroup (alternatingGroup (Fin 6)) where
  carrier := {g | g.1 ∈ Q13}
  one_mem' := show (1 : Perm (Fin 6)) ∈ Q13 by simp [Q13]
  mul_mem' ha hb := Q13_mul _ ha _ hb
  inv_mem' ha := Q13_inv _ ha

def rho : Perm (Fin 6) := c[0, 2, 1, 3] * c[4, 5]
def tau : Perm (Fin 6) := c[0, 1] * c[4, 5]

def d4 : DihedralGroup 4 → Perm (Fin 6)
  | .r i => rho ^ i.val
  | .sr i => tau * rho ^ i.val

set_option maxRecDepth 100000 in
lemma d4_mem : ∀ x, d4 x ∈ Q13 := by decide +kernel
set_option maxRecDepth 100000 in
lemma d4_mul : ∀ x y, d4 (x * y) = d4 x * d4 y := by decide +kernel
set_option maxRecDepth 100000 in
lemma d4_inj : ∀ x y, d4 x = d4 y → x = y := by decide +kernel

/-- `x.grp.sylow.sylow-in-concrete-groups.13.solution`. -/
theorem sol13 :
    ∃ P : Sylow 2 (alternatingGroup (Fin 6)),
      (∀ g : alternatingGroup (Fin 6), g ∈ P ↔ (g : Perm (Fin 6)) ∈
        ({1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2], c[0, 1] * c[4, 5],
          c[2, 3] * c[4, 5], c[0, 2, 1, 3] * c[4, 5], c[0, 3, 1, 2] * c[4, 5]} :
          Finset (Perm (Fin 6)))) ∧
      Nat.card P = 8 ∧ Nonempty (P ≃* DihedralGroup 4) ∧
      Nat.card (Sylow 2 (alternatingGroup (Fin 6))) = 45 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  let f : DihedralGroup 4 →* A13 :=
    MonoidHom.mk' (fun x => ⟨⟨d4 x, mem_alternatingGroup.2 (Q13_even _ (d4_mem x))⟩, d4_mem x⟩)
      (fun x y => Subtype.ext (Subtype.ext (d4_mul x y)))
  have hQc : Q13.card = 8 := by decide +kernel
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact d4_inj x y (congrArg (fun q : A13 => (q.1.1 : Perm (Fin 6))) h)
    · rintro ⟨⟨g, hg⟩, hq⟩
      have himg : Finset.univ.image d4 = Q13 := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
          exact d4_mem y
        · rw [Finset.card_image_of_injective _ (fun a b h => d4_inj a b h), hQc,
            Finset.card_univ, DihedralGroup.card]
      have : g ∈ Finset.univ.image d4 := by rw [himg]; exact hq
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 this
      exact ⟨y, Subtype.ext (Subtype.ext hy)⟩
  have e : DihedralGroup 4 ≃* A13 := MulEquiv.ofBijective f hf
  have h8 : Nat.card A13 = 8 := by
    rw [← Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  have hfac : (360 : ℕ).factorization 2 = 3 := by
    rw [show (360 : ℕ) = 2 ^ 3 * 45 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 45)]
  let P : Sylow 2 (alternatingGroup (Fin 6)) := Sylow.ofCard A13 (by rw [h8, hA, hfac]; norm_num)
  have hN : Subgroup.normalizer (P : Set (alternatingGroup (Fin 6))) = A13 := by
    show Subgroup.normalizer (A13 : Set (alternatingGroup (Fin 6))) = A13
    refine le_antisymm (fun g hg => ?_) Subgroup.le_normalizer
    have key : ∀ a ∈ Q13, (g : Perm (Fin 6)) * a * (g : Perm (Fin 6))⁻¹ ∈ Q13 := by
      intro a ha
      have haA : a ∈ alternatingGroup (Fin 6) := mem_alternatingGroup.2 (Q13_even a ha)
      exact (Subgroup.mem_normalizer_iff.1 hg ⟨a, haA⟩).1 ha
    have h1 := Q13_norm g.1 (key _ (by simp [Q13])) (key _ (by simp [Q13])) (key _ (by simp [Q13]))
    exact h1.resolve_right (fun h => h (mem_alternatingGroup.1 g.2))
  refine ⟨P, fun g => Iff.rfl, h8, ⟨e.symm⟩, ?_⟩
  rw [P.card_eq_index_normalizer, hN]
  have := A13.card_mul_index
  rw [h8, hA] at this
  omega

/-! ## Exercise 14 -/

abbrev SL23 := SpecialLinearGroup (Fin 2) (ZMod 3)

def qi : SL23 := ⟨!![0, -1; 1, 0], by decide⟩
def qj : SL23 := ⟨!![1, 1; 1, -1], by decide⟩

def q8 : QuaternionGroup 2 → SL23
  | .a i => qi ^ i.val
  | .xa i => qj * qi ^ i.val

set_option maxRecDepth 100000 in
lemma q8_mul : ∀ x y, q8 (x * y) = q8 x * q8 y := by decide +kernel
set_option maxRecDepth 100000 in
lemma q8_inj : ∀ x y, q8 x = q8 y → x = y := by decide +kernel
set_option maxRecDepth 100000 in
lemma q8_normal : ∀ g : SL23, ∀ x, ∃ y, g * q8 x = q8 y * g := by decide +kernel

/-- `x.grp.sylow.sylow-in-concrete-groups.14.solution`. -/
theorem sol14 :
    ∃ H : Subgroup SL23, Nonempty (H ≃* QuaternionGroup 2) ∧ H.Normal ∧
      (∀ g : SL23, g ∈ H ↔ (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∈
        ({1, -1, !![0, -1; 1, 0], -!![0, -1; 1, 0], !![1, 1; 1, -1], -!![1, 1; 1, -1],
          !![-1, 1; 1, 1], -!![-1, 1; 1, 1]} : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3)))) ∧
      (∀ P : Sylow 2 SL23, (P : Subgroup SL23) = H) ∧ Nat.card (Sylow 2 SL23) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : QuaternionGroup 2 →* SL23 := MonoidHom.mk' q8 q8_mul
  have hf : Function.Injective f := fun x y h => q8_inj x y h
  have hmem : ∀ g : SL23, g ∈ f.range ↔ ∃ x, q8 x = g := fun g => Iff.rfl
  have hN : f.range.Normal := by
    constructor
    intro n hn g
    obtain ⟨x, rfl⟩ := (hmem n).1 hn
    obtain ⟨y, hy⟩ := q8_normal g x
    rw [hy, mul_inv_cancel_right]
    exact ⟨y, rfl⟩
  have h24 : Nat.card SL23 = 24 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have h8 : Nat.card f.range = 8 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, Nat.card_eq_fintype_card,
      QuaternionGroup.card]
  have hfac : (24 : ℕ).factorization 2 = 3 := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
  let S : Sylow 2 SL23 := Sylow.ofCard f.range (by rw [h8, h24, hfac]; norm_num)
  have huniq := Sylow.unique_of_normal S hN
  refine ⟨f.range, ⟨(MonoidHom.ofInjective hf).symm⟩, hN, ?_, fun P => ?_, Nat.card_unique⟩
  · intro g
    have h1 : ∀ x, (q8 x : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∈
        ({1, -1, !![0, -1; 1, 0], -!![0, -1; 1, 0], !![1, 1; 1, -1], -!![1, 1; 1, -1],
          !![-1, 1; 1, 1], -!![-1, 1; 1, 1]} : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3))) := by
      decide +kernel
    have h2 : ∀ M ∈ ({1, -1, !![0, -1; 1, 0], -!![0, -1; 1, 0], !![1, 1; 1, -1], -!![1, 1; 1, -1],
          !![-1, 1; 1, 1], -!![-1, 1; 1, 1]} : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3))),
        ∃ x, (q8 x : Matrix (Fin 2) (Fin 2) (ZMod 3)) = M := by
      decide +kernel
    rw [hmem]
    constructor
    · rintro ⟨x, rfl⟩; exact h1 x
    · intro hg
      obtain ⟨x, hx⟩ := h2 _ hg
      exact ⟨x, Subtype.ext hx⟩
  · have : P = S := Subsingleton.elim _ _
    rw [this]; rfl

end Arche.Lessons.Sol.L5.C13
