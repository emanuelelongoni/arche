import Mathlib
import Arche.Lessons.Astra.ClassificationListUpTo1.Cover

/-! Certificates for worked solutions: `ask-for-the-converse.15` and `bezout-on-exponents.01-07`. -/

namespace Arche.Lessons.Sol.L8.B48

open Subgroup

/-! ### Exercise: permuting subgroups versus normal subgroups -/

/-- `HK` is a subgroup for every pair of subgroups. -/
def AllProducts (G : Type*) [Group G] : Prop :=
  ∀ H K : Subgroup G, ∃ L : Subgroup G, (L : Set G) = Set.image2 (· * ·) (H : Set G) (K : Set G)

def AllNormal (G : Type*) [Group G] : Prop := ∀ H : Subgroup G, H.Normal

lemma allProducts_of_cyclic {G : Type*} [Group G]
    (h : ∀ a b : G, ∃ m n : ℕ, b * a = a ^ m * b ^ n) : AllProducts G := by
  intro H K
  have key : ∀ a ∈ H, ∀ b ∈ K, ∃ a' ∈ H, ∃ b' ∈ K, b * a = a' * b' := by
    intro a ha b hb
    obtain ⟨m, n, e⟩ := h a b
    exact ⟨a ^ m, pow_mem ha m, b ^ n, pow_mem hb n, e⟩
  refine ⟨{ carrier := Set.image2 (· * ·) (H : Set G) (K : Set G)
            one_mem' := ⟨1, H.one_mem, 1, K.one_mem, mul_one _⟩
            mul_mem' := ?_
            inv_mem' := ?_ }, rfl⟩
  · rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    obtain ⟨c', hc', b', hb', e⟩ := key c hc b hb
    refine ⟨a * c', H.mul_mem ha hc', b' * d, K.mul_mem hb' hd, ?_⟩
    show a * c' * (b' * d) = a * b * (c * d)
    rw [mul_assoc a b, ← mul_assoc b c, e]; group
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a', ha', b', hb', e⟩ := key a⁻¹ (H.inv_mem ha) b⁻¹ (K.inv_mem hb)
    refine ⟨a', ha', b', hb', ?_⟩
    show a' * b' = (a * b)⁻¹
    rw [← e, mul_inv_rev]

lemma cyclic_of_allProducts {G : Type*} [Group G] [Finite G] (h : AllProducts G) (a b : G) :
    ∃ m n : ℕ, m < orderOf a ∧ n < orderOf b ∧ b * a = a ^ m * b ^ n := by
  classical
  obtain ⟨L, hL⟩ := h (zpowers a) (zpowers b)
  have ha : a ∈ L := by
    rw [← SetLike.mem_coe, hL]
    exact ⟨a, mem_zpowers a, 1, one_mem _, mul_one a⟩
  have hb : b ∈ L := by
    rw [← SetLike.mem_coe, hL]
    exact ⟨1, one_mem _, b, mem_zpowers b, one_mul b⟩
  have hba : b * a ∈ (L : Set G) := L.mul_mem hb ha
  rw [hL] at hba
  obtain ⟨x, hx, y, hy, e⟩ := hba
  rw [SetLike.mem_coe, ← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf] at hx hy
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨m, n, Finset.mem_range.1 hm, Finset.mem_range.1 hn, e.symm⟩

lemma allNormal_of_conj {G : Type*} [Group G]
    (h : ∀ g a : G, ∃ m : ℕ, g * a * g⁻¹ = a ^ m) : AllNormal G := by
  intro H
  refine ⟨fun a ha g => ?_⟩
  obtain ⟨m, e⟩ := h g a
  rw [e]; exact pow_mem ha m

/-- The finite test that shows that some product of two cyclic subgroups is not a subgroup. -/
def Bad (G : Type*) [Group G] : Prop :=
  ∃ a b : G, ∀ m n : Fin 15, b * a ≠ a ^ (m : ℕ) * b ^ (n : ℕ)

lemma not_allProducts_of_bad {G : Type*} [Group G] [Finite G] (hc : Nat.card G ≤ 15)
    (h : Bad G) : ¬ AllProducts G := by
  intro hp
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨m, n, hm, hn, e⟩ := cyclic_of_allProducts hp a b
  have ha : orderOf a ≤ 15 := (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard a)).trans hc
  have hb : orderOf b ≤ 15 := (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard b)).trans hc
  exact hab ⟨m, by omega⟩ ⟨n, by omega⟩ e

lemma normal_of_comm {G : Type*} [Group G] (h : ∀ a b : G, a * b = b * a) : AllNormal G :=
  allNormal_of_conj fun g a => ⟨1, by rw [h g a, pow_one, mul_inv_cancel_right]⟩

open Arche.Lessons.Astra.ClassificationListUpTo1.Shared in
open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ in
lemma model (i : Fin 28) : AllNormal (M i) ∨ Bad (M i) := by
  have ab : ∀ (G : Type) [Group G], (∀ a b : G, a * b = b * a) → AllNormal G ∨ Bad G :=
    fun G _ h => Or.inl (normal_of_comm h)
  fin_cases i
  · change AllNormal (C 1) ∨ Bad (C 1)
    exact ab _ (by decide +kernel)
  · change AllNormal (C 2) ∨ Bad (C 2)
    exact ab _ (by decide +kernel)
  · change AllNormal (C 3) ∨ Bad (C 3)
    exact ab _ (by decide +kernel)
  · change AllNormal (C 4) ∨ Bad (C 4)
    exact ab _ (by decide +kernel)
  · change AllNormal (C 2 × C 2) ∨ Bad (C 2 × C 2)
    exact ab _ (by decide +kernel)
  · change AllNormal (C 5) ∨ Bad (C 5)
    exact ab _ (by decide +kernel)
  · change AllNormal (C 6) ∨ Bad (C 6)
    exact ab _ (by decide +kernel)
  · change AllNormal (Equiv.Perm (Fin 3)) ∨ Bad (Equiv.Perm (Fin 3))
    refine Or.inr ?_
    unfold Bad; decide +kernel
  · change AllNormal (C 7) ∨ Bad (C 7)
    exact ab _ (by decide +kernel)
  · change AllNormal (C 8) ∨ Bad (C 8)
    exact ab _ (by decide +kernel)
  · change AllNormal (C 4 × C 2) ∨ Bad (C 4 × C 2)
    exact ab _ (by decide +kernel)
  · change AllNormal Triples ∨ Bad Triples
    exact ab _ (by decide +kernel)
  · change AllNormal (DihedralGroup 4) ∨ Bad (DihedralGroup 4)
    refine Or.inr ?_
    unfold Bad; decide +kernel
  · change AllNormal (QuaternionGroup 2) ∨ Bad (QuaternionGroup 2)
    refine Or.inl (allNormal_of_conj ?_)
    have h : ∀ g a : QuaternionGroup 2, ∃ m : Fin 4, g * a * g⁻¹ = a ^ (m : ℕ) := by
      decide +kernel
    intro g a
    obtain ⟨m, e⟩ := h g a
    exact ⟨m, e⟩
  · change AllNormal (C 9) ∨ Bad (C 9)
    exact ab _ (by decide +kernel)
  · change AllNormal (C 3 × C 3) ∨ Bad (C 3 × C 3)
    exact ab _ (by decide +kernel)
  · change AllNormal (C 10) ∨ Bad (C 10)
    exact ab _ (by decide +kernel)
  · change AllNormal (DihedralGroup 5) ∨ Bad (DihedralGroup 5)
    refine Or.inr ?_
    unfold Bad; decide +kernel
  · change AllNormal (C 11) ∨ Bad (C 11)
    exact ab _ (by decide +kernel)
  · change AllNormal (C 12) ∨ Bad (C 12)
    exact ab _ (by decide +kernel)
  · change AllNormal (C 6 × C 2) ∨ Bad (C 6 × C 2)
    exact ab _ (by decide +kernel)
  · change AllNormal A4 ∨ Bad A4
    refine Or.inr ?_
    unfold Bad; decide +kernel
  · change AllNormal (DihedralGroup 6) ∨ Bad (DihedralGroup 6)
    refine Or.inr ?_
    unfold Bad; decide +kernel
  · change AllNormal (QuaternionGroup 3) ∨ Bad (QuaternionGroup 3)
    refine Or.inr ?_
    unfold Bad; decide +kernel
  · change AllNormal (C 13) ∨ Bad (C 13)
    exact ab _ (by decide +kernel)
  · change AllNormal (C 14) ∨ Bad (C 14)
    exact ab _ (by decide +kernel)
  · change AllNormal (DihedralGroup 7) ∨ Bad (DihedralGroup 7)
    refine Or.inr ?_
    unfold Bad; decide +kernel
  · change AllNormal (C 15) ∨ Bad (C 15)
    exact ab _ (by decide +kernel)

lemma small (G : Type*) [Group G] [Finite G] (hc : Nat.card G ≤ 15) (hp : AllProducts G) :
    AllNormal G := by
  obtain ⟨i, ⟨e⟩⟩ := Arche.Lessons.Astra.ClassificationListUpTo1.Cover.cover hc
  rcases model i with h | h
  · intro H
    have := h (H.map e.toMonoidHom)
    have h2 := this.comap e.toMonoidHom
    rwa [comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective] at h2
  · exfalso
    refine not_allProducts_of_bad hc ?_ hp
    obtain ⟨a, b, hab⟩ := h
    refine ⟨e.symm a, e.symm b, fun m n he => hab m n ?_⟩
    have := congrArg e he
    simpa only [map_mul, map_pow, MulEquiv.apply_symm_apply] using this

/-- The group `M₁₆`: `(i, j)` stands for `aⁱ bʲ`. -/
def M16 : Type := ZMod 8 × ZMod 2

instance : DecidableEq M16 := inferInstanceAs (DecidableEq (ZMod 8 × ZMod 2))
instance : Fintype M16 := inferInstanceAs (Fintype (ZMod 8 × ZMod 2))

def act (j : ZMod 2) (k : ZMod 8) : ZMod 8 := if j = 0 then k else 5 * k

instance : Mul M16 := ⟨fun x y => (x.1 + act x.2 y.1, x.2 + y.2)⟩
instance : One M16 := ⟨((0 : ZMod 8), (0 : ZMod 2))⟩
instance : Inv M16 := ⟨fun x => (-(act x.2 x.1), x.2)⟩

instance : Group M16 :=
  Group.ofLeftAxioms (by decide +kernel) (by decide +kernel) (by decide +kernel)

def a : M16 := ((1 : ZMod 8), (0 : ZMod 2))
def b : M16 := ((0 : ZMod 8), (1 : ZMod 2))

lemma M16_cyclic : ∀ x y : M16, ∃ m n : Fin 8, y * x = x ^ (m : ℕ) * y ^ (n : ℕ) := by
  decide +kernel

lemma M16_allProducts : AllProducts M16 :=
  allProducts_of_cyclic fun x y => by
    obtain ⟨m, n, e⟩ := M16_cyclic x y
    exact ⟨m, n, e⟩

lemma b_not_normal : ¬ (zpowers b).Normal := by
  intro h
  have h1 := h.conj_mem b (mem_zpowers b) a
  rw [← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf] at h1
  have hb : orderOf b = 2 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  rw [hb] at h1
  revert h1
  decide +kernel

/-- `gᵐ xⁿ` for all `m, n`. -/
def span (g x : M16) : Finset M16 :=
  Finset.univ.image fun p : Fin 8 × Fin 8 => g ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)

def family : Finset (Finset M16) :=
  Finset.univ.image fun p : ZMod 8 × M16 => span (p.1, (0 : ZMod 2)) p.2

lemma family_card : family.card = 11 := by decide +kernel

lemma family_closed : ∀ g : ZMod 8, ∀ x : M16,
    (1 : M16) ∈ span (g, (0 : ZMod 2)) x ∧
    ∀ u ∈ span (g, (0 : ZMod 2)) x, ∀ v ∈ span (g, (0 : ZMod 2)) x,
      u * v ∈ span (g, (0 : ZMod 2)) x := by
  decide +kernel

lemma pow8 : ∀ x : M16, x ^ 8 = 1 := by decide +kernel

lemma zpow_fin (x : M16) (k : ℤ) : ∃ m : Fin 8, x ^ k = x ^ (m : ℕ) := by
  refine ⟨⟨(k % 8).toNat, by omega⟩, ?_⟩
  have h : x ^ (8 : ℤ) = 1 := by exact_mod_cast pow8 x
  show x ^ k = x ^ (k % 8).toNat
  rw [← zpow_natCast x, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  conv_lhs => rw [← Int.emod_add_mul_ediv k 8, zpow_add, zpow_mul, h, one_zpow, mul_one]

lemma a_pow (i : ZMod 8) : @Eq M16 (i, (0 : ZMod 2)) (a ^ i.val) := by
  have h : ∀ n : ℕ, a ^ n = @id M16 ((n : ZMod 8), (0 : ZMod 2)) := by
    intro n
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero]; rfl
    | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      rfl
  rw [h, ZMod.natCast_zmod_val]
  rfl

lemma outside : ∀ x h : M16, x.2 ≠ 0 → h.2 ≠ 0 → (h * x⁻¹).2 = 0 := by decide +kernel

lemma mem_a (y : M16) : y ∈ zpowers a ↔ y.2 = 0 := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 h
    obtain ⟨m, e⟩ := zpow_fin a k
    rw [e]
    clear e
    revert m; decide +kernel
  · intro h
    have e : y = a ^ (y.1 : ZMod 8).val := by
      have := a_pow y.1
      rw [← this]
      exact Prod.ext rfl h
    rw [e]; exact pow_mem (mem_zpowers a) _

lemma M16_mem_family (H : Subgroup M16) :
    ∃ S ∈ family, ∀ y, y ∈ S ↔ y ∈ H := by
  have hA : IsCyclic (H ⊓ zpowers a : Subgroup M16) :=
    isCyclic_of_le (inf_le_right : H ⊓ zpowers a ≤ zpowers a)
  obtain ⟨g, hg⟩ := hA.exists_generator
  have gen : ∀ y ∈ H, y ∈ zpowers a → ∃ k : ℤ, (g : M16) ^ k = y := by
    intro y hy hy'
    have : (⟨y, hy, hy'⟩ : (H ⊓ zpowers a : Subgroup M16)) ∈ zpowers g := by
      exact hg _
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 this
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  have gH : (g : M16) ∈ H := g.2.1
  have g0 : (g : M16).2 = 0 := (mem_a _).1 g.2.2
  obtain ⟨x, xH, hx⟩ : ∃ x ∈ H, ∀ h ∈ H, ∃ m n : Fin 8, h = (g : M16) ^ (m : ℕ) * x ^ (n : ℕ) := by
    by_cases hle : ∀ y ∈ H, y.2 = 0
    · refine ⟨1, one_mem _, fun h hh => ?_⟩
      obtain ⟨k, hk⟩ := gen h hh ((mem_a _).2 (hle h hh))
      obtain ⟨m, e⟩ := zpow_fin (g : M16) k
      exact ⟨m, 0, by simp [← hk, e]⟩
    · push Not at hle
      obtain ⟨x, xH, x0⟩ := hle
      refine ⟨x, xH, fun h hh => ?_⟩
      by_cases h0 : h.2 = 0
      · obtain ⟨k, hk⟩ := gen h hh ((mem_a _).2 h0)
        obtain ⟨m, e⟩ := zpow_fin (g : M16) k
        exact ⟨m, 0, by simp [← hk, e]⟩
      · obtain ⟨k, hk⟩ := gen (h * x⁻¹) (mul_mem hh (inv_mem xH))
          ((mem_a _).2 (outside x h x0 h0))
        obtain ⟨m, e⟩ := zpow_fin (g : M16) k
        refine ⟨m, 1, ?_⟩
        rw [← e, hk]; simp
  have eg : (((g : M16).1, (0 : ZMod 2)) : M16) = (g : M16) := Prod.ext rfl g0.symm
  refine ⟨span (g : M16) x, ?_, fun y => ⟨?_, ?_⟩⟩
  · refine Finset.mem_image.2 ⟨((g : M16).1, x), Finset.mem_univ _, ?_⟩
    exact congrArg (fun z => span z x) eg
  · intro hy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
    exact mul_mem (pow_mem gH _) (pow_mem xH _)
  · intro hy
    obtain ⟨m, n, e⟩ := hx y hy
    exact Finset.mem_image.2 ⟨(m, n), Finset.mem_univ _, e.symm⟩

lemma M16_count : Nat.card (Subgroup M16) = 11 := by
  classical
  have key : ∀ S ∈ family, ∃ H : Subgroup M16, ∀ y, y ∈ H ↔ y ∈ S := by
    intro S hS
    obtain ⟨⟨g, x⟩, -, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨h1, h2⟩ := family_closed g x
    let T : Submonoid M16 :=
      { carrier := {y | y ∈ span (g, (0 : ZMod 2)) x}
        one_mem' := h1
        mul_mem' := fun hu hv => h2 _ hu _ hv }
    refine ⟨{ T with inv_mem' := ?_ }, fun y => Iff.rfl⟩
    intro y hy
    have e : y⁻¹ = y ^ 7 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact pow8 y)
    show y⁻¹ ∈ T
    rw [e]; exact pow_mem (S := T) hy 7
  let f : family → Subgroup M16 := fun S => (key S.1 S.2).choose
  have hf : ∀ S : family, ∀ y, y ∈ f S ↔ y ∈ S.1 := fun S => (key S.1 S.2).choose_spec
  have bij : Function.Bijective f := by
    constructor
    · intro S T h
      apply Subtype.ext
      ext y
      rw [← hf S, ← hf T, h]
    · intro H
      obtain ⟨S, hS, h⟩ := M16_mem_family H
      refine ⟨⟨S, hS⟩, ?_⟩
      ext y
      rw [hf]; exact h y
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact family_card

lemma modular_of_allProducts {G : Type*} [Group G] (h : AllProducts G) :
    IsModularLattice (Subgroup G) := by
  refine ⟨fun {x} y {z} hxz g hg => ?_⟩
  obtain ⟨L, hL⟩ := h x y
  have hsup : x ⊔ y ≤ L := by
    refine sup_le (fun u hu => ?_) (fun v hv => ?_)
    · rw [← SetLike.mem_coe, hL]; exact ⟨u, hu, 1, one_mem _, mul_one u⟩
    · rw [← SetLike.mem_coe, hL]; exact ⟨1, one_mem _, v, hv, one_mul v⟩
  have hg' : g ∈ (L : Set G) := hsup hg.1
  rw [hL] at hg'
  obtain ⟨u, hu, v, hv, rfl⟩ := hg'
  have hvz : v ∈ z := by
    have := z.mul_mem (z.inv_mem (hxz hu)) hg.2
    simpa using this
  exact mul_mem (le_sup_left (a := x) (b := y ⊓ z) hu) (le_sup_right (a := x) (b := y ⊓ z) ⟨hv, hvz⟩)

lemma S3_modular : IsModularLattice (Subgroup (Equiv.Perm (Fin 3))) := by
  refine ⟨fun {x} y {z} hxz => ?_⟩
  by_cases h1 : x = ⊥
  · subst h1; simp
  by_cases h2 : x = z
  · subst h2
    exact le_trans inf_le_right le_sup_left
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; rfl
  have hz : z = ⊤ := by
    apply eq_top_of_card_eq
    have d1 : Nat.card x ∣ Nat.card z := card_dvd_of_le hxz
    have d2 : Nat.card z ∣ 6 := h6 ▸ card_subgroup_dvd_card z
    have n1 : Nat.card x ≠ 1 := fun h => h1 (eq_bot_of_card_eq x h)
    have n2 : Nat.card x ≠ Nat.card z := fun h =>
      h2 (eq_of_le_of_card_ge hxz h.ge)
    rw [h6]
    have b2 := Nat.le_of_dvd (by norm_num) d2
    have p1 : 0 < Nat.card x := Nat.card_pos
    have p2 : 0 < Nat.card z := Nat.card_pos
    have b1 := Nat.le_of_dvd p2 d1
    generalize Nat.card x = m at *
    generalize Nat.card z = n at *
    interval_cases n <;> interval_cases m <;> omega
  subst hz
  simp

lemma S3_not_subgroup : ¬ ∃ L : Subgroup (Equiv.Perm (Fin 3)), (L : Set (Equiv.Perm (Fin 3))) =
    Set.image2 (· * ·) (zpowers (Equiv.swap (0 : Fin 3) 1) : Set (Equiv.Perm (Fin 3)))
      (zpowers (Equiv.swap (0 : Fin 3) 2) : Set (Equiv.Perm (Fin 3))) := by
  rintro ⟨L, hL⟩
  have hs : Equiv.swap (0 : Fin 3) 1 ∈ L := by
    rw [← SetLike.mem_coe, hL]; exact ⟨_, mem_zpowers _, 1, one_mem _, mul_one _⟩
  have ht : Equiv.swap (0 : Fin 3) 2 ∈ L := by
    rw [← SetLike.mem_coe, hL]; exact ⟨1, one_mem _, _, mem_zpowers _, one_mul _⟩
  have h : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 ∈ (L : Set (Equiv.Perm (Fin 3))) :=
    L.mul_mem ht hs
  rw [hL] at h
  obtain ⟨x, hx, y, hy, e⟩ := h
  rw [SetLike.mem_coe, ← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf] at hx hy
  have o1 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have o2 : orderOf (Equiv.swap (0 : Fin 3) 2) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  rw [o1] at hx
  rw [o2] at hy
  revert e
  revert hx hy
  revert x y
  decide +kernel

lemma a4_central : ∀ x : M16, a ^ 4 * x = x * a ^ 4 := by decide +kernel

lemma M16_comm : ∀ g h : M16, g * h * g⁻¹ * h⁻¹ = 1 ∨ g * h * g⁻¹ * h⁻¹ = a ^ 4 := by
  decide +kernel

lemma M16_elem : ∀ x : M16, x = 1 ∨ x = b ∨ x = a ^ 4 * b ∨ ∃ m : Fin 8, x ^ (m : ℕ) = a ^ 4 := by
  decide +kernel

lemma normal_of_a4 (H : Subgroup M16) (h4 : a ^ 4 ∈ H) : H.Normal := by
  refine ⟨fun n hn g => ?_⟩
  have c : g * n * g⁻¹ * n⁻¹ ∈ H := by
    rcases M16_comm g n with e | e <;> rw [e]
    exacts [one_mem _, h4]
  simpa [mul_assoc] using mul_mem c hn

lemma without_a4 (H : Subgroup M16) (h4 : a ^ 4 ∉ H) :
    H = ⊥ ∨ H = zpowers b ∨ H = zpowers (a ^ 4 * b) := by
  have el : ∀ x ∈ H, x = 1 ∨ x = b ∨ x = a ^ 4 * b := by
    intro x hx
    rcases M16_elem x with h | h | h | ⟨m, h⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h), (h4 (h ▸ pow_mem hx _)).elim]
  have both : b ∈ H → a ^ 4 * b ∈ H → False := by
    intro hb hc
    have e : (a ^ 4 * b) * b⁻¹ = a ^ 4 := by group
    exact h4 (e ▸ mul_mem hc (inv_mem hb))
  have gen : ∀ y ∈ H, (∀ x ∈ H, x = 1 ∨ x = y) → H = zpowers y := by
    intro y hy h
    refine le_antisymm (fun x hx => ?_) (zpowers_le.2 hy)
    rcases h x hx with rfl | rfl
    exacts [one_mem _, mem_zpowers _]
  by_cases hb : b ∈ H
  · refine Or.inr (Or.inl (gen b hb fun x hx => ?_))
    rcases el x hx with h | h | h
    exacts [Or.inl h, Or.inr h, (both hb (h ▸ hx)).elim]
  by_cases hc : a ^ 4 * b ∈ H
  · refine Or.inr (Or.inr (gen _ hc fun x hx => ?_))
    rcases el x hx with h | h | h
    exacts [Or.inl h, (hb (h ▸ hx)).elim, Or.inr h]
  refine Or.inl ((eq_bot_iff_forall H).2 fun x hx => ?_)
  rcases el x hx with h | h | h
  exacts [h, (hb (h ▸ hx)).elim, (hc (h ▸ hx)).elim]

/-- x.tech.ask-for-the-converse.15.solution -/
theorem converse15 :
    (∀ (G : Type*) [Group G], AllNormal G → AllProducts G) ∧
    (Nat.card M16 = 16 ∧ a ^ 8 = 1 ∧ b ^ 2 = 1 ∧ b * a * b⁻¹ = a ^ 5 ∧
      AllProducts M16 ∧ ¬ (zpowers b).Normal ∧ Nat.card (Subgroup M16) = 11) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 16 → AllProducts G → AllNormal G) ∧
    (∀ (G : Type*) [Group G], AllProducts G → IsModularLattice (Subgroup G)) ∧
    (IsModularLattice (Subgroup (Equiv.Perm (Fin 3))) ∧ ¬ AllProducts (Equiv.Perm (Fin 3))) ∧
    -- the steps of the argument for `M₁₆`
    ((∀ x : M16, a ^ 4 * x = x * a ^ 4) ∧
      (∀ g h : M16, g * h * g⁻¹ * h⁻¹ ∈ zpowers (a ^ 4)) ∧
      (∀ H : Subgroup M16, a ^ 4 ∈ H → H.Normal) ∧
      (∀ H : Subgroup M16, a ^ 4 ∉ H → H = ⊥ ∨ H = zpowers b ∨ H = zpowers (a ^ 4 * b))) := by
  have comm : ∀ g h : M16, g * h * g⁻¹ * h⁻¹ ∈ zpowers (a ^ 4) := by
    intro g h
    rcases M16_comm g h with e | e <;> rw [e]
    exacts [one_mem _, mem_zpowers _]
  refine ⟨?_, ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, M16_allProducts,
    b_not_normal, M16_count⟩, ?_, fun G _ h => modular_of_allProducts h, ⟨S3_modular,
    fun h => S3_not_subgroup (h _ _)⟩, a4_central, comm, normal_of_a4, without_a4⟩
  · intro G _ h H K
    have := h K
    exact ⟨H ⊔ K, (mul_normal H K).symm ▸ rfl⟩
  · rw [Nat.card_eq_fintype_card]; rfl
  · intro G _ _ hc hp
    exact small G (by omega) hp

/-! ### Exercises on exponents -/

/-- x.tech.bezout-on-exponents.01.solution -/
theorem bezout01 {G : Type*} [Group G] (g : G) (hg : orderOf g = 20) :
    orderOf (g ^ 14) = 10 ∧
    (∀ x ∈ zpowers g, x ^ 6 = g ^ 4 ↔ x = g ^ 4 ∨ x = g ^ 14) ∧
    g ^ 4 ≠ g ^ 14 := by
  have h20 : g ^ 20 = 1 := hg ▸ pow_orderOf_eq_one g
  have red : ∀ n : ℕ, g ^ n = g ^ (n % 20) := fun n => by rw [← hg, pow_mod_orderOf]
  have inj : ∀ m n : ℕ, m < 20 → n < 20 → g ^ m = g ^ n → m = n := fun m n hm hn h =>
    pow_injOn_Iio_orderOf (by rwa [Set.mem_Iio, hg]) (by rwa [Set.mem_Iio, hg]) h
  refine ⟨?_, ?_, fun h => by have := inj 4 14 (by norm_num) (by norm_num) h; omega⟩
  · rw [orderOf_pow' g (by norm_num), hg]; decide
  · intro x hx
    have hfin : IsOfFinOrder g := orderOf_pos_iff.1 (by omega)
    rw [← hfin.mem_powers_iff_mem_zpowers] at hx
    obtain ⟨k, rfl⟩ := hx
    simp only
    have hj : k % 20 < 20 := Nat.mod_lt _ (by norm_num)
    rw [red k]
    generalize k % 20 = j at *
    rw [← pow_mul, red (j * 6)]
    constructor
    · intro h
      have := inj _ 4 (Nat.mod_lt _ (by norm_num)) (by norm_num) h
      have : j = 4 ∨ j = 14 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · rw [inj j 4 hj (by norm_num) h]
      · rw [inj j 14 hj (by norm_num) h]

/-- x.tech.bezout-on-exponents.02.solution -/
theorem bezout02 :
    orderOf (List.formPerm [(0 : Fin 7), 1, 2, 3] * List.formPerm [4, 5, 6]) = 12 ∧
    ∀ σ : Equiv.Perm (Fin 6), orderOf σ ≠ 12 := by
  constructor
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide +kernel, fun m hm h0 => ?_⟩
    have : ∀ m : Fin 12, 0 < m.val →
        (List.formPerm [(0 : Fin 7), 1, 2, 3] * List.formPerm [4, 5, 6]) ^ m.val ≠ 1 := by
      decide +kernel
    exact this ⟨m, hm⟩ h0
  · intro σ h
    have key : ∀ σ : Equiv.Perm (Fin 6), σ ^ 4 = 1 ∨ σ ^ 5 = 1 ∨ σ ^ 6 = 1 := by
      decide +kernel
    rcases key σ with k | k | k <;>
    · have := orderOf_dvd_of_pow_eq_one k
      rw [h] at this
      omega

/-- x.tech.bezout-on-exponents.03.solution -/
theorem bezout03 {G : Type*} [Group G] (g : G) (hg : ∀ x : G, x ∈ zpowers g) (H : Subgroup G) :
    IsCyclic H ∧ (H = ⊥ ∨ ∃ d : ℕ, 0 < d ∧ g ^ d ∈ H ∧ (∀ k : ℕ, 0 < k → g ^ k ∈ H → d ≤ k) ∧
      H = zpowers (g ^ d)) := by
  classical
  have : IsCyclic G := ⟨g, hg⟩
  refine ⟨inferInstance, ?_⟩
  by_cases hH : H = ⊥
  · exact Or.inl hH
  right
  have ex : ∃ k : ℕ, 0 < k ∧ g ^ k ∈ H := by
    obtain ⟨⟨x, hx⟩, ne⟩ := H.ne_bot_iff_exists_ne_one.1 hH
    have x1 : x ≠ 1 := fun e => ne (Subtype.ext e)
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 (hg x)
    have k0 : k ≠ 0 := fun h => x1 (by rw [h, zpow_zero])
    refine ⟨k.natAbs, by omega, ?_⟩
    rcases Int.natAbs_eq k with h | h
    · rw [← zpow_natCast, ← h]; exact hx
    · rw [← zpow_natCast, show (k.natAbs : ℤ) = -k by omega, zpow_neg]; exact inv_mem hx
  obtain ⟨d0, dH⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, d0, dH, fun k k0 hk => Nat.find_min' ex ⟨k0, hk⟩, ?_⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 (hg x)
    set d := Nat.find ex with hd
    have split : g ^ k = g ^ (k % (d : ℤ)) * (g ^ d) ^ (k / (d : ℤ)) := by
      rw [← zpow_natCast g d, ← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]
    have r0 : 0 ≤ k % (d : ℤ) := Int.emod_nonneg _ (by omega)
    have rd : k % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
    have rH : g ^ (k % (d : ℤ)).toNat ∈ H := by
      rw [← zpow_natCast, Int.toNat_of_nonneg r0]
      have : g ^ (k % (d : ℤ)) = g ^ k * ((g ^ d) ^ (k / (d : ℤ)))⁻¹ :=
        eq_mul_inv_of_mul_eq split.symm
      rw [this]; exact mul_mem hx (inv_mem (zpow_mem dH _))
    have : k % (d : ℤ) = 0 := by
      by_contra h
      exact Nat.find_min ex (m := (k % (d : ℤ)).toNat) (by omega) ⟨by omega, rH⟩
    rw [split, this, zpow_zero, one_mul]
    exact zpow_mem (mem_zpowers _) _
  · rw [zpowers_le]; exact dH

/-- x.tech.bezout-on-exponents.04.solution -/
theorem bezout04 :
    (∀ (G : Type*) [Group G] (x y : G), x ^ 3 = y ^ 3 → x ^ 5 = y ^ 5 → x = y) ∧
    (∃ x y : Multiplicative (ZMod 2), x = 1 ∧ (∀ z, z ∈ zpowers y) ∧ x ^ 2 = y ^ 2 ∧
      x ^ 4 = y ^ 4 ∧ x ≠ y) := by
  constructor
  · intro G _ x y h3 h5
    have key : ∀ z : G, z = (z ^ 3) ^ 2 * (z ^ 5)⁻¹ := fun z => by
      rw [eq_mul_inv_iff_mul_eq, ← pow_mul, ← pow_succ']
    rw [key x, key y, h3, h5]
  · refine ⟨1, Multiplicative.ofAdd 1, rfl, fun z => ?_, by decide, by decide, by decide⟩
    have : z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2) := by revert z; decide
    rcases this with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _

def homsFromZMod (n m : ℕ) [NeZero n] :
    (ZMod n →+ ZMod m) ≃ {x : ZMod m // n • x = 0} where
  toFun f := ⟨f 1, by rw [← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]⟩
  invFun x := ZMod.lift n ⟨zmultiplesHom (ZMod m) x.1, by
    simpa [zmultiplesHom_apply, natCast_zsmul] using x.2⟩
  left_inv f := by
    ext z
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    rw [ZMod.lift_coe]
    show k • f 1 = f (k : ZMod n)
    rw [← map_zsmul, zsmul_one]
  right_inv x := by
    apply Subtype.ext
    show ZMod.lift n _ (1 : ZMod n) = x.1
    rw [← Int.cast_one, ZMod.lift_coe]
    exact one_zsmul _

/-- x.tech.bezout-on-exponents.05.solution -/
theorem bezout05 :
    Nat.card (ZMod 12 →+ ZMod 18) = 6 ∧
    (∀ x : ZMod 18, (∃ f : ZMod 12 →+ ZMod 18, f 1 = x) ↔ x ∈ ({0, 3, 6, 9, 12, 15} : Finset (ZMod 18))) ∧
    Nat.card (ZMod 12 →+ ZMod 35) = 1 := by
  have key : ∀ x : ZMod 18, (12 : ℕ) • x = 0 ↔ x ∈ ({0, 3, 6, 9, 12, 15} : Finset (ZMod 18)) := by
    decide
  refine ⟨?_, fun x => ?_, ?_⟩
  · rw [Nat.card_congr (homsFromZMod 12 18), Nat.card_eq_fintype_card]; decide
  · rw [← key]
    constructor
    · rintro ⟨f, rfl⟩
      exact (homsFromZMod 12 18 f).2
    · intro h
      exact ⟨(homsFromZMod 12 18).symm ⟨x, h⟩,
        congrArg Subtype.val ((homsFromZMod 12 18).apply_symm_apply ⟨x, h⟩)⟩
  · rw [Nat.card_congr (homsFromZMod 12 35), Nat.card_eq_fintype_card]; decide

/-- x.tech.bezout-on-exponents.06.solution -/
theorem bezout06 :
    orderOf (2 : ZMod 37) = 36 ∧ ¬ ∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD 37] := by
  constructor
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm h0 => ?_⟩
    have : ∀ m : Fin 36, 0 < m.val → (2 : ZMod 37) ^ m.val ≠ 1 := by decide +kernel
    exact this ⟨m, hm⟩ h0
  · rintro ⟨x, hx⟩
    have key : ∀ y : ZMod 37, y ^ 3 ≠ 2 := by decide +kernel
    refine key (x : ZMod 37) ?_
    have := (ZMod.intCast_eq_intCast_iff (x ^ 3) 2 37).2 hx
    simpa using this

/-- x.tech.bezout-on-exponents.07.solution -/
theorem bezout07 (G : Type*) [Group G] (h : Nat.card G = 35) :
    Nat.card (Sylow 5 G) = 1 ∧ Nat.card (Sylow 7 G) = 1 ∧ IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have f5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have f7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have size : ∀ (p q : ℕ) [Fact p.Prime], 35 = p * q → ¬ p ∣ q → q.Prime →
      ∀ P : Sylow p G, Nat.card P = p ∧ P.index = q := by
    intro p q hp e hpq hq P
    have c : Nat.card P = p := by
      rw [P.card_eq_multiplicity, h, e, Nat.factorization_mul hp.out.ne_zero hq.ne_zero,
        add_apply, hp.out.factorization_self, Nat.factorization_eq_zero_of_not_dvd hpq,
        add_zero, pow_one]
    refine ⟨c, ?_⟩
    have := (P : Subgroup G).card_mul_index
    rw [c, h, e] at this
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos this
  have one : ∀ (p q : ℕ) [Fact p.Prime], 35 = p * q → ¬ p ∣ q → q.Prime → q % p ≠ 1 →
      Nat.card (Sylow p G) = 1 := by
    intro p q _ e hpq hq hm
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have d := P.card_dvd_index
    rw [(size p q e hpq hq P).2] at d
    rcases (Nat.dvd_prime hq).1 d with d | d
    · exact d
    · have m := card_sylow_modEq_one p G
      rw [d] at m
      unfold Nat.ModEq at m
      have : 1 % p = 1 := Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt
      omega
  have n5 := one 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n7 := one 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨n5, n7, ?_⟩
  obtain ⟨P⟩ : Nonempty (Sylow 5 G) := inferInstance
  obtain ⟨R⟩ : Nonempty (Sylow 7 G) := inferInstance
  have cP := (size 5 7 (by norm_num) (by norm_num) (by norm_num) P).1
  have cR := (size 7 5 (by norm_num) (by norm_num) (by norm_num) R).1
  have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.1 n5).1
  have : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.1 n7).1
  have nP : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
  have nR : (R : Subgroup G).Normal := Sylow.normal_of_subsingleton R
  have cop : Nat.Coprime 5 7 := by norm_num
  have dis : Disjoint (P : Subgroup G) (R : Subgroup G) := by
    rw [disjoint_iff]
    apply eq_bot_of_card_eq
    have d1 := card_dvd_of_le (inf_le_left : (P : Subgroup G) ⊓ R ≤ P)
    have d2 := card_dvd_of_le (inf_le_right : (P : Subgroup G) ⊓ R ≤ R)
    rw [cP] at d1
    rw [cR] at d2
    exact Nat.dvd_one.1 (cop.gcd_eq_one ▸ Nat.dvd_gcd d1 d2)
  have gen : ∀ (p : ℕ) [Fact p.Prime] (Q : Subgroup G), Nat.card Q = p →
      ∃ x ∈ Q, orderOf x = p := by
    intro p hp Q c
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Q) p c.symm.dvd
    exact ⟨x, x.2, by rw [orderOf_coe, hx]⟩
  obtain ⟨x, xP, ox⟩ := gen 5 P cP
  obtain ⟨y, yR, oy⟩ := gen 7 R cR
  have com : Commute x y := commute_of_normal_of_disjoint _ _ nP nR dis x y xP yR
  have o : orderOf (x * y) = 35 := by
    rw [com.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ox, oy]; exact cop), ox, oy]
  exact isCyclic_of_orderOf_eq_card (x * y) (o.trans h.symm)

end Arche.Lessons.Sol.L8.B48
