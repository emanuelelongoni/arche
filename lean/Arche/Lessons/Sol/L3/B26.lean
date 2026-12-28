import Mathlib

/-! Certificates for two witnesses on permutations and the exercises on the simplicity of `A₅`.
The points `1, 2, …, n` of the atoms are `0, 1, …, n - 1` of `Fin n` here. -/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L3.B26

open Equiv Equiv.Perm

/-! ### Two involutions -/

section Involutions
variable {G : Type*} [Group G] {x y : G}

theorem dihedral_form (hx : x * x = 1) (hy : y * y = 1) {h : G}
    (hh : h ∈ Subgroup.closure ({x, y} : Set G)) :
    ∃ i : ℤ, h = (x * y) ^ i ∨ h = (x * y) ^ i * x := by
  have xi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have yi : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  set r := x * y with hr
  have conj : x * r * x⁻¹ = r⁻¹ := by
    rw [hr, mul_inv_rev, xi, yi, ← mul_assoc x x y, hx, one_mul]
  have move : ∀ i : ℤ, x * r ^ i = r ^ (-i) * x := by
    intro i
    have h1 := conj_zpow (i := i) (a := x) (b := r)
    rw [conj, inv_zpow'] at h1
    rw [h1, inv_mul_cancel_right]
  have yx : y = r⁻¹ * x := by
    rw [hr, mul_inv_rev, xi, yi, mul_assoc, hx, mul_one]
  have left_x : ∀ h : G, (∃ i : ℤ, h = r ^ i ∨ h = r ^ i * x) →
      ∃ i : ℤ, x * h = r ^ i ∨ x * h = r ^ i * x := by
    rintro h ⟨i, rfl | rfl⟩
    · exact ⟨-i, Or.inr (move i)⟩
    · refine ⟨-i, Or.inl ?_⟩
      rw [← mul_assoc, move, mul_assoc, hx, mul_one]
  have left_y : ∀ h : G, (∃ i : ℤ, h = r ^ i ∨ h = r ^ i * x) →
      ∃ i : ℤ, y * h = r ^ i ∨ y * h = r ^ i * x := by
    intro h hh
    obtain ⟨i, hi⟩ := left_x h hh
    refine ⟨-1 + i, ?_⟩
    have : y * h = r⁻¹ * (x * h) := by rw [yx, mul_assoc]
    rw [this, zpow_add, zpow_neg_one]
    rcases hi with hi | hi
    · exact Or.inl (by rw [hi])
    · exact Or.inr (by rw [hi, mul_assoc])
  induction hh using Subgroup.closure_induction_left with
  | one => exact ⟨0, Or.inl (zpow_zero _).symm⟩
  | mul_left a ha b _ ih =>
    rcases ha with rfl | rfl
    · exact left_x _ ih
    · exact left_y _ ih
  | inv_mul_cancel a ha b _ ih =>
    rcases ha with rfl | rfl
    · rw [xi]; exact left_x _ ih
    · rw [yi]; exact left_y _ ih

theorem dihedral_card [Finite G] (hx : x * x = 1) (hy : y * y = 1) :
    Nat.card (Subgroup.closure ({x, y} : Set G)) ≤ 2 * orderOf (x * y) := by
  set r := x * y with hr
  have sub : (Subgroup.closure ({x, y} : Set G) : Set G) ⊆
      (Subgroup.zpowers r : Set G) ∪ (fun g => g * x) '' (Subgroup.zpowers r : Set G) := by
    intro h hh
    obtain ⟨i, rfl | rfl⟩ := dihedral_form hx hy hh
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩
  have card : (Subgroup.zpowers r : Set G).ncard = orderOf r := by
    rw [← Nat.card_coe_set_eq]; exact Nat.card_zpowers r
  calc Nat.card (Subgroup.closure ({x, y} : Set G))
      = (Subgroup.closure ({x, y} : Set G) : Set G).ncard := Nat.card_coe_set_eq _
    _ ≤ _ := Set.ncard_le_ncard sub (Set.toFinite _)
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ orderOf r + orderOf r := by
      have := Set.ncard_image_le (f := fun g => g * x) (s := (Subgroup.zpowers r : Set G))
        (Set.toFinite _)
      omega
    _ = 2 * orderOf r := by omega

end Involutions

theorem no_two_involutions (n : ℕ) (hn : 4 ≤ n) (x y : Perm (Fin n)) (hx : x * x = 1)
    (hy : y * y = 1) : Subgroup.closure ({x, y} : Set (Perm (Fin n))) ≠ ⊤ := by
  intro htop
  have sq : ∀ g : Perm (Fin n), g ^ 3 = 1 → g ∈ Subgroup.zpowers (x * y) := by
    intro g hg
    have key : ∀ k : Perm (Fin n), k * k ∈ Subgroup.zpowers (x * y) := by
      intro k
      obtain ⟨i, rfl | rfl⟩ := dihedral_form hx hy (h := k) (htop ▸ Subgroup.mem_top _)
      · exact ⟨i + i, zpow_add _ _ _⟩
      · have xi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
        have yi : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
        have conj : x * (x * y) * x⁻¹ = (x * y)⁻¹ := by
          rw [mul_inv_rev, xi, yi, ← mul_assoc x x y, hx, one_mul]
        have h1 := conj_zpow (i := i) (a := x) (b := x * y)
        rw [conj, inv_zpow] at h1
        have : (x * y) ^ i * x * ((x * y) ^ i * x) = 1 := by
          have h2 : x * (x * y) ^ i * x = ((x * y) ^ i)⁻¹ := by
            rw [h1, xi]
          calc (x * y) ^ i * x * ((x * y) ^ i * x)
              = (x * y) ^ i * (x * (x * y) ^ i * x) := by simp only [mul_assoc]
            _ = 1 := by rw [h2, mul_inv_cancel]
        rw [this]
        exact one_mem _
    have h4 : g * g * (g * g) = g := by
      have : g * g * (g * g) = g ^ 3 * g := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [this, hg, one_mul]
    rw [← h4]
    exact mul_mem (key g) (key g)
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  let p2 : Fin n := ⟨2, by omega⟩
  let p3 : Fin n := ⟨3, by omega⟩
  have d01 : p0 ≠ p1 := by simp [p0, p1]
  have d02 : p0 ≠ p2 := by simp [p0, p2]
  have d03 : p0 ≠ p3 := by simp [p0, p3]
  have d12 : p1 ≠ p2 := by simp [p1, p2]
  have d13 : p1 ≠ p3 := by simp [p1, p3]
  have d23 : p2 ≠ p3 := by simp [p2, p3]
  have cube : ∀ q : Fin n, p0 ≠ q → p1 ≠ q → (swap p0 p1 * swap p1 q) ^ 3 = 1 := by
    intro q h0 h1
    exact (isThreeCycle_swap_mul_swap_same d01 h0 h1 |> fun h => by
      rw [swap_comm p0 p1]
      have := (isThreeCycle_swap_mul_swap_same d01.symm h1 h0).orderOf
      rw [← this]; exact pow_orderOf_eq_one _)
  obtain ⟨i, hi⟩ := sq _ (cube p2 d02 d12)
  obtain ⟨j, hj⟩ := sq _ (cube p3 d03 d13)
  have comm : (swap p0 p1 * swap p1 p2) * (swap p0 p1 * swap p1 p3) =
      (swap p0 p1 * swap p1 p3) * (swap p0 p1 * swap p1 p2) := by
    rw [← hi, ← hj]
    exact (Commute.refl (x * y)).zpow_zpow i j
  have := congrArg (fun f : Perm (Fin n) => f p0) comm
  simp only [Perm.mul_apply] at this
  have e1 : swap p1 p3 p0 = p0 := swap_apply_of_ne_of_ne d01 d03
  have e2 : swap p1 p2 p0 = p0 := swap_apply_of_ne_of_ne d01 d02
  have e3 : swap p0 p1 p2 = p2 := swap_apply_of_ne_of_ne d02.symm d12.symm
  have e4 : swap p0 p1 p3 = p3 := swap_apply_of_ne_of_ne d03.symm d13.symm
  rw [e1, e2, swap_apply_left, swap_apply_left, swap_apply_left, e3, e4] at this
  exact d23 this

/-- Main part of `grp.permutations.false-two-involutions-generate-sn.witness`. -/
theorem two_involutions_witness :
    (¬ ∀ n : ℕ, 3 ≤ n → ∃ x y : Perm (Fin n), orderOf x = 2 ∧ orderOf y = 2 ∧
      Subgroup.closure ({x, y} : Set (Perm (Fin n))) = ⊤) ∧
    (∀ (G : Type) [Group G] (x y : G), orderOf x = 2 → orderOf y = 2 →
      x * (x * y) * x⁻¹ = y * x ∧ y * x = (x * y)⁻¹ ∧
      ∀ h ∈ Subgroup.closure ({x, y} : Set G),
        ∃ i : ℤ, h = (x * y) ^ i ∨ h = (x * y) ^ i * x) ∧
    (∀ g : Perm (Fin 4), orderOf g ≤ 4) ∧
    (∀ x y : Perm (Fin 4), orderOf x = 2 → orderOf y = 2 →
      Nat.card (Subgroup.closure ({x, y} : Set (Perm (Fin 4)))) ≤ 8 ∧
      Subgroup.closure ({x, y} : Set (Perm (Fin 4))) ≠ ⊤) ∧
    (∃ x y : Perm (Fin 4), orderOf x = 2 ∧ orderOf y = 2 ∧
      Nat.card (Subgroup.closure ({x, y} : Set (Perm (Fin 4)))) = 8) ∧
    Nat.card (Perm (Fin 4)) = 24 ∧
    (orderOf (swap (0 : Fin 3) 1) = 2 ∧ orderOf (swap (1 : Fin 3) 2) = 2 ∧
      Subgroup.closure ({swap 0 1, swap 1 2} : Set (Perm (Fin 3))) = ⊤) ∧
    (∀ g : Perm (Fin 1), orderOf g ≠ 2) ∧
    (orderOf (swap (0 : Fin 2) 1) = 2 ∧
      Subgroup.closure ({swap 0 1, swap 0 1} : Set (Perm (Fin 2))) = ⊤) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ x y : Perm (Fin n), orderOf x = 2 → orderOf y = 2 →
      Subgroup.closure ({x, y} : Set (Perm (Fin n))) ≠ ⊤) := by
  have inv : ∀ (G : Type) [Group G] (x : G), orderOf x = 2 → x * x = 1 := by
    intro G _ x h
    rw [← pow_two, ← h, pow_orderOf_eq_one]
  have general : ∀ n : ℕ, 4 ≤ n → ∀ x y : Perm (Fin n), orderOf x = 2 → orderOf y = 2 →
      Subgroup.closure ({x, y} : Set (Perm (Fin n))) ≠ ⊤ := fun n hn x y hx hy =>
    no_two_involutions n hn x y (inv _ x hx) (inv _ y hy)
  have four : ∀ g : Perm (Fin 4), orderOf g ≤ 4 := by
    intro g
    have h : ∀ g : Perm (Fin 4), g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 4 = 1 := by decide +kernel
    rcases h g with h | h | h
    · exact (orderOf_le_of_pow_eq_one (by norm_num) h).trans (by norm_num)
    · exact (orderOf_le_of_pow_eq_one (by norm_num) h).trans (by norm_num)
    · exact orderOf_le_of_pow_eq_one (by norm_num) h
  have two : ∀ (n : ℕ) (g : Perm (Fin n)), g * g = 1 → g ≠ 1 → orderOf g = 2 := by
    intro n g h h1
    exact orderOf_eq_prime (by rw [pow_two, h]) h1
  refine ⟨?_, ?_, four, ?_, ?_, ?_, ?_, ?_, ?_, general⟩
  · intro h
    obtain ⟨x, y, hx, hy, ht⟩ := h 4 (by norm_num)
    exact general 4 le_rfl x y hx hy ht
  · intro G _ x y hx hy
    have x2 := inv G x hx
    have y2 := inv G y hy
    have xi : x⁻¹ = x := inv_eq_of_mul_eq_one_right x2
    have yi : y⁻¹ = y := inv_eq_of_mul_eq_one_right y2
    refine ⟨?_, ?_, fun h hh => dihedral_form x2 y2 hh⟩
    · rw [xi, ← mul_assoc x x y, x2, one_mul]
    · rw [mul_inv_rev, xi, yi]
  · intro x y hx hy
    refine ⟨?_, general 4 le_rfl x y hx hy⟩
    have := dihedral_card (inv _ x hx) (inv _ y hy)
    have := four (x * y)
    omega
  · have x2 : (swap (0 : Fin 4) 2) * swap 0 2 = 1 := by decide
    have y2 : (swap (0 : Fin 4) 1 * swap 2 3) * (swap 0 1 * swap 2 3) = 1 := by decide
    refine ⟨swap 0 2, swap 0 1 * swap 2 3, two 4 _ x2 (by decide), two 4 _ y2 (by decide), ?_⟩
    set x : Perm (Fin 4) := swap 0 2
    set y : Perm (Fin 4) := swap 0 1 * swap 2 3
    apply le_antisymm
    · have := dihedral_card x2 y2
      have : orderOf (x * y) ≤ 4 := four _
      omega
    · have mx : x ∈ Subgroup.closure ({x, y} : Set (Perm (Fin 4))) :=
        Subgroup.subset_closure (Or.inl rfl)
      have my : y ∈ Subgroup.closure ({x, y} : Set (Perm (Fin 4))) :=
        Subgroup.subset_closure (Or.inr rfl)
      let L : Finset (Perm (Fin 4)) := {1, x, y, x * y, y * x, x * y * x, y * x * y, x * y * x * y}
      have hL : L.card = 8 := by decide +kernel
      have sub : (L : Set (Perm (Fin 4))) ⊆ Subgroup.closure ({x, y} : Set (Perm (Fin 4))) := by
        intro g hg
        simp only [L, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
            | exact one_mem _
            | exact mx
            | exact my
            | exact mul_mem mx my
            | exact mul_mem my mx
            | exact mul_mem (mul_mem mx my) mx
            | exact mul_mem (mul_mem my mx) my
            | exact mul_mem (mul_mem (mul_mem mx my) mx) my
      have := Set.ncard_le_ncard sub (Set.toFinite _)
      rw [Set.ncard_coe_finset, hL] at this
      rw [← Nat.card_coe_set_eq] at this
      exact this
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  · refine ⟨two 3 _ (by decide) (by decide), two 3 _ (by decide) (by decide), ?_⟩
    rw [eq_top_iff]
    intro g _
    have a : swap (0 : Fin 3) 1 ∈ Subgroup.closure ({swap 0 1, swap 1 2} : Set (Perm (Fin 3))) :=
      Subgroup.subset_closure (Or.inl rfl)
    have b : swap (1 : Fin 3) 2 ∈ Subgroup.closure ({swap 0 1, swap 1 2} : Set (Perm (Fin 3))) :=
      Subgroup.subset_closure (Or.inr rfl)
    have h : ∀ g : Perm (Fin 3), g = 1 ∨ g = swap 0 1 ∨ g = swap 1 2 ∨ g = swap 0 1 * swap 1 2 ∨
        g = swap 1 2 * swap 0 1 ∨ g = swap 0 1 * swap 1 2 * swap 0 1 := by decide
    rcases h g with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact a
    · exact b
    · exact mul_mem a b
    · exact mul_mem b a
    · exact mul_mem (mul_mem a b) a
  · intro g h
    rw [Subsingleton.elim g 1, orderOf_one] at h
    omega
  · refine ⟨two 2 _ (by decide) (by decide), ?_⟩
    rw [eq_top_iff]
    intro g _
    have h : ∀ g : Perm (Fin 2), g = 1 ∨ g = swap 0 1 := by decide
    rcases h g with rfl | rfl
    · exact one_mem _
    · exact Subgroup.subset_closure (Or.inl rfl)

/-! ### A union of classes of the right size -/

/-- `grp.permutations.false-union-of-classes-of-right-size-is-a-subgroup.witness` -/
theorem union_of_classes_witness :
    (¬ ∀ (G : Type) [Group G] [Finite G] (S : Set G), (∀ x ∈ S, ∀ g : G, g * x * g⁻¹ ∈ S) →
      (1 : G) ∈ S → S.ncard ∣ Nat.card G → ∃ H : Subgroup G, H.Normal ∧ (H : Set G) = S) ∧
    (let S : Set (Perm (Fin 5)) := {g | g = 1 ∨ g.cycleType = {2, 2} ∨ g.cycleType = {5}};
      (∀ x ∈ S, ∀ g, g * x * g⁻¹ ∈ S) ∧
      (∀ x y : Perm (Fin 5), x.cycleType = y.cycleType → IsConj x y) ∧
      {g : Perm (Fin 5) | g.cycleType = {2, 2}}.ncard = 15 ∧
      {g : Perm (Fin 5) | g.cycleType = {5}}.ncard = 24 ∧
      (1 : Perm (Fin 5)) ∈ S ∧ S.ncard = 40 ∧ Nat.card (Perm (Fin 5)) = 120 ∧ 40 ∣ 120 ∧
      (swap 0 1 * swap 2 3 : Perm (Fin 5)) ∈ S ∧ (c[0, 1, 2, 3, 4] : Perm (Fin 5)) ∈ S ∧
      (swap 0 1 * swap 2 3 : Perm (Fin 5)) * c[0, 1, 2, 3, 4] = c[1, 3, 4] ∧
      (c[1, 3, 4] : Perm (Fin 5)).IsThreeCycle ∧ (c[1, 3, 4] : Perm (Fin 5)) ∉ S ∧
      ¬ ∃ H : Subgroup (Perm (Fin 5)), (H : Set (Perm (Fin 5))) = S) ∧
    (let T : Set (Multiplicative (ZMod 4)) := {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1};
      (∀ x g : Multiplicative (ZMod 4), g * x * g⁻¹ = x) ∧
      (1 : Multiplicative (ZMod 4)) ∈ T ∧ T.ncard = 2 ∧ Nat.card (Multiplicative (ZMod 4)) = 4 ∧
      Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd 1 ∉ T ∧
      ¬ ∃ H : Subgroup (Multiplicative (ZMod 4)), (H : Set _) = T) := by
  have S5 : let S : Set (Perm (Fin 5)) := {g | g = 1 ∨ g.cycleType = {2, 2} ∨ g.cycleType = {5}};
      (∀ x ∈ S, ∀ g, g * x * g⁻¹ ∈ S) ∧
      (∀ x y : Perm (Fin 5), x.cycleType = y.cycleType → IsConj x y) ∧
      {g : Perm (Fin 5) | g.cycleType = {2, 2}}.ncard = 15 ∧
      {g : Perm (Fin 5) | g.cycleType = {5}}.ncard = 24 ∧
      (1 : Perm (Fin 5)) ∈ S ∧ S.ncard = 40 ∧ Nat.card (Perm (Fin 5)) = 120 ∧ 40 ∣ 120 ∧
      (swap 0 1 * swap 2 3 : Perm (Fin 5)) ∈ S ∧ (c[0, 1, 2, 3, 4] : Perm (Fin 5)) ∈ S ∧
      (swap 0 1 * swap 2 3 : Perm (Fin 5)) * c[0, 1, 2, 3, 4] = c[1, 3, 4] ∧
      (c[1, 3, 4] : Perm (Fin 5)).IsThreeCycle ∧ (c[1, 3, 4] : Perm (Fin 5)) ∉ S ∧
      ¬ ∃ H : Subgroup (Perm (Fin 5)), (H : Set (Perm (Fin 5))) = S := by
    intro S
    have c22 : {g : Perm (Fin 5) | g.cycleType = {2, 2}}.ncard = 15 := by
      have : ({g : Perm (Fin 5) | g.cycleType = {2, 2}} : Set _) =
          (({g | g.cycleType = {2, 2}} : Finset (Perm (Fin 5))) : Set _) := by simp
      rw [this, Set.ncard_coe_finset, card_of_cycleType]; decide
    have c5 : {g : Perm (Fin 5) | g.cycleType = {5}}.ncard = 24 := by
      have : ({g : Perm (Fin 5) | g.cycleType = {5}} : Set _) =
          (({g | g.cycleType = {5}} : Finset (Perm (Fin 5))) : Set _) := by simp
      rw [this, Set.ncard_coe_finset, card_of_cycleType]; decide
    have prod : (swap 0 1 * swap 2 3 : Perm (Fin 5)) * c[0, 1, 2, 3, 4] = c[1, 3, 4] := by decide
    have three : (c[1, 3, 4] : Perm (Fin 5)).IsThreeCycle := by
      have : (c[1, 3, 4] : Perm (Fin 5)) = swap 1 3 * swap 3 4 := by decide
      rw [this, swap_comm 1 3]
      exact isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
    have m22 : (swap 0 1 * swap 2 3 : Perm (Fin 5)) ∈ S := by
      refine Or.inr (Or.inl ?_)
      rw [Disjoint.cycleType_mul, (isCycle_swap (by decide : (0:Fin 5) ≠ 1)).cycleType,
        (isCycle_swap (by decide : (2:Fin 5) ≠ 3)).cycleType,
        card_supportFinset_swap (by decide), card_supportFinset_swap (by decide)]
      · rfl
      · intro p; revert p; decide
    have m5 : (c[0, 1, 2, 3, 4] : Perm (Fin 5)) ∈ S := by
      refine Or.inr (Or.inr ?_)
      have h : (c[0, 1, 2, 3, 4] : Perm (Fin 5)) = finRotate 5 := by decide
      rw [h]
      exact cycleType_finRotate
    have out : (c[1, 3, 4] : Perm (Fin 5)) ∉ S := by
      rintro (h | h | h)
      · exact absurd h (by decide)
      · rw [three.cycleType] at h; exact absurd h (by decide)
      · rw [three.cycleType] at h; exact absurd h (by decide)
    refine ⟨?_, fun x y h => isConj_iff_cycleType_eq.mpr h, c22, c5, Or.inl rfl, ?_, ?_,
      by norm_num, m22, m5, prod, three, out, ?_⟩
    · rintro x (rfl | h | h) g
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by rwa [cycleType_conj]))
      · exact Or.inr (Or.inr (by rwa [cycleType_conj]))
    · have : S = insert 1 ({g : Perm (Fin 5) | g.cycleType = {2, 2}} ∪
          {g : Perm (Fin 5) | g.cycleType = {5}}) := by
        ext g
        simp [S]
      have d : Disjoint {g : Perm (Fin 5) | g.cycleType = {2, 2}}
          {g : Perm (Fin 5) | g.cycleType = {5}} := by
        rw [Set.disjoint_left]
        intro g h h'
        simp only [Set.mem_ofPred_eq] at h h'
        rw [h] at h'; exact absurd h' (by decide)
      have n : (1 : Perm (Fin 5)) ∉ {g : Perm (Fin 5) | g.cycleType = {2, 2}} ∪
          {g : Perm (Fin 5) | g.cycleType = {5}} := by
        simp only [Set.mem_union, Set.mem_ofPred_eq, cycleType_one]; decide
      rw [this, Set.ncard_insert_of_notMem n (Set.toFinite _),
        Set.ncard_union_eq d (Set.toFinite _) (Set.toFinite _), c22, c5]
    · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
    · rintro ⟨H, hH⟩
      apply out
      rw [← hH, ← prod]
      rw [← hH] at m22 m5
      exact H.mul_mem m22 m5
  have Z4 : let T : Set (Multiplicative (ZMod 4)) :=
        {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1};
      (∀ x g : Multiplicative (ZMod 4), g * x * g⁻¹ = x) ∧
      (1 : Multiplicative (ZMod 4)) ∈ T ∧ T.ncard = 2 ∧ Nat.card (Multiplicative (ZMod 4)) = 4 ∧
      Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd 1 ∉ T ∧
      ¬ ∃ H : Subgroup (Multiplicative (ZMod 4)), (H : Set _) = T := by
    intro T
    have out : Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd 1 ∉ T := by
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    refine ⟨fun x g => by rw [mul_comm g x, mul_inv_cancel_right], Or.inl rfl,
      Set.ncard_pair (by decide), by simp [Nat.card_eq_fintype_card], out, ?_⟩
    rintro ⟨H, hH⟩
    apply out
    have h1 : Multiplicative.ofAdd (1 : ZMod 4) ∈ H := by
      rw [← SetLike.mem_coe, hH]; exact Or.inr rfl
    rw [← hH]
    exact mul_mem h1 h1
  refine ⟨?_, S5, Z4⟩
  intro h
  obtain ⟨cl, -, -, -, one, card, total, dvd, -, -, -, -, -, no⟩ := S5
  obtain ⟨H, -, hH⟩ := h (Perm (Fin 5)) _ cl one (by rw [card, total]; exact dvd)
  exact no ⟨H, hH⟩

/-! ### Exercise 1: two computations -/

theorem case_double : ∀ a b c d f : Fin 5, [a, b, c, d, f].Nodup →
    let x := swap a b * swap c d
    let g := swap a b * swap b f
    g * x * g⁻¹ = swap b f * swap c d ∧ x * (g * x * g⁻¹) = swap a b * swap b f ∧
      (swap c d * swap c d = 1) ∧ Commute (swap b f) (swap c d) := by
  unfold Commute SemiconjBy; decide +kernel

/-- `x.grp.permutations.a5-simple.01.solution` -/
theorem exercise01 :
    (let x : Perm (Fin 5) := swap 0 2 * swap 1 4
      let g : Perm (Fin 5) := c[0, 2, 3]
      g 0 = 2 ∧ g 2 = 3 ∧ g 3 = 0 ∧ g 1 = 1 ∧ g 4 = 4 ∧
      g * x * g⁻¹ = swap 2 3 * swap 1 4 ∧
      x * (g * x * g⁻¹) = swap 0 2 * swap 2 3 ∧
      x * (g * x * g⁻¹) = c[0, 2, 3]) ∧
    (let x : Perm (Fin 5) := c[0, 2, 4, 1, 3]
      let g : Perm (Fin 5) := c[0, 2, 4]
      g * x * g⁻¹ = c[2, 4, 0, 1, 3] ∧ g * x * g⁻¹ = c[0, 1, 3, 2, 4] ∧
      x⁻¹ = c[3, 1, 4, 2, 0] ∧ x⁻¹ = c[0, 3, 1, 4, 2] ∧
      g * x * g⁻¹ * x⁻¹ = c[0, 2, 1]) := by
  decide +kernel

/-! ### Exercise 2: unions of classes of `S₅` -/

def types : Finset (Multiset ℕ) := {0, {2}, {2, 2}, {3}, {3, 2}, {4}, {5}}

def U (T : Finset (Multiset ℕ)) : Set (Perm (Fin 5)) := {g | g.cycleType ∈ T}

def size (m : Multiset ℕ) : ℕ :=
  if m = 0 then 1 else if m = {2} then 10 else if m = {2, 2} then 15 else if m = {3} then 20
  else if m = {3, 2} then 20 else if m = {4} then 30 else 24

theorem type_mem : ∀ g : Perm (Fin 5), g.cycleType ∈ types := by
  intro g
  have h2 : ∀ a ∈ g.cycleType, 2 ≤ a := fun a ha => two_le_of_mem_cycleType ha
  have hs : g.cycleType.sum ≤ 5 := by
    rw [sum_cycleType]
    exact (Finset.card_le_univ _).trans (by simp)
  have key : ∀ m : Multiset ℕ, (∀ a ∈ m, 2 ≤ a) → m.sum ≤ 5 → m ∈ types := by
    intro m h2 hs
    have hcard : m.card ≤ 2 := by
      have := Multiset.card_nsmul_le_sum h2
      rw [smul_eq_mul] at this
      omega
    have le : ∀ a ∈ m, a ≤ 5 := fun a ha => (Multiset.le_sum_of_mem ha).trans hs
    rcases Nat.lt_or_ge m.card 1 with h | h
    · rw [Multiset.card_eq_zero.mp (by omega : m.card = 0)]; decide
    rcases Nat.lt_or_ge m.card 2 with h' | h'
    · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (by omega : m.card = 1)
      have l := h2 a (by simp)
      have u := le a (by simp)
      interval_cases a <;> decide
    · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp (by omega : m.card = 2)
      have la := h2 a (by simp)
      have lb := h2 b (by simp)
      simp at hs
      have ua : a ≤ 3 := by omega
      have ub : b ≤ 3 := by omega
      interval_cases a <;> interval_cases b <;> first | omega | decide
  exact key _ h2 hs

theorem class_size : ∀ m ∈ types,
    (Finset.univ.filter fun g : Perm (Fin 5) => g.cycleType = m).card = size m := by
  intro m hm
  rw [card_of_cycleType]
  revert m
  decide

theorem card_U (T : Finset (Multiset ℕ)) (hT : T ⊆ types) : (U T).ncard = ∑ m ∈ T, size m := by
  have : U T = ((Finset.univ.filter fun g : Perm (Fin 5) => g.cycleType ∈ T : Finset _) : Set _) := by
    ext g; simp [U]
  rw [this, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise (f := cycleType) (t := T)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [← class_size m (hT hm), Finset.filter_filter]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hm, h⟩⟩
  · intro g hg
    simpa using hg

def T1 : Finset (Multiset ℕ) := {0}
def T40 : Finset (Multiset ℕ) := {0, {2, 2}, {5}}
def T60 : Finset (Multiset ℕ) := {0, {2, 2}, {3}, {5}}
def T60' : Finset (Multiset ℕ) := {0, {2, 2}, {3, 2}, {5}}

theorem arithmetic : ∀ T ∈ types.powerset, (0 : Multiset ℕ) ∈ T → (∑ m ∈ T, size m) ∣ 120 →
    T = T1 ∨ T = T40 ∨ T = T60 ∨ T = T60' ∨ T = types := by decide +kernel

theorem mem_divisors_list : Nat.divisors 120 =
    {1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120} := by decide +kernel

theorem sums :
    let M : Multiset ℕ := {10, 15, 20, 20, 30, 24}
    (M.powersetCard 1).map Multiset.sum = {10, 15, 20, 20, 24, 30} ∧
    ((M.powersetCard 2).map Multiset.sum).toFinset = {25, 30, 34, 35, 39, 40, 44, 45, 50, 54} ∧
    (∀ s ∈ M.powersetCard 2, s.sum = 39 → s = {15, 24}) ∧
    (M.powersetCard 3).map Multiset.sum =
      {45, 45, 49, 50, 54, 54, 55, 55, 59, 59, 60, 60, 64, 64, 65, 65, 69, 70, 74, 74} ∧
    (∀ s ∈ M.powersetCard 3, s.sum = 59 → s = {15, 20, 24}) ∧
    Nat.choose 6 3 = 20 ∧
    (∀ s ∈ M.powersetCard 4, 65 ≤ s.sum) ∧
    M.sum = 119 := by decide +kernel

theorem conj_U (T : Finset (Multiset ℕ)) : ∀ x ∈ U T, ∀ g : Perm (Fin 5), g * x * g⁻¹ ∈ U T := by
  intro x hx g
  simpa [U, cycleType_conj] using hx

theorem U1 : U T1 = ((⊥ : Subgroup (Perm (Fin 5))) : Set (Perm (Fin 5))) := by
  ext g
  simp [U, T1, cycleType_eq_zero]

theorem sign_iff : ∀ m ∈ types, ∀ g : Perm (Fin 5), g.cycleType = m → (sign g = 1 ↔ m ∈ T60) := by
  intro m hm g hg
  rw [sign_of_cycleType, hg]
  clear hg
  revert hm
  revert m
  decide +kernel

theorem U60 : U T60 = (alternatingGroup (Fin 5) : Set (Perm (Fin 5))) := by
  ext g
  rw [SetLike.mem_coe, mem_alternatingGroup]
  exact (sign_iff _ (type_mem g) g rfl).symm

theorem Uall : U types = ((⊤ : Subgroup (Perm (Fin 5))) : Set (Perm (Fin 5))) := by
  ext g
  simp [U, type_mem g]

theorem bad40 :
    (swap 0 1 * swap 2 3 : Perm (Fin 5)) ∈ U T40 ∧ (swap 0 1 * swap 2 4 : Perm (Fin 5)) ∈ U T40 ∧
    (swap 0 1 * swap 2 3 : Perm (Fin 5)) * (swap 0 1 * swap 2 4) = swap 2 3 * swap 2 4 ∧
    (swap 2 3 * swap 2 4 : Perm (Fin 5)) = c[2, 4, 3] ∧
    (swap 2 3 * swap 2 4 : Perm (Fin 5)) ∉ U T40 := by
  have two : ∀ a b c d : Fin 5, a ≠ b → c ≠ d → Disjoint (swap a b) (swap c d) →
      (swap a b * swap c d).cycleType = {2, 2} := by
    intro a b c d hab hcd h
    rw [h.cycleType_mul, (isCycle_swap hab).cycleType, (isCycle_swap hcd).cycleType,
      card_supportFinset_swap hab, card_supportFinset_swap hcd]
    rfl
  have three : (swap 2 3 * swap 2 4 : Perm (Fin 5)).cycleType = {3} :=
    (isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)).cycleType
  have m1 := two 0 1 2 3 (by decide) (by decide) (fun p => by revert p; decide)
  have m2 := two 0 1 2 4 (by decide) (by decide) (fun p => by revert p; decide)
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · change cycleType _ ∈ T40
    rw [m1]; decide
  · change cycleType _ ∈ T40
    rw [m2]; decide
  · change cycleType _ ∉ T40
    rw [three]; decide

theorem bad60 :
    let y : Perm (Fin 5) := c[0, 1, 2] * swap 3 4
    y ∈ U T60' ∧ y * y = c[0, 2, 1] ∧ y * y ∉ U T60' := by
  intro y
  have hy : y = c[0, 1, 2] * swap 3 4 := rfl
  have t : (c[0, 1, 2] : Perm (Fin 5)).IsThreeCycle := by
    have h : (c[0, 1, 2] : Perm (Fin 5)) = swap 0 1 * swap 0 2 ∨
        (c[0, 1, 2] : Perm (Fin 5)) = swap 1 0 * swap 1 2 ∨
        (c[0, 1, 2] : Perm (Fin 5)) = swap 2 0 * swap 2 1 := by decide
    rcases h with h | h | h <;> rw [h] <;>
      exact isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have d : Disjoint (c[0, 1, 2] : Perm (Fin 5)) (swap 3 4) := fun p => by revert p; decide
  have m1 : y.cycleType = {3, 2} := by
    rw [hy, d.cycleType_mul, t.cycleType, (isCycle_swap (by decide : (3 : Fin 5) ≠ 4)).cycleType,
      card_supportFinset_swap (by decide)]
    rfl
  have sq : y * y = c[0, 2, 1] := by rw [hy]; decide
  have m2 : (c[0, 2, 1] : Perm (Fin 5)).cycleType = {3} := by
    have h : (c[0, 2, 1] : Perm (Fin 5)) = c[0, 1, 2] * c[0, 1, 2] := by decide
    have h' : (c[0, 1, 2] : Perm (Fin 5)) * c[0, 1, 2] = (c[0, 1, 2])⁻¹ := by decide
    rw [h, h', cycleType_inv, t.cycleType]
  refine ⟨?_, sq, ?_⟩
  · change cycleType _ ∈ T60'
    rw [m1]; decide
  · change cycleType _ ∉ T60'
    rw [sq, m2]; decide

/-- A union of classes is the set of elements of the cycle types that it meets. -/
theorem union_eq (S : Set (Perm (Fin 5))) (hS : ∀ x ∈ S, ∀ g : Perm (Fin 5), g * x * g⁻¹ ∈ S)
    (h1 : (1 : Perm (Fin 5)) ∈ S) : ∃ T, T ⊆ types ∧ (0 : Multiset ℕ) ∈ T ∧ S = U T := by
  classical
  refine ⟨types.filter fun m => ∃ g ∈ S, g.cycleType = m, Finset.filter_subset _ _, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨by decide, 1, h1, cycleType_one⟩
  · ext g
    simp only [U, Set.mem_ofPred_eq, Finset.mem_filter]
    constructor
    · exact fun h => ⟨type_mem g, g, h, rfl⟩
    · rintro ⟨-, x, hx, e⟩
      obtain ⟨c, rfl⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr e)
      exact hS x hx c

theorem five (S : Set (Perm (Fin 5))) (hS : ∀ x ∈ S, ∀ g : Perm (Fin 5), g * x * g⁻¹ ∈ S)
    (h1 : (1 : Perm (Fin 5)) ∈ S) (d : S.ncard ∣ 120) :
    S = U T1 ∨ S = U T40 ∨ S = U T60 ∨ S = U T60' ∨ S = U types := by
  obtain ⟨T, sub, z, rfl⟩ := union_eq S hS h1
  rw [card_U T sub] at d
  rcases arithmetic T (Finset.mem_powerset.mpr sub) z d with rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Main part of `x.grp.permutations.a5-simple.02.solution`. -/
theorem exercise02 :
    (∀ x y : Perm (Fin 5), IsConj x y ↔ x.cycleType = y.cycleType) ∧
    (∀ S : Set (Perm (Fin 5)),
      ((∀ x ∈ S, ∀ g : Perm (Fin 5), g * x * g⁻¹ ∈ S) ∧ (1 : Perm (Fin 5)) ∈ S ∧ S.ncard ∣ 120) ↔
      (S = U T1 ∨ S = U T40 ∨ S = U T60 ∨ S = U T60' ∨ S = U types)) ∧
    ((U T1).ncard = 1 ∧ (U T40).ncard = 40 ∧ (U T60).ncard = 60 ∧ (U T60').ncard = 60 ∧
      (U types).ncard = 120) ∧
    (∀ S : Set (Perm (Fin 5)),
      ((∀ x ∈ S, ∀ g : Perm (Fin 5), g * x * g⁻¹ ∈ S) ∧ (1 : Perm (Fin 5)) ∈ S ∧ S.ncard ∣ 120) →
      ((∃ H : Subgroup (Perm (Fin 5)), (H : Set (Perm (Fin 5))) = S) ↔
        S = U T1 ∨ S = U T60 ∨ S = U types)) ∧
    U T1 = {1} ∧ U T60 = (alternatingGroup (Fin 5) : Set (Perm (Fin 5))) ∧ U types = Set.univ ∧
    (∀ N : Subgroup (Perm (Fin 5)), N.Normal ↔ N = ⊥ ∨ N = alternatingGroup (Fin 5) ∨ N = ⊤) := by
  have c1 : (U T1).ncard = 1 := by rw [card_U _ (by decide)]; decide
  have c40 : (U T40).ncard = 40 := by rw [card_U _ (by decide)]; decide +kernel
  have c60 : (U T60).ncard = 60 := by rw [card_U _ (by decide)]; decide +kernel
  have c60' : (U T60').ncard = 60 := by rw [card_U _ (by decide)]; decide +kernel
  have call : (U types).ncard = 120 := by rw [card_U _ subset_rfl]; decide +kernel
  have one : ∀ T, (0 : Multiset ℕ) ∈ T → (1 : Perm (Fin 5)) ∈ U T := by
    intro T h
    simpa [U] using h
  have no40 : ¬ ∃ H : Subgroup (Perm (Fin 5)), (H : Set (Perm (Fin 5))) = U T40 := by
    rintro ⟨H, hH⟩
    obtain ⟨a, b, p, -, out⟩ := bad40
    apply out
    rw [← p, ← hH]
    rw [← hH] at a b
    exact H.mul_mem a b
  have no60 : ¬ ∃ H : Subgroup (Perm (Fin 5)), (H : Set (Perm (Fin 5))) = U T60' := by
    rintro ⟨H, hH⟩
    obtain ⟨a, -, out⟩ := bad60
    apply out
    rw [← hH]
    rw [← hH] at a
    exact H.mul_mem a a
  have subs : ∀ S : Set (Perm (Fin 5)),
      ((∀ x ∈ S, ∀ g : Perm (Fin 5), g * x * g⁻¹ ∈ S) ∧ (1 : Perm (Fin 5)) ∈ S ∧ S.ncard ∣ 120) →
      ((∃ H : Subgroup (Perm (Fin 5)), (H : Set (Perm (Fin 5))) = S) ↔
        S = U T1 ∨ S = U T60 ∨ S = U types) := by
    rintro S ⟨hS, h1, d⟩
    constructor
    · intro ex
      rcases five S hS h1 d with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd ex no40
      · exact Or.inr (Or.inl rfl)
      · exact absurd ex no60
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨⊥, U1.symm⟩
      · exact ⟨_, U60.symm⟩
      · exact ⟨⊤, Uall.symm⟩
  refine ⟨fun x y => isConj_iff_cycleType_eq, ?_, ⟨c1, c40, c60, c60', call⟩, subs,
    by rw [U1]; rfl, U60, by rw [Uall]; rfl, ?_⟩
  · intro S
    constructor
    · rintro ⟨hS, h1, d⟩
      exact five S hS h1 d
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨conj_U _, one _ (by decide), by rw [c1]; norm_num⟩
      · exact ⟨conj_U _, one _ (by decide), by rw [c40]; norm_num⟩
      · exact ⟨conj_U _, one _ (by decide), by rw [c60]; norm_num⟩
      · exact ⟨conj_U _, one _ (by decide), by rw [c60']; norm_num⟩
      · exact ⟨conj_U _, one _ (by decide), by rw [call]⟩
  · intro N
    constructor
    · intro hN
      have P : (∀ x ∈ (N : Set (Perm (Fin 5))), ∀ g : Perm (Fin 5), g * x * g⁻¹ ∈ (N : Set _)) ∧
          (1 : Perm (Fin 5)) ∈ (N : Set (Perm (Fin 5))) ∧ (N : Set (Perm (Fin 5))).ncard ∣ 120 := by
        refine ⟨fun x hx g => hN.conj_mem x hx g, N.one_mem, ?_⟩
        have h := N.card_subgroup_dvd_card
        have t : Nat.card (Perm (Fin 5)) = 120 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
        rw [t, ← SetLike.coe_sort_coe, Nat.card_coe_set_eq] at h
        exact h
      rcases (subs _ P).mp ⟨N, rfl⟩ with h | h | h
      · rw [U1] at h; exact Or.inl (SetLike.coe_injective h)
      · rw [U60] at h; exact Or.inr (Or.inl (SetLike.coe_injective h))
      · rw [Uall] at h; exact Or.inr (Or.inr (SetLike.coe_injective h))
    · rintro (rfl | rfl | rfl) <;> infer_instance

/-! ### `A₄` and `A₅` -/

abbrev A4 := alternatingGroup (Fin 4)
abbrev A5 := alternatingGroup (Fin 5)

theorem card_A4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem card_A5 : Nat.card A5 = 60 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem a5_simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)

/-- The class of `x` in `A₄`. -/
def cl4 (x : A4) : Finset A4 := Finset.univ.image fun g => g * x * g⁻¹

set_option synthInstance.maxSize 1000 in
theorem a4_facts : ∀ x : A4, x ^ 3 = 1 → x ≠ 1 →
    (cl4 x).card = 4 ∧ (∀ g : A4, g * x * g⁻¹ ≠ x⁻¹) ∧ x ^ 2 = x⁻¹ ∧
    ({1} ∪ cl4 x ∪ cl4 x⁻¹ : Finset A4).card = 9 ∧
    (∀ y : A4, y ^ 3 = 1 → y ≠ 1 → (∃ g, g * x * g⁻¹ = y) ∨ (∃ g, g * x⁻¹ * g⁻¹ = y)) ∧
    cl4 x⁻¹ = (cl4 x).image (·⁻¹) := by
  unfold cl4; decide +kernel

theorem a4_three {x : A4} (hx : (x : Perm (Fin 4)).IsThreeCycle) : x ^ 3 = 1 ∧ x ≠ 1 := by
  have h := hx.orderOf
  rw [Subgroup.orderOf_coe] at h
  refine ⟨by rw [← h]; exact pow_orderOf_eq_one x, fun e => ?_⟩
  rw [e, orderOf_one] at h
  omega

theorem cl4_mem (N : Subgroup A4) [hN : N.Normal] {x : A4} (hx : x ∈ N) {y : A4} (hy : y ∈ cl4 x) :
    y ∈ N := by
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hy
  exact hN.conj_mem x hx g

theorem a4_nine (N : Subgroup A4) [N.Normal] {x : A4} (hx : x ∈ N)
    (h : (x : Perm (Fin 4)).IsThreeCycle) : 9 ≤ Nat.card N := by
  obtain ⟨h3, h1⟩ := a4_three h
  have nine := (a4_facts x h3 h1).2.2.2.1
  have sub : (({1} ∪ cl4 x ∪ cl4 x⁻¹ : Finset A4) : Set A4) ⊆ N := by
    intro y hy
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff,
      Finset.mem_coe] at hy
    rcases hy with (rfl | hy) | hy
    · exact N.one_mem
    · exact cl4_mem N hx hy
    · exact cl4_mem N (inv_mem hx) hy
  have := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_coe_finset, nine] at this
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
  exact this

theorem a4_top (N : Subgroup A4) [N.Normal] {x : A4} (hx : x ∈ N)
    (h : (x : Perm (Fin 4)).IsThreeCycle) : N = ⊤ := by
  have h9 := a4_nine N hx h
  have dvd := N.card_subgroup_dvd_card
  rw [card_A4] at dvd
  apply Subgroup.eq_top_of_card_eq
  rw [card_A4]
  have le : Nat.card N ≤ 12 := Nat.le_of_dvd (by norm_num) dvd
  interval_cases h : Nat.card N <;> omega

/-- The elements of `A₅` of square `1` that fix `i`. -/
def V (i : Fin 5) : Subgroup A5 where
  carrier := {g | g * g = 1 ∧ (g : Perm (Fin 5)) i = i}
  one_mem' := ⟨one_mul 1, rfl⟩
  mul_mem' {a b} ha hb := by
    have h : ∀ i : Fin 5, ∀ a : A5, a * a = 1 → (a : Perm (Fin 5)) i = i → ∀ b : A5, b * b = 1 →
        (b : Perm (Fin 5)) i = i →
        (a * b) * (a * b) = 1 ∧ ((a * b : A5) : Perm (Fin 5)) i = i := by decide +kernel
    exact h i a ha.1 ha.2 b hb.1 hb.2
  inv_mem' {a} ha := by
    rw [inv_eq_of_mul_eq_one_right ha.1]; exact ha

instance (i : Fin 5) : DecidablePred (· ∈ V i) := fun g =>
  inferInstanceAs (Decidable (g * g = 1 ∧ (g : Perm (Fin 5)) i = i))

theorem card_V (i : Fin 5) : Nat.card (V i) = 4 := by
  rw [Nat.card_eq_fintype_card]
  revert i
  decide +kernel

theorem a5_orders : ∀ x : A5, x ≠ 1 → x ^ 2 = 1 ∨ x ^ 3 = 1 ∨ x ^ 5 = 1 := by decide +kernel

theorem a5_double : ∀ x : A5, x * x = 1 → x ≠ 1 →
    (∃ a b c d : Fin 5, [a, b, c, d].Nodup ∧ (x : Perm (Fin 5)) = swap a b * swap c d) ∧
    ∃ i, (x : Perm (Fin 5)) i = i := by decide +kernel

/-- Main part of `x.grp.permutations.a5-simple.03.solution`. -/
theorem exercise03 :
    (¬ ∀ H : Subgroup A5, 1 < Nat.card H → IsSimpleGroup H) ∧
    (∃ H : Subgroup A5, Nat.card H = 4 ∧ (∀ a b : H, a * b = b * a) ∧
      ∃ K : Subgroup H, K.Normal ∧ Nat.card K = 2 ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧ ¬ IsSimpleGroup H) ∧
    (∀ (G : Type*) [Group G] (f : A5 →* G), ¬ Function.Injective f → ∀ x, f x = 1) ∧
    (∀ N : Subgroup A4, N.Normal →
      (∃ x ∈ N, (x : Perm (Fin 4)).IsThreeCycle) → N = ⊤) ∧
    ((∃ N : Subgroup (A5 × A5), N.Normal ∧ N = (MonoidHom.snd A5 A5).ker ∧ Nat.card N = 60) ∧
      Nat.card (A5 × A5) = 3600 ∧ ¬ IsSimpleGroup (A5 × A5)) ∧
    ((∀ x : A5, ∃ H : Subgroup A5, (Nat.card H = 3 ∨ Nat.card H = 4 ∨ Nat.card H = 5) ∧ x ∈ H) ∧
      (∀ x : A5, x ≠ 1 → orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 5)) := by
  have d1 : (⟨swap 0 1 * swap 2 3, mem_alternatingGroup.mpr (by decide)⟩ : A5) ∈ V 4 := by
    show _ ∧ _; decide
  have notsimple : ∃ H : Subgroup A5, Nat.card H = 4 ∧ (∀ a b : H, a * b = b * a) ∧
      ∃ K : Subgroup H, K.Normal ∧ Nat.card K = 2 ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧ ¬ IsSimpleGroup H := by
    have comm : ∀ a b : V 4, a * b = b * a := by
      have h : ∀ a b : A5, a ∈ V 4 → b ∈ V 4 → a * b = b * a := by decide +kernel
      exact fun a b => Subtype.ext (h a b a.2 b.2)
    set d : V 4 := ⟨_, d1⟩ with hd
    have dne : d ≠ 1 := by
      intro e
      have := congrArg (fun z : V 4 => (z : A5)) e
      exact absurd this (show (⟨swap 0 1 * swap 2 3, mem_alternatingGroup.mpr (by decide)⟩ : A5) ≠ 1 by decide)
    have od : orderOf d = 2 := by
      refine orderOf_eq_prime ?_ dne
      rw [pow_two]; exact Subtype.ext d.2.1
    have cK : Nat.card (Subgroup.zpowers d) = 2 := by rw [Nat.card_zpowers, od]
    have nK : (Subgroup.zpowers d).Normal := ⟨fun n hn g => by
      rw [comm g n, mul_inv_cancel_right]; exact hn⟩
    have bot : Subgroup.zpowers d ≠ ⊥ := fun e => dne (Subgroup.zpowers_eq_bot.mp e)
    have top : Subgroup.zpowers d ≠ ⊤ := by
      intro e
      rw [e, Subgroup.card_top, card_V] at cK
      omega
    refine ⟨V 4, card_V 4, comm, Subgroup.zpowers d, nK, cK, bot, top, fun s => ?_⟩
    have := nK
    rcases s.eq_bot_or_eq_top_of_normal (Subgroup.zpowers d) with h | h
    · exact bot h
    · exact top h
  have prod : (∃ N : Subgroup (A5 × A5), N.Normal ∧ N = (MonoidHom.snd A5 A5).ker ∧
      Nat.card N = 60) ∧ Nat.card (A5 × A5) = 3600 ∧ ¬ IsSimpleGroup (A5 × A5) := by
    have c : Nat.card (MonoidHom.snd A5 A5).ker = 60 := by
      rw [← card_A5]
      refine Nat.card_congr
        { toFun := fun p => p.1.1
          invFun := fun a => ⟨(a, 1), rfl⟩
          left_inv := fun p => ?_
          right_inv := fun a => rfl }
      have h : p.1.2 = 1 := p.2
      exact Subtype.ext (Prod.ext rfl h.symm)
    have t : Nat.card (A5 × A5) = 3600 := by rw [Nat.card_prod, card_A5]
    refine ⟨⟨_, inferInstance, rfl, c⟩, t, fun s => ?_⟩
    rcases s.eq_bot_or_eq_top_of_normal (MonoidHom.snd A5 A5).ker with h | h
    · rw [h, Subgroup.card_bot] at c; omega
    · rw [h, Subgroup.card_top, t] at c; omega
  refine ⟨?_, notsimple, ?_, ?_, prod, ?_, ?_⟩
  · intro h
    obtain ⟨H, c, -, K, -, -, -, -, ns⟩ := notsimple
    exact ns (h H (by omega))
  · intro G _ f hf x
    have := a5_simple
    rcases this.eq_bot_or_eq_top_of_normal f.ker with h | h
    · exact absurd ((f.ker_eq_bot_iff).mp h) hf
    · exact MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top x)
  · rintro N hN ⟨x, hx, h⟩
    exact a4_top N hx h
  · intro x
    have cyc : ∀ (p : ℕ), p.Prime → x ^ p = 1 → x ≠ 1 → Nat.card (Subgroup.zpowers x) = p := by
      intro p hp h h1
      have : Fact p.Prime := ⟨hp⟩
      rw [Nat.card_zpowers, orderOf_eq_prime h h1]
    by_cases h1 : x = 1
    · exact ⟨V 0, Or.inr (Or.inl (card_V 0)), h1 ▸ one_mem _⟩
    rcases a5_orders x h1 with h | h | h
    · rw [pow_two] at h
      obtain ⟨i, hi⟩ := (a5_double x h h1).2
      exact ⟨V i, Or.inr (Or.inl (card_V i)), h, hi⟩
    · exact ⟨_, Or.inl (cyc 3 Nat.prime_three h h1), Subgroup.mem_zpowers x⟩
    · exact ⟨_, Or.inr (Or.inr (cyc 5 Nat.prime_five h h1)), Subgroup.mem_zpowers x⟩
  · intro x h1
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rcases a5_orders x h1 with h | h | h
    · exact Or.inl (orderOf_eq_prime h h1)
    · exact Or.inr (Or.inl (orderOf_eq_prime h h1))
    · exact Or.inr (Or.inr (orderOf_eq_prime h h1))

/-! ### Exercise 4: the missing step -/

theorem three_cycle_form {α : Type*} [DecidableEq α] [Fintype α] {a b f : α} (hab : a ≠ b)
    (haf : a ≠ f) (hbf : b ≠ f) : (swap a b * swap b f).IsThreeCycle := by
  rw [swap_comm a b]
  exact isThreeCycle_swap_mul_swap_same hab.symm hbf haf

/-- `x.grp.permutations.a5-simple.04.solution` -/
theorem exercise04 (N : Subgroup A5) (hN : N.Normal) (a b c d f : Fin 5)
    (nd : [a, b, c, d, f].Nodup) (x : A5) (hx : (x : Perm (Fin 5)) = swap a b * swap c d)
    (xN : x ∈ N) :
    ∃ g : A5, (g : Perm (Fin 5)) = swap a b * swap b f ∧
      (g : Perm (Fin 5)).IsThreeCycle ∧ sign (g : Perm (Fin 5)) = 1 ∧
      let y := g * x * g⁻¹
      y ∈ N ∧ x * y ∈ N ∧ (y : Perm (Fin 5)) = swap b f * swap c d ∧
      ((x * y : A5) : Perm (Fin 5)) = swap a b * swap b f ∧
      ((x * y : A5) : Perm (Fin 5)).IsThreeCycle ∧
      swap c d * swap c d = (1 : Perm (Fin 5)) ∧ Commute (swap b f) (swap c d) ∧
      (swap a b * swap b f : Perm (Fin 5)) f = a ∧ (swap a b * swap b f : Perm (Fin 5)) a = b ∧
      (swap a b * swap b f : Perm (Fin 5)) b = f := by
  have h := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at h
  obtain ⟨⟨ab, -, -, af⟩, ⟨-, -, bf⟩, -⟩ := h
  have t : (swap a b * swap b f : Perm (Fin 5)).IsThreeCycle := three_cycle_form ab af bf
  obtain ⟨c1, c2, c3, c4⟩ := case_double a b c d f nd
  refine ⟨⟨swap a b * swap b f, mem_alternatingGroup.mpr t.sign⟩, rfl, t, t.sign, ?_⟩
  intro y
  have yN : y ∈ N := hN.conj_mem x xN _
  have yv : (y : Perm (Fin 5)) = swap b f * swap c d := by
    simp only [y, Subgroup.coe_mul, InvMemClass.coe_inv, hx]
    exact c1
  have xy : ((x * y : A5) : Perm (Fin 5)) = swap a b * swap b f := by
    have : (y : Perm (Fin 5)) = (swap a b * swap b f) * (swap a b * swap c d) *
        (swap a b * swap b f)⁻¹ := by
      simp only [y, Subgroup.coe_mul, InvMemClass.coe_inv, hx]
    rw [Subgroup.coe_mul, hx, this]
    exact c2
  have dec : ∀ a b f : Fin 5, a ≠ b → a ≠ f → b ≠ f →
      (swap a b * swap b f : Perm (Fin 5)) f = a ∧ (swap a b * swap b f : Perm (Fin 5)) a = b ∧
      (swap a b * swap b f : Perm (Fin 5)) b = f := by decide +kernel
  exact ⟨yN, mul_mem xN yN, yv, xy, by rw [xy]; exact t, c3, c4, dec a b f ab af bf⟩

/-! ### Exercise 5: the six lines -/

def reps : Fin 5 → A5 :=
  ![1, ⟨swap 0 1 * swap 2 3, mem_alternatingGroup.mpr (by decide)⟩, ⟨c[0, 1, 2], mem_alternatingGroup.mpr (by decide)⟩,
    ⟨c[0, 1, 2, 3, 4], mem_alternatingGroup.mpr (by decide)⟩, ⟨c[0, 2, 4, 1, 3], mem_alternatingGroup.mpr (by decide)⟩]

def cl5 (i : Fin 5) : Finset A5 := Finset.univ.image fun g => g * reps i * g⁻¹

def sizes : Fin 5 → ℕ := ![1, 15, 20, 12, 12]

theorem cl5_card : ∀ i, (cl5 i).card = sizes i := by
  unfold cl5; decide +kernel

theorem cl5_disjoint : ∀ i j, i ≠ j → Disjoint (cl5 i) (cl5 j) := by
  unfold cl5; decide +kernel

theorem cl5_cover : (Finset.univ.biUnion cl5) = Finset.univ := by
  unfold cl5; decide +kernel

theorem cl5_mem (N : Subgroup A5) [hN : N.Normal] (i : Fin 5) (y : A5) (hy : y ∈ cl5 i) :
    y ∈ N ↔ reps i ∈ N := by
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hy
  refine ⟨fun h => ?_, fun h => hN.conj_mem _ h g⟩
  have := hN.conj_mem _ h g⁻¹
  simpa [mul_assoc] using this

theorem list_A : ∀ I : Finset (Fin 5), 0 ∈ I →
    ∑ i ∈ I, sizes i ∈ ({1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60} : Finset ℕ) := by decide

theorem list_exact : ((Finset.univ.powerset.filter fun I : Finset (Fin 5) => 0 ∈ I).image
    fun I => ∑ i ∈ I, sizes i) = {1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60} := by decide

theorem list_F : ∀ n ∈ ({1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60} : Finset ℕ),
    n ∣ 60 → n = 1 ∨ n = 60 := by decide

/-- Main part of `x.grp.permutations.a5-simple.05.solution`. -/
theorem exercise05 :
    (∀ N : Subgroup A5, N.Normal →
      (∀ x ∈ N, ∀ y : A5, IsConj x y → y ∈ N) ∧
      (∃ I : Finset (Fin 5), 0 ∈ I ∧ cl5 0 = {1} ∧ (∀ i, (cl5 i).card = sizes i) ∧
        (N : Set A5) = (I.biUnion cl5 : Finset A5) ∧ Nat.card N = ∑ i ∈ I, sizes i) ∧
      Nat.card N ∈ ({1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60} : Finset ℕ) ∧
      Nat.card N ∣ 60 ∧ (Nat.card N = 1 ∨ Nat.card N = 60) ∧ (N = ⊥ ∨ N = ⊤)) ∧
    (((Finset.univ.powerset.filter fun I : Finset (Fin 5) => 0 ∈ I).image
      fun I => ∑ i ∈ I, sizes i) = {1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60}) ∧
    (¬ ∀ H : Subgroup A5, ∀ x ∈ H, ∀ y : A5, IsConj x y → y ∈ H) ∧
    ((∃ x : A5, (x : Perm (Fin 5)) = c[0, 1, 2] ∧ Nat.card (Subgroup.zpowers x) = 3 ∧
      {y : A5 | IsConj x y}.ncard = 20)) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G = 60 →
      ∑ᶠ C : ConjClasses G, C.carrier.ncard = 60) ∧
    (∃ N : Subgroup A5, N.Normal ∧ ∑ i, sizes i = 60 ∧ ∃ i, ¬ (cl5 i : Set A5) ⊆ N) := by
  have union : ∀ N : Subgroup A5, N.Normal → ∀ x ∈ N, ∀ y : A5, IsConj x y → y ∈ N := by
    intro N hN x hx y h
    obtain ⟨g, rfl⟩ := isConj_iff.mp h
    exact hN.conj_mem x hx g
  have x3 : ∃ x : A5, (x : Perm (Fin 5)) = c[0, 1, 2] ∧ Nat.card (Subgroup.zpowers x) = 3 ∧
      {y : A5 | IsConj x y}.ncard = 20 := by
    refine ⟨reps 2, rfl, ?_, ?_⟩
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    · have : {y : A5 | IsConj (reps 2) y} = (cl5 2 : Set A5) := by
        ext y
        simp [cl5, isConj_iff]
      rw [this, Set.ncard_coe_finset, cl5_card]; rfl
  refine ⟨?_, list_exact, ?_, x3, ?_, ?_⟩
  · intro N hN
    classical
    set I : Finset (Fin 5) := Finset.univ.filter fun i => reps i ∈ N with hI
    have z : 0 ∈ I := by
      rw [hI, Finset.mem_filter]; exact ⟨Finset.mem_univ _, N.one_mem⟩
    have c0 : cl5 0 = {1} := by
      unfold cl5; decide +kernel
    have eq : (N : Set A5) = (I.biUnion cl5 : Finset A5) := by
      ext y
      simp only [SetLike.mem_coe, Finset.coe_biUnion, Set.mem_iUnion, exists_prop]
      constructor
      · intro hy
        have : y ∈ Finset.univ.biUnion cl5 := by rw [cl5_cover]; exact Finset.mem_univ _
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp this
        refine ⟨i, ?_, hi⟩
        rw [hI, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (cl5_mem N i y hi).mp hy⟩
      · rintro ⟨i, hi, h⟩
        rw [hI, Finset.mem_filter] at hi
        exact (cl5_mem N i y h).mpr hi.2
    have card : Nat.card N = ∑ i ∈ I, sizes i := by
      rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, eq, Set.ncard_coe_finset,
        Finset.card_biUnion (fun i _ j _ h => cl5_disjoint i j h)]
      exact Finset.sum_congr rfl fun i _ => cl5_card i
    have mem := list_A I z
    rw [← card] at mem
    have dvd := N.card_subgroup_dvd_card
    rw [card_A5] at dvd
    have two := list_F _ mem dvd
    refine ⟨union N hN, ⟨I, z, c0, cl5_card, eq, card⟩, mem, dvd, two, ?_⟩
    rcases two with h | h
    · exact Or.inl (Subgroup.card_eq_one.mp h)
    · exact Or.inr (Subgroup.eq_top_of_card_eq N (by rw [h, card_A5]))
  · intro h
    obtain ⟨x, -, c3, c20⟩ := x3
    have sub : {y : A5 | IsConj x y} ⊆ (Subgroup.zpowers x : Set A5) := fun y hy =>
      h _ x (Subgroup.mem_zpowers x) y hy
    have := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [c20, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, c3] at this
    omega
  · intro G _ _ h
    rw [Group.sum_card_conj_classes_eq_card, h]
  · refine ⟨⊥, inferInstance, by decide, 1, fun h => ?_⟩
    have m : reps 1 ∈ cl5 1 := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
    have := h m
    rw [SetLike.mem_coe, Subgroup.mem_bot] at this
    exact absurd this (by decide)

/-! ### Exercise 6: the wrong step -/

theorem step1 : ∀ x : A4, x ≠ 1 →
    (∃ a b c : Fin 4, [a, b, c].Nodup ∧ (x : Perm (Fin 4)) = swap a b * swap b c) ∨
    (∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ (x : Perm (Fin 4)) = swap a b * swap c d) := by
  decide +kernel

theorem step34 : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    let x : Perm (Fin 4) := swap a b * swap c d
    let g : Perm (Fin 4) := swap a b * swap b c
    sign g = 1 ∧ g * x * g⁻¹ = swap b c * swap a d ∧
    x * (g * x * g⁻¹) = swap a c * swap b d ∧
    x * (g * x * g⁻¹) ≠ swap a c * swap c b ∧ (x * (g * x * g⁻¹)) ^ 3 ≠ 1 := by
  decide +kernel

/-- The double transpositions and the identity in `A₄`. -/
def W : Subgroup A4 where
  carrier := {g | g * g = 1}
  one_mem' := one_mul 1
  mul_mem' {a b} ha hb := by
    have h : ∀ a : A4, a * a = 1 → ∀ b : A4, b * b = 1 → (a * b) * (a * b) = 1 := by
      decide +kernel
    exact h a ha b hb
  inv_mem' {a} ha := by
    rw [inv_eq_of_mul_eq_one_right ha]; exact ha

instance : DecidablePred (· ∈ W) := fun g => inferInstanceAs (Decidable (g * g = 1))

instance : W.Normal := ⟨fun n hn g => by
  change (g * n * g⁻¹) * (g * n * g⁻¹) = 1
  have : (g * n * g⁻¹) * (g * n * g⁻¹) = g * (n * n) * g⁻¹ := by
    simp only [mul_assoc, inv_mul_cancel_left]
  rw [this, show n * n = 1 from hn, mul_one, mul_inv_cancel]⟩

theorem card_W : Nat.card W = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- Main part of `x.grp.permutations.a5-simple.06.solution`. -/
theorem exercise06 :
    (∀ x : A4, x ≠ 1 → (x : Perm (Fin 4)).IsThreeCycle ∨
      ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ (x : Perm (Fin 4)) = swap a b * swap c d) ∧
    (∀ a b c d : Fin 4, [a, b, c, d].Nodup →
      let x : Perm (Fin 4) := swap a b * swap c d
      let g : Perm (Fin 4) := swap a b * swap b c
      g.IsThreeCycle ∧ g ∈ alternatingGroup (Fin 4) ∧ g * x * g⁻¹ = swap b c * swap a d ∧
      x * (g * x * g⁻¹) = swap a c * swap b d ∧
      x * (g * x * g⁻¹) ≠ swap a c * swap c b ∧ ¬ (x * (g * x * g⁻¹)).IsThreeCycle) ∧
    (∀ N : Subgroup A4, N.Normal → ∀ x ∈ N, ∀ g : A4, g * x * g⁻¹ ∈ N) ∧
    (∀ y : A4, (y : Perm (Fin 4)).IsThreeCycle →
      y⁻¹ = y ^ 2 ∧ ¬ IsConj y y⁻¹ ∧ {z : A4 | IsConj y z}.ncard = 4 ∧
      {z : A4 | IsConj y⁻¹ z}.ncard = 4 ∧
      ∀ N : Subgroup A4, N.Normal → y ∈ N →
        ∀ z : A4, (z : Perm (Fin 4)).IsThreeCycle → z ∈ N) ∧
    {z : A4 | (z : Perm (Fin 4)).IsThreeCycle}.ncard = 8 ∧
    Subgroup.closure {z : A4 | (z : Perm (Fin 4)).IsThreeCycle} = ⊤ ∧
    (∀ N : Subgroup A4, N.Normal → (∃ y ∈ N, (y : Perm (Fin 4)).IsThreeCycle) → N = ⊤) ∧
    (W.Normal ∧ Nat.card W = 4 ∧ W ≠ ⊥ ∧ W ≠ ⊤ ∧ ¬ IsSimpleGroup A4) ∧
    (∀ a b c d f : Fin 5, [a, b, c, d, f].Nodup →
      let x : Perm (Fin 5) := swap a b * swap c d
      let g : Perm (Fin 5) := swap a b * swap b f
      x * (g * x * g⁻¹) = swap a b * swap b f) := by
  have tc : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
      (swap a b * swap b c : Perm (Fin 4)).IsThreeCycle := by
    intro a b c d h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at h
    exact three_cycle_form h.1.1 h.1.2.1 h.2.1.1
  have botW : W ≠ ⊥ := by
    intro h
    have := card_W
    rw [h, Subgroup.card_bot] at this
    omega
  have topW : W ≠ ⊤ := by
    intro h
    have := card_W
    rw [h, Subgroup.card_top, card_A4] at this
    omega
  have mem_three : ∀ N : Subgroup A4, N.Normal → ∀ y : A4, (y : Perm (Fin 4)).IsThreeCycle →
      y ∈ N → ∀ z : A4, (z : Perm (Fin 4)).IsThreeCycle → z ∈ N := by
    intro N hN y hy yN z _
    rw [a4_top N yN hy]; exact Subgroup.mem_top z
  have cls : ∀ y : A4, {z : A4 | IsConj y z} = (cl4 y : Set A4) := by
    intro y
    ext z
    simp [cl4, isConj_iff]
  refine ⟨?_, ?_, fun N hN x hx g => hN.conj_mem x hx g, ?_, ?_, ?_, ?_,
    ⟨inferInstance, card_W, botW, topW, ?_⟩, ?_⟩
  · intro x hx
    rcases step1 x hx with ⟨a, b, c, nd, e⟩ | h
    · left
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at nd
      rw [e]
      exact three_cycle_form nd.1.1 nd.1.2 nd.2
    · exact Or.inr h
  · intro a b c d nd x g
    obtain ⟨s, h3, h4, ne, p⟩ := step34 a b c d nd
    refine ⟨tc a b c d nd, mem_alternatingGroup.mpr s, h3, h4, ne, fun t => p ?_⟩
    rw [← t.orderOf]; exact pow_orderOf_eq_one _
  · intro y hy
    obtain ⟨y3, y1⟩ := a4_three hy
    obtain ⟨c4, nc, sq, -, -, -⟩ := a4_facts y y3 y1
    have c4' := (a4_facts y⁻¹ (by rw [inv_pow, y3, inv_one]) (inv_ne_one.mpr y1)).1
    refine ⟨sq.symm, fun h => ?_, ?_, ?_, fun N hN yN => mem_three N hN y hy yN⟩
    · obtain ⟨g, e⟩ := isConj_iff.mp h
      exact nc g e
    · rw [cls, Set.ncard_coe_finset, c4]
    · rw [cls, Set.ncard_coe_finset, c4']
  · have : {z : A4 | (z : Perm (Fin 4)).IsThreeCycle} =
        ((Finset.univ.filter fun z : A4 => z ^ 3 = 1 ∧ z ≠ 1 : Finset A4) : Set A4) := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
      refine ⟨a4_three, fun ⟨h3, h1⟩ => ?_⟩
      rcases step1 z h1 with ⟨a, b, c, nd, e⟩ | ⟨a, b, c, d, nd, e⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at nd
        rw [e]
        exact three_cycle_form nd.1.1 nd.1.2 nd.2
      · have two : ∀ z : A4, z ^ 3 = 1 → z * z = 1 → z = 1 := by decide +kernel
        have sq : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
            (swap a b * swap c d) * (swap a b * swap c d) = (1 : Perm (Fin 4)) := by
          decide +kernel
        exact absurd (two z h3 (Subtype.ext (by
          rw [Subgroup.coe_mul, e]; exact sq a b c d nd))) h1
    rw [this, Set.ncard_coe_finset]
    decide +kernel
  · have := alternatingGroup.closure_isThreeCycles_eq_top (α := Fin 4)
    exact this
  · rintro N hN ⟨y, yN, hy⟩
    exact a4_top N yN hy
  · intro s
    rcases s.eq_bot_or_eq_top_of_normal W with h | h
    · exact botW h
    · exact topW h
  · intro a b c d f nd x g
    exact (case_double a b c d f nd).2.1

/-! ### Final statements -/

/-- `grp.permutations.false-two-involutions-generate-sn.witness` -/
theorem witness_two_involutions :
    type_of% two_involutions_witness ∧
    (∀ (G : Type) [Group G] (x y : G), orderOf x = 2 → x = y →
      Nat.card (Subgroup.closure ({x, y} : Set G)) = 2) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ a b : Perm (Fin n), Subgroup.closure ({a, b} : Set (Perm (Fin n))) = ⊤) := by
  refine ⟨two_involutions_witness, ?_, ?_⟩
  · intro G _ x y hx e
    subst e
    rw [Set.pair_eq_singleton, ← Subgroup.zpowers_eq_closure, Nat.card_zpowers, hx]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine ⟨finRotate (m + 2), swap 0 (finRotate (m + 2) 0), ?_⟩
    exact closure_cycle_adjacent_swap isCycle_finRotate supportFinset_finRotate 0

/-- `x.grp.permutations.a5-simple.02.solution` -/
theorem solution02 :
    type_of% exercise02 ∧ type_of% sums ∧ type_of% bad40 ∧ type_of% bad60 ∧
    (Nat.divisors 120).image (fun d => d - 1) =
      {0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 19, 23, 29, 39, 59, 119} :=
  ⟨exercise02, sums, bad40, bad60, by decide +kernel⟩

/-- `x.grp.permutations.a5-simple.03.solution` -/
theorem solution03 :
    type_of% exercise03 ∧
    (∀ x : A4, (x : Perm (Fin 4)).IsThreeCycle →
      (cl4 x).card = 4 ∧ (∀ g : A4, g * x * g⁻¹ ≠ x⁻¹) ∧ x ^ 2 = x⁻¹ ∧
      cl4 x⁻¹ = (cl4 x).image (·⁻¹) ∧
      ∀ N : Subgroup A4, N.Normal → x ∈ N → 9 ≤ Nat.card N ∧ Nat.card N = 12) ∧
    (∀ x : A5, x * x = 1 → x ≠ 1 →
      (∃ a b c d : Fin 5, [a, b, c, d].Nodup ∧ (x : Perm (Fin 5)) = swap a b * swap c d) ∧
      ∀ i, (x : Perm (Fin 5)) i = i → x ∈ V i ∧ Nat.card (V i) = 4) ∧
    ((∀ g : A5, g ∈ V 4 ↔ g * g = 1 ∧ (g : Perm (Fin 5)) 4 = 4) ∧ Nat.card (V 4) = 4 ∧
      (∀ a b : V 4, a * b = b * a) ∧
      ∃ d : V 4, ((d : A5) : Perm (Fin 5)) = swap 0 1 * swap 2 3 ∧
        (∀ x : V 4, x ∈ Subgroup.zpowers d ↔ x = 1 ∨ x = d) ∧
        (Subgroup.zpowers d).Normal ∧ Nat.card (Subgroup.zpowers d) = 2 ∧
        Subgroup.zpowers d ≠ ⊥ ∧ Subgroup.zpowers d ≠ ⊤ ∧ ¬ IsSimpleGroup (V 4)) := by
  have witness : (∀ g : A5, g ∈ V 4 ↔ g * g = 1 ∧ (g : Perm (Fin 5)) 4 = 4) ∧
      Nat.card (V 4) = 4 ∧ (∀ a b : V 4, a * b = b * a) ∧
      ∃ d : V 4, ((d : A5) : Perm (Fin 5)) = swap 0 1 * swap 2 3 ∧
        (∀ x : V 4, x ∈ Subgroup.zpowers d ↔ x = 1 ∨ x = d) ∧
        (Subgroup.zpowers d).Normal ∧ Nat.card (Subgroup.zpowers d) = 2 ∧
        Subgroup.zpowers d ≠ ⊥ ∧ Subgroup.zpowers d ≠ ⊤ ∧ ¬ IsSimpleGroup (V 4) := by
    have comm : ∀ a b : V 4, a * b = b * a := by
      have h : ∀ a b : A5, a ∈ V 4 → b ∈ V 4 → a * b = b * a := by decide +kernel
      exact fun a b => Subtype.ext (h a b a.2 b.2)
    have m : (⟨swap 0 1 * swap 2 3, mem_alternatingGroup.mpr (by decide)⟩ : A5) ∈ V 4 := by
      show _ ∧ _; decide
    set d : V 4 := ⟨_, m⟩ with hd
    have dne : d ≠ 1 := by
      intro e
      have := congrArg (fun z : V 4 => ((z : A5) : Perm (Fin 5))) e
      exact absurd this (show (swap 0 1 * swap 2 3 : Perm (Fin 5)) ≠ 1 by decide)
    have dd : d * d = 1 := Subtype.ext d.2.1
    have od : orderOf d = 2 := orderOf_eq_prime (by rw [pow_two, dd]) dne
    have cK : Nat.card (Subgroup.zpowers d) = 2 := by rw [Nat.card_zpowers, od]
    have mem : ∀ x : V 4, x ∈ Subgroup.zpowers d ↔ x = 1 ∨ x = d := by
      intro x
      constructor
      · intro hx
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        have two : d ^ (2 : ℤ) = 1 := by rw [zpow_two, dd]
        rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
        · left; rw [zpow_mul, two, one_zpow]
        · right; rw [zpow_add, zpow_mul, two, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
    have nK : (Subgroup.zpowers d).Normal := ⟨fun n hn g => by
      rw [comm g n, mul_inv_cancel_right]; exact hn⟩
    have bot : Subgroup.zpowers d ≠ ⊥ := fun e => dne (Subgroup.zpowers_eq_bot.mp e)
    have top : Subgroup.zpowers d ≠ ⊤ := by
      intro e
      rw [e, Subgroup.card_top, card_V] at cK
      omega
    refine ⟨fun g => Iff.rfl, card_V 4, comm, d, rfl, mem, nK, cK, bot, top, fun s => ?_⟩
    have := nK
    rcases s.eq_bot_or_eq_top_of_normal (Subgroup.zpowers d) with h | h
    · exact bot h
    · exact top h
  refine ⟨exercise03, fun x hx => ?_, fun x h h1 =>
    ⟨(a5_double x h h1).1, fun i hi => ⟨⟨h, hi⟩, card_V i⟩⟩, witness⟩
  obtain ⟨x3, x1⟩ := a4_three hx
  obtain ⟨c4, nc, sq, -, -, inv⟩ := a4_facts x x3 x1
  refine ⟨c4, nc, sq, inv, fun N hN xN => ⟨a4_nine N xN hx, ?_⟩⟩
  rw [a4_top N xN hx, Subgroup.card_top, card_A4]

/-- `x.grp.permutations.a5-simple.05.solution` -/
theorem solution05 :
    type_of% exercise05 ∧ type_of% list_F ∧
    ((∀ i, ∀ y : A5, y ∈ cl5 i ↔ IsConj (reps i) y) ∧ (∀ i j, i ≠ j → Disjoint (cl5 i) (cl5 j)) ∧
      (Finset.univ.biUnion cl5) = Finset.univ) ∧
    (∀ H : Subgroup A5, H.Normal ↔ ∀ x ∈ H, ∀ y : A5, IsConj x y → y ∈ H) := by
  refine ⟨exercise05, list_F, ⟨fun i y => by simp [cl5, isConj_iff], cl5_disjoint, cl5_cover⟩,
    fun H => ⟨fun hH x hx y h => ?_, fun h => ⟨fun x hx g => h x hx _ (isConj_iff.mpr ⟨g, rfl⟩)⟩⟩⟩
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact hH.conj_mem x hx g

/-- `x.grp.permutations.a5-simple.06.solution` -/
theorem solution06 :
    type_of% exercise06 ∧
    (∀ x : A4, x ∈ W ↔ x = 1 ∨ ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧
      (x : Perm (Fin 4)) = swap a b * swap c d) ∧
    (∀ x ∈ W, ∀ g : A4, g * x * g⁻¹ ∈ W ∧ x * (g * x * g⁻¹) ∈ W) ∧
    (∀ x ∈ W, ¬ (x : Perm (Fin 4)).IsThreeCycle) ∧
    (∀ y z : A4, (y : Perm (Fin 4)).IsThreeCycle → (z : Perm (Fin 4)).IsThreeCycle →
      IsConj y z ∨ IsConj y⁻¹ z) := by
  have mem : ∀ x : A4, x ∈ W ↔ x = 1 ∨ ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧
      (x : Perm (Fin 4)) = swap a b * swap c d := by
    have h : ∀ x : A4, x * x = 1 ↔ x = 1 ∨ ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧
        (x : Perm (Fin 4)) = swap a b * swap c d := by decide +kernel
    exact h
  refine ⟨exercise06, mem, fun x hx g => ?_, fun x hx t => ?_, fun y z hy hz => ?_⟩
  · have c : g * x * g⁻¹ ∈ W := (inferInstance : W.Normal).conj_mem x hx g
    exact ⟨c, mul_mem hx c⟩
  · obtain ⟨x3, x1⟩ := a4_three t
    have two : ∀ z : A4, z ^ 3 = 1 → z * z = 1 → z = 1 := by decide +kernel
    exact x1 (two x x3 hx)
  · obtain ⟨y3, y1⟩ := a4_three hy
    obtain ⟨z3, z1⟩ := a4_three hz
    rcases (a4_facts y y3 y1).2.2.2.2.1 z z3 z1 with h | h
    · exact Or.inl (isConj_iff.mpr h)
    · exact Or.inr (isConj_iff.mpr h)

end Arche.Lessons.Sol.L3.B26
