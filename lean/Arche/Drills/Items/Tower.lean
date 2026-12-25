import Mathlib
import Arche.Drills.Claims.Tower

/-! Certificates for the fixed drills of `grp.cosets.index-multiplicative`.

`H.index` counts the left cosets of `H` in `G`, and `K.relIndex H` those of `K` in `H` when `K ≤ H`;
both are 0 when there are infinitely many. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.Tower

/-- `grp.cosets.index-multiplicative/in-between`: `[G:H]` is 3 or 5, so it is not 1 and not 15, and
both 3 and 5 occur in `ℤ`. -/
theorem in_between :
    (∀ (G : Type*) [Group G] (K H : Subgroup G), K < H → H < ⊤ → K.index = 15 →
      (H.index = 3 ∨ H.index = 5) ∧ H.index ≠ 1 ∧ H.index ≠ 15) ∧
    (AddSubgroup.zmultiples (15 : ℤ) < AddSubgroup.zmultiples 3 ∧
      AddSubgroup.zmultiples (3 : ℤ) < ⊤ ∧ (AddSubgroup.zmultiples (15 : ℤ)).index = 15 ∧
      (AddSubgroup.zmultiples (3 : ℤ)).index = 3) ∧
    (AddSubgroup.zmultiples (15 : ℤ) < AddSubgroup.zmultiples 5 ∧
      AddSubgroup.zmultiples (5 : ℤ) < ⊤ ∧ (AddSubgroup.zmultiples (15 : ℤ)).index = 15 ∧
      (AddSubgroup.zmultiples (5 : ℤ)).index = 5) := by
  have idx : ∀ n : ℕ, (AddSubgroup.zmultiples (n : ℤ)).index = n := by
    intro n; simp [Int.index_zmultiples]
  have i15 := idx 15
  have i3 := idx 3
  have i5 := idx 5
  push_cast at i15 i3 i5
  have lt : ∀ m n : ℤ, n ∣ m → (AddSubgroup.zmultiples m).index ≠ (AddSubgroup.zmultiples n).index →
      AddSubgroup.zmultiples m < AddSubgroup.zmultiples n := by
    intro m n h ne
    refine lt_of_le_of_ne ?_ fun e => ne (by rw [e])
    rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]; exact h
  have top : ∀ n : ℤ, (AddSubgroup.zmultiples n).index ≠ 1 → AddSubgroup.zmultiples n < ⊤ :=
    fun n h => lt_top_iff_ne_top.mpr fun e => h (by rw [e, AddSubgroup.index_top])
  refine ⟨fun G _ K H h1 h2 h15 => ?_,
    ⟨lt _ _ (by decide) (by rw [i15, i3]; decide), top _ (by rw [i3]; decide), i15, i3⟩,
    ⟨lt _ _ (by decide) (by rw [i15, i5]; decide), top _ (by rw [i5]; decide), i15, i5⟩⟩
  have tower := Subgroup.relIndex_mul_index h1.le
  rw [h15] at tower
  have n1 : H.index ≠ 1 := fun h => h2.ne (Subgroup.index_eq_one.mp h)
  have n15 : H.index ≠ 15 := fun h => by
    rw [h] at tower
    exact h1.not_ge (Subgroup.relIndex_eq_one.mp (by omega))
  have dvd : H.index ∣ 15 := Dvd.intro_left _ tower
  have mem : H.index ∈ Nat.divisors 15 := Nat.mem_divisors.mpr ⟨dvd, by decide⟩
  rw [show Nat.divisors 15 = {1, 3, 5, 15} by decide +kernel] at mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  exact ⟨by omega, n1, n15⟩

/-- `grp.cosets.index-multiplicative/infinite-factor`: if there are infinitely many `gK`, there are
infinitely many `gH` or infinitely many left cosets of `K` in `H`. Each of the two can be infinite
while the other is finite: `0 ≤ 2ℤ ≤ ℤ` and `0 ≤ 0 ≤ ℤ`. -/
theorem infinite_factor :
    (∀ (G : Type*) [Group G] (K H : Subgroup G), K ≤ H → Infinite (G ⧸ K) →
      Infinite (G ⧸ H) ∨ Infinite (H ⧸ K.subgroupOf H)) ∧
    (∃ K H : AddSubgroup ℤ, K ≤ H ∧ Infinite (ℤ ⧸ K) ∧ Finite (ℤ ⧸ H) ∧
      Infinite (H ⧸ K.addSubgroupOf H)) ∧
    (∃ K H : AddSubgroup ℤ, K ≤ H ∧ Infinite (ℤ ⧸ K) ∧ Infinite (ℤ ⧸ H) ∧
      Finite (H ⧸ K.addSubgroupOf H)) := by
  have general : ∀ (G : Type _) [Group G] (K H : Subgroup G), K ≤ H → Infinite (G ⧸ K) →
      Infinite (G ⧸ H) ∨ Infinite (H ⧸ K.subgroupOf H) := by
    intro G _ K H le inf
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    exact not_finite_iff_infinite.mpr inf (Finite.of_equiv _ (Subgroup.quotientEquivProdOfLE le).symm)
  have bot : Infinite (ℤ ⧸ (⊥ : AddSubgroup ℤ)) :=
    Infinite.of_injective (fun n : ℤ => (n : ℤ ⧸ (⊥ : AddSubgroup ℤ))) fun a b h => by
      have := QuotientAddGroup.eq.mp h
      rw [AddSubgroup.mem_bot] at this
      omega
  refine ⟨general, ⟨⊥, AddSubgroup.zmultiples 2, bot_le, bot, ?_, ?_⟩,
    ⟨⊥, ⊥, le_rfl, bot, bot, ?_⟩⟩
  · refine Nat.finite_of_card_ne_zero ?_
    change (AddSubgroup.zmultiples (2 : ℤ)).index ≠ 0
    simp [Int.index_zmultiples]
  · refine Infinite.of_injective (fun n : ℤ =>
      ((⟨n * 2, Int.mem_zmultiples_iff.mpr (dvd_mul_left _ _)⟩ : AddSubgroup.zmultiples (2 : ℤ)) :
        _ ⧸ (⊥ : AddSubgroup ℤ).addSubgroupOf (AddSubgroup.zmultiples 2))) fun a b h => ?_
    have := QuotientAddGroup.eq.mp h
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_bot] at this
    push_cast at this
    omega
  · infer_instance

/-- `grp.cosets.index-multiplicative/two-and-six`: in `ℤ/2 × ℤ/6` the pairs `(0, b)` have index 2,
the pairs `(a, 0)` index 6, and the second subgroup does not lie in the first. -/
theorem two_and_six :
    2 ∣ 6 ∧ ∃ H K : AddSubgroup (ZMod 2 × ZMod 6),
      (∀ p, p ∈ H ↔ p.1 = 0) ∧ (∀ p, p ∈ K ↔ p.2 = 0) ∧ H.index = 2 ∧ K.index = 6 ∧ ¬ K ≤ H := by
  refine ⟨by decide, (AddMonoidHom.fst (ZMod 2) (ZMod 6)).ker,
    (AddMonoidHom.snd (ZMod 2) (ZMod 6)).ker, fun p => Iff.rfl, fun p => Iff.rfl, ?_, ?_, ?_⟩
  · rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr Prod.fst_surjective]; simp
  · rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr Prod.snd_surjective]; simp
  · intro h
    have : ((1, 0) : ZMod 2 × ZMod 6).1 = 0 :=
      @h (1, 0) (AddMonoidHom.mem_ker.mpr rfl)
    revert this; decide

/-- An infinite group is as large as `n` copies of any subgroup of finite index, for every `n ≥ 1`. -/
theorem no_quotient {G : Type*} [Group G] [Infinite G] (H : Subgroup G) (hi : H.index ≠ 0) :
    Infinite H ∧ ∀ n : ℕ, 0 < n → Cardinal.mk H * n = Cardinal.mk G := by
  have fin : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hi
  have inf : Infinite H := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact not_finite_iff_infinite.mpr ‹Infinite G›
      (Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := H)).symm)
  have al := Cardinal.aleph0_le_mk H
  have copies : ∀ n : ℕ, 0 < n → Cardinal.mk H * n = Cardinal.mk H := fun n hn =>
    Cardinal.mul_eq_left al ((Cardinal.natCast_lt_aleph0 (n := n)).le.trans al)
      (by exact_mod_cast hn.ne')
  refine ⟨inf, fun n hn => ?_⟩
  rw [copies n hn, Cardinal.mk_congr (Subgroup.groupEquivQuotientProdSubgroup (s := H)),
    Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, mul_comm]
  have e : Cardinal.mk (G ⧸ H) = (H.index : Cardinal) := (Nat.cast_card (α := G ⧸ H)).symm
  rw [e, copies _ (Nat.pos_of_ne_zero hi)]

/-- `grp.cosets.index-multiplicative/which-proof-stops`. The group is infinite. Then `H` and `K` are
infinite too, and the orders say nothing about the index: `|H| · n = |G|` and `|K| · n = |H|` hold
for every `n ≥ 1`. The two other ways lead to 20: the products of representatives name each `gK`
once, and `gK ↦ gH` has 4 values and 5 elements over each. The situation occurs in `ℤ`. -/
theorem which_proof_stops :
    (∀ (G : Type*) [Group G] (K H : Subgroup G), Infinite G → K ≤ H → H.index = 4 →
      K.relIndex H = 5 →
      (Infinite H ∧ Infinite K ∧ ∀ n : ℕ, 0 < n →
        Cardinal.mk H * n = Cardinal.mk G ∧ Cardinal.mk K * n = Cardinal.mk H) ∧
      (∀ A B : Set G, (∀ g : G, ∃! a, a ∈ A ∧ a ∈ g • (H : Set G)) → B ⊆ H →
        (∀ x ∈ H, ∃! h, h ∈ B ∧ h ∈ x • (K : Set G)) →
        Function.Bijective (fun p : A × B => (((p.1 : G) * (p.2 : G) : G) : G ⧸ K)) ∧
        Nat.card A = 4 ∧ Nat.card B = 5) ∧
      (∃ f : G ⧸ K → G ⧸ H, (∀ g : G, f (g : G ⧸ K) = (g : G ⧸ H)) ∧
        Nat.card (G ⧸ H) = 4 ∧ ∀ y : G ⧸ H, Nat.card {x : G ⧸ K // f x = y} = 5) ∧
      K.index = 20) ∧
    (AddSubgroup.zmultiples (20 : ℤ) ≤ AddSubgroup.zmultiples 4 ∧
      (AddSubgroup.zmultiples (4 : ℤ)).index = 4 ∧
      (AddSubgroup.zmultiples (20 : ℤ)).relIndex (AddSubgroup.zmultiples 4) = 5) := by
  constructor
  · intro G _ K H inf le h4 h5
    have h20 : K.index = 20 := by rw [← Subgroup.relIndex_mul_index le, h4, h5]
    obtain ⟨iH, cH⟩ := no_quotient H (by omega)
    obtain ⟨iK, cK⟩ := no_quotient K (by omega)
    have c1 : Cardinal.mk H = Cardinal.mk G := by simpa using cH 1 one_pos
    refine ⟨⟨iH, iK, fun n hn => ⟨cH n hn, by rw [cK n hn, c1]⟩⟩, fun A B hA sub hB =>
      ⟨Claims.Tower.chosen_names K H le A B hA sub hB, ?_, ?_⟩, ?_, h20⟩
    -- representatives are as many as the cosets
    · rw [← h4]
      refine Nat.card_congr (Equiv.ofBijective (fun a : A => ((a : G) : G ⧸ H)) ⟨?_, ?_⟩)
      · intro a b h
        exact Subtype.ext ((hA a).unique ⟨a.2, by simp [Set.mem_smul_set_iff_inv_smul_mem]⟩
          ⟨b.2, by simpa [Set.mem_smul_set_iff_inv_smul_mem] using QuotientGroup.eq.mp h⟩)
      · intro x
        induction x using QuotientGroup.induction_on with
        | H g =>
          obtain ⟨a, ⟨ha, h⟩, -⟩ := hA g
          exact ⟨⟨a, ha⟩, (QuotientGroup.eq.mpr
            (by simpa [Set.mem_smul_set_iff_inv_smul_mem] using h)).symm⟩
    · rw [← h5]
      refine Nat.card_congr (Equiv.ofBijective
        (fun b : B => ((⟨b, sub b.2⟩ : H) : H ⧸ K.subgroupOf H)) ⟨?_, ?_⟩)
      · intro a b h
        have h := QuotientGroup.eq.mp h
        rw [Subgroup.mem_subgroupOf] at h
        exact Subtype.ext ((hB a (sub a.2)).unique
          ⟨a.2, by simp [Set.mem_smul_set_iff_inv_smul_mem]⟩
          ⟨b.2, by simpa [Set.mem_smul_set_iff_inv_smul_mem] using h⟩)
      · intro x
        induction x using QuotientGroup.induction_on with
        | H g =>
          obtain ⟨b, ⟨hb, h⟩, -⟩ := hB g g.2
          refine ⟨⟨b, hb⟩, (QuotientGroup.eq.mpr ?_).symm⟩
          rw [Subgroup.mem_subgroupOf]
          simpa [Set.mem_smul_set_iff_inv_smul_mem] using h
    · obtain ⟨f, hf, fib⟩ := Claims.Tower.fibre_of_gk_to_gh K H le
      refine ⟨f, hf, h4, fun y => ?_⟩
      induction y using QuotientGroup.induction_on with
      | H a =>
        obtain ⟨-, e, -⟩ := fib a
        rw [← Nat.card_congr e]
        exact h5
  · have le : AddSubgroup.zmultiples (20 : ℤ) ≤ AddSubgroup.zmultiples 4 := by
      rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]; decide
    have a : (AddSubgroup.zmultiples (20 : ℤ)).index = 20 := by simp [Int.index_zmultiples]
    have b : (AddSubgroup.zmultiples (4 : ℤ)).index = 4 := by simp [Int.index_zmultiples]
    refine ⟨le, b, ?_⟩
    have := AddSubgroup.relIndex_mul_index le
    rw [a, b] at this; omega

/-- The subgroup `{e, (1 2)}` of `S₃`, with `1, 2, 3` written `0, 1, 2`. -/
def H₀ : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {1, Equiv.swap 0 1}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by rintro x (rfl | rfl) <;> simp

/-- The representatives `e, (1 3), (1 3 2)`. -/
def A₀ : Finset (Equiv.Perm (Fin 3)) := {1, Equiv.swap 0 2, [0, 2, 1].formPerm}

/-- The representatives `e, (1 2)` of the left cosets of `{e}` in `H₀`. -/
def B₀ : Finset (Equiv.Perm (Fin 3)) := {1, Equiv.swap 0 1}

/-- `grp.cosets.index-multiplicative/wrong-order`. First part: lines 1 to 3 hold in every group and
give `g = ahk`, so `g ∈ ahK`. Second part: in `S₃`, with `K = {e}` and the `H` and the
representatives of the explanation, there are `g = ah'` and `h' = hk` with `g ≠ hak` and
`g ∉ haK`; the six products `ha` are four elements; and the `haK` do not cover `S₃`. -/
theorem wrong_order :
    (∀ (G : Type*) [Group G] (K H : Subgroup G), K ≤ H →
      (∃ A B : Set G, (∀ g : G, ∃! a, a ∈ A ∧ a ∈ g • (H : Set G)) ∧ B ⊆ H ∧
        ∀ x ∈ H, ∃! h, h ∈ B ∧ h ∈ x • (K : Set G)) ∧
      ∀ A B : Set G, (∀ g : G, ∃! a, a ∈ A ∧ a ∈ g • (H : Set G)) → B ⊆ H →
        (∀ x ∈ H, ∃! h, h ∈ B ∧ h ∈ x • (K : Set G)) →
        (∀ g : G, ∃ a ∈ A, g ∈ a • (H : Set G) ∧ ∃ h' ∈ H, g = a * h') ∧
        (∀ h' ∈ H, ∃ h ∈ B, h' ∈ h • (K : Set G) ∧ ∃ k ∈ K, h' = h * k) ∧
        ∀ g a h' h k : G, k ∈ K → g = a * h' → h' = h * k →
          g = a * h * k ∧ g ∈ (a * h) • (K : Set G)) ∧
    ((H₀ : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} ∧
      (∀ g : Equiv.Perm (Fin 3), ∃! a, a ∈ A₀ ∧ a ∈ g • (H₀ : Set (Equiv.Perm (Fin 3)))) ∧
      (B₀ : Set (Equiv.Perm (Fin 3))) ⊆ H₀ ∧
      (∀ x ∈ H₀, ∃! h, h ∈ B₀ ∧
        h ∈ x • ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3)))) ∧
      (∃ a ∈ A₀, ∃ h ∈ B₀, ∃ k ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))),
        a * (h * k) ≠ h * a * k ∧
        a * (h * k) ∉ (h * a) • ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3)))) ∧
      A₀.card = 3 ∧ B₀.card = 2 ∧ ((B₀ ×ˢ A₀).image fun p => p.1 * p.2).card = 4 ∧
      ∃ g : Equiv.Perm (Fin 3), ∀ a ∈ A₀, ∀ h ∈ B₀,
        g ∉ (h * a) • ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3)))) := by
  constructor
  · intro G _ K H _
    have mem : ∀ (L : Subgroup G) (g x : G), x ∈ g • (L : Set G) ↔ g⁻¹ * x ∈ L := by
      intro L g x; simp [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [mem]
    refine ⟨⟨Set.range (Quotient.out : G ⧸ H → G),
      Set.range fun q : H ⧸ K.subgroupOf H => ((q.out : H) : G), fun g => ?_, ?_, fun x hx => ?_⟩,
      fun A B hA sub hB => ⟨fun g => ?_, fun h' hh' => ?_, ?_⟩⟩
    · refine ⟨(g : G ⧸ H).out, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
      · rw [← QuotientGroup.eq]; simp
      · rintro _ ⟨⟨q, rfl⟩, hq⟩
        rw [← QuotientGroup.eq, QuotientGroup.out_eq'] at hq
        rw [hq]
    · rintro _ ⟨q, rfl⟩
      exact q.out.2
    · refine ⟨((((⟨x, hx⟩ : H) : H ⧸ K.subgroupOf H).out : H) : G), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
      · have : (((⟨x, hx⟩ : H)) : H ⧸ K.subgroupOf H) =
            (((⟨x, hx⟩ : H) : H ⧸ K.subgroupOf H).out : H) := by simp
        simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp this
      · rintro _ ⟨⟨q, rfl⟩, hq⟩
        have : ((⟨x, hx⟩ : H) : H ⧸ K.subgroupOf H) = ((q.out : H) : H ⧸ K.subgroupOf H) :=
          QuotientGroup.eq.mpr (by simpa [Subgroup.mem_subgroupOf] using hq)
        rw [QuotientGroup.out_eq'] at this
        simp only [this]
    · obtain ⟨a, ⟨ha, h⟩, -⟩ := hA g
      have h' : a⁻¹ * g ∈ H := by simpa using H.inv_mem h
      exact ⟨a, ha, h', _, h', by simp⟩
    · obtain ⟨h, ⟨hh, e⟩, -⟩ := hB h' hh'
      have e' : h⁻¹ * h' ∈ K := by simpa using K.inv_mem e
      exact ⟨h, hh, e', _, e', by simp⟩
    · rintro g a h' h k hk rfl rfl
      exact ⟨by group, by simpa [mul_assoc] using hk⟩
  · have mem : ∀ (L : Subgroup (Equiv.Perm (Fin 3))) (g x : Equiv.Perm (Fin 3)),
        x ∈ g • (L : Set (Equiv.Perm (Fin 3))) ↔ g⁻¹ * x ∈ L := by
      intro L g x; simp [Set.mem_smul_set_iff_inv_smul_mem]
    have h0 : ∀ x, x ∈ H₀ ↔ x = 1 ∨ x = Equiv.swap 0 1 := fun x => Iff.rfl
    simp only [mem, Subgroup.mem_bot, h0, ExistsUnique]
    refine ⟨rfl, by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
    intro x hx
    exact (h0 x).mpr (by simpa [B₀] using hx)


end Arche.Drills.Items.Tower
