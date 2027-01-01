import Mathlib

/-! Certificate of `dev.grp.renaming.three-cycle.hundred-cards/four-points-proof`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/
open Equiv Equiv.Perm
namespace Arche.Lessons.EasyPieces.FourPointsProof

abbrev P4 := Equiv.Perm (Fin 4)
abbrev A4 := alternatingGroup (Fin 4)

def xp : P4 := Equiv.swap 0 1 * Equiv.swap 2 3
def gp : P4 := Equiv.swap 0 1 * Equiv.swap 1 2

lemma gp_isThreeCycle : Equiv.Perm.IsThreeCycle gp := by
  have h := Equiv.Perm.isThreeCycle_swap_mul_swap_same (a := (1 : Fin 4)) (b := (0 : Fin 4))
    (c := (2 : Fin 4)) (by decide) (by decide) (by decide)
  simpa [gp, Equiv.swap_comm] using h

lemma gp_action : gp 0 = 1 ∧ gp 1 = 2 ∧ gp 2 = 0 := by
  decide

lemma gp_mem : gp ∈ A4 := by simp [gp, A4, Equiv.Perm.mem_alternatingGroup]
lemma xp_mem : xp ∈ A4 := by simp [xp, A4, Equiv.Perm.mem_alternatingGroup]
def xA : A4 := ⟨xp, xp_mem⟩
def gA : A4 := ⟨gp, gp_mem⟩

lemma gp_conj_xp : gp * xp * gp⁻¹ = Equiv.swap 1 2 * Equiv.swap 0 3 := by decide
lemma product_actual : xp * (gp * xp * gp⁻¹) = Equiv.swap 0 2 * Equiv.swap 1 3 := by decide
lemma product_not_claimed : xp * (gp * xp * gp⁻¹) ≠ Equiv.swap 0 2 * Equiv.swap 2 1 := by decide
lemma raw_product_actual :
    xp * (Equiv.swap 1 2 * Equiv.swap 0 3) = Equiv.swap 0 2 * Equiv.swap 1 3 := by
  decide
lemma raw_product_not_claimed :
    xp * (Equiv.swap 1 2 * Equiv.swap 0 3) ≠ Equiv.swap 0 2 * Equiv.swap 2 1 := by
  decide

lemma evaluation_facts :
    (gp * xp * gp⁻¹) 0 = 3 ∧ (gp * xp * gp⁻¹) 2 = 1 ∧
    (xp * (gp * xp * gp⁻¹)) 0 = 2 ∧ (xp * (gp * xp * gp⁻¹)) 2 = 0 := by
  decide

lemma exists_odd_conj_inv (y : P4) (hy : Equiv.Perm.IsThreeCycle y) :
    ∃ s : P4, Equiv.Perm.sign s = -1 ∧ s * y * s⁻¹ = y⁻¹ := by
  have hcard : y.supportFinset.card = 3 := hy.card_supportFinset
  have hne : y.supportFinset.Nonempty := by
    rw [← Finset.card_pos, hcard]; norm_num
  obtain ⟨a, ha⟩ := hne
  have hya : y a ≠ a := (Equiv.Perm.mem_supportFinset_iff).1 ha
  have hab : a ≠ y a := fun h => hya h.symm
  let b : Fin 4 := y a
  have hyeq : y = Equiv.swap a b * Equiv.swap b (y b) := by
    have h := (hy.eq_swap_mul_swap_iff_mem_supportFinset (a := a)).mpr ha
    simpa [b] using h
  refine ⟨Equiv.swap a b, ?_, ?_⟩
  · exact Equiv.Perm.sign_swap hab
  · rw [hyeq]; simp [b]

lemma three_cycle_conj_or_inv_conj
    (y z : A4)
    (hy : Equiv.Perm.IsThreeCycle (y : P4))
    (hz : Equiv.Perm.IsThreeCycle (z : P4)) :
    (∃ h : A4, z = h * y * h⁻¹) ∨ (∃ h : A4, z = h * y⁻¹ * h⁻¹) := by
  have hcyc : (y : P4).cycleType = (z : P4).cycleType := hy.trans hz.symm
  obtain ⟨π, hπ⟩ := isConj_iff.1 ((Equiv.Perm.isConj_iff_cycleType_eq).2 hcyc)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hsign | hsign
  · left
    let h : A4 := ⟨π, by simpa [A4, Equiv.Perm.mem_alternatingGroup] using hsign⟩
    refine ⟨h, ?_⟩
    apply Subtype.ext
    simpa [h] using hπ.symm
  · right
    obtain ⟨s, hsodd, hsy⟩ := exists_odd_conj_inv (y : P4) hy
    have heven : Equiv.Perm.sign (π * s) = 1 := by
      rw [map_mul, hsign, hsodd]; norm_num
    let h : A4 := ⟨π * s, by simpa [A4, Equiv.Perm.mem_alternatingGroup] using heven⟩
    refine ⟨h, ?_⟩
    apply Subtype.ext
    have hsy' : s * (y : P4)⁻¹ * s⁻¹ = (y : P4) := by
      have := congrArg Inv.inv hsy
      simpa [mul_assoc] using this
    have hh : (π * s) * (y : P4)⁻¹ * (π * s)⁻¹ = (z : P4) := by
      calc
        (π * s) * (y : P4)⁻¹ * (π * s)⁻¹
            = π * (s * (y : P4)⁻¹ * s⁻¹) * π⁻¹ := by group
        _ = π * (y : P4) * π⁻¹ := by rw [hsy']
        _ = (z : P4) := hπ
    simpa [h] using hh.symm

lemma all_three_cycles_mem_of_normal
    (N : Subgroup A4) (hN : N.Normal)
    (y : A4) (hyN : y ∈ N) (hy : Equiv.Perm.IsThreeCycle (y : P4))
    (z : A4) (hz : Equiv.Perm.IsThreeCycle (z : P4)) : z ∈ N := by
  rcases three_cycle_conj_or_inv_conj y z hy hz with ⟨h, hzconj⟩ | ⟨h, hzconj⟩
  · rw [hzconj]; exact hN.conj_mem y hyN h
  · rw [hzconj]; exact hN.conj_mem y⁻¹ (N.inv_mem hyN) h

lemma card_three_cycles_A4 :
    ({g : A4 | (g : P4).cycleType = {3}} : Finset A4).card = 8 := by
  have h := AlternatingGroup.card_of_cycleType_singleton (α := Fin 4) (n := 3) (by decide) (by decide)
  norm_num [Nat.factorial, Nat.choose] at h ⊢
  exact h

lemma closure_three_cycles_A4 :
    Subgroup.closure {z : A4 | Equiv.Perm.IsThreeCycle (z : P4)} = ⊤ :=
  alternatingGroup.closure_isThreeCycles_eq_top

lemma eq_top_of_all_three_cycles (N : Subgroup A4)
    (h : ∀ z : A4, Equiv.Perm.IsThreeCycle (z : P4) → z ∈ N) : N = ⊤ := by
  have hle : Subgroup.closure {z : A4 | Equiv.Perm.IsThreeCycle (z : P4)} ≤ N :=
    (Subgroup.closure_le N).mpr h
  apply le_antisymm le_top
  simpa [closure_three_cycles_A4] using hle

lemma centralizer_perm_le_A4 (y : P4) (hy : Equiv.Perm.IsThreeCycle y) :
    Subgroup.centralizer ({y} : Set P4) ≤ A4 := by
  rw [Equiv.Perm.centralizer_le_alternating_iff]
  have hyc : y.cycleType = {3} := hy
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rw [hyc] at hc
    simp only [Multiset.mem_singleton] at hc
    subst c
    norm_num
  · rw [hyc]; norm_num
  · intro i
    rw [hyc]
    by_cases h : i = 3
    · subst i; simp
    · simp [h]

lemma centralizer_A4_three_cycle_card (y : A4) (hy : Equiv.Perm.IsThreeCycle (y : P4)) :
    Nat.card (Subgroup.centralizer ({y} : Set A4)) = 3 := by
  let C : Subgroup P4 := Subgroup.centralizer ({(y : P4)} : Set P4)
  let CA : Subgroup A4 := Subgroup.centralizer ({y} : Set A4)
  have hC : C ≤ A4 := centralizer_perm_le_A4 (y : P4) hy
  let e : CA ≃ C :=
    { toFun := fun g =>
        ⟨(g : A4), by
          rw [Subgroup.mem_centralizer_singleton_iff]
          have hg : Commute (g : A4) y :=
            (Subgroup.mem_centralizer_singleton_iff).1 g.2
          exact congrArg Subtype.val hg.eq⟩,
      invFun := fun p =>
        ⟨⟨(p : P4), hC p.2⟩, by
          rw [Subgroup.mem_centralizer_singleton_iff]
          have hp : Commute (p : P4) (y : P4) :=
            (Subgroup.mem_centralizer_singleton_iff).1 p.2
          exact Subtype.ext hp.eq⟩,
      left_inv := by intro g; rfl,
      right_inv := by intro p; rfl }
  have hcard_eq : Nat.card CA = Nat.card C := Nat.card_congr e
  rw [hcard_eq]
  rw [Equiv.Perm.nat_card_centralizer]
  have hyc : (y : P4).cycleType = {3} := hy
  rw [hyc]
  simp

lemma conj_orbit_card (y : A4) (hy : Equiv.Perm.IsThreeCycle (y : P4)) :
    Nat.card (MulAction.orbit (ConjAct A4) y) = 4 := by
  classical
  have hstab : Fintype.card (MulAction.stabilizer (ConjAct A4) y) = 3 := by
    rw [← Nat.card_eq_fintype_card]
    rw [← Subgroup.nat_card_centralizer_nat_card_stabilizer y]
    exact centralizer_A4_three_cycle_card y hy
  have hcardA4 : Fintype.card A4 = 12 := by
    change Fintype.card (alternatingGroup (Fin 4)) = 12
    rw [card_alternatingGroup]
    norm_num
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := ConjAct A4) (X := A4) y
  rw [hstab, ConjAct.card, hcardA4] at horb
  rw [Nat.card_eq_fintype_card]
  omega

lemma mem_orbit_conj_iff (z y : A4) :
    z ∈ MulAction.orbit (ConjAct A4) y ↔ ∃ h : A4, z = h * y * h⁻¹ := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨ConjAct.ofConjAct g, ?_⟩
    calc
      g • y = ConjAct.toConjAct (ConjAct.ofConjAct g) • y := by
        rw [ConjAct.toConjAct_ofConjAct]
      _ = MulAut.conj (ConjAct.ofConjAct g) y := by
        rw [ConjAct.toConjAct_smul_eq_mulAut_conj]
      _ = ConjAct.ofConjAct g * y * (ConjAct.ofConjAct g)⁻¹ := by
        rw [MulAut.conj_apply]
  · rintro ⟨h, rfl⟩
    refine ⟨ConjAct.toConjAct h, ?_⟩
    rw [ConjAct.toConjAct_smul_eq_mulAut_conj, MulAut.conj_apply]

lemma orbit_subset_three_cycles (y : A4) (hy : Equiv.Perm.IsThreeCycle (y : P4)) :
    (MulAction.orbit (ConjAct A4) y : Set A4) ⊆
      {z : A4 | Equiv.Perm.IsThreeCycle (z : P4)} := by
  intro z hz
  rw [mem_orbit_conj_iff] at hz
  obtain ⟨h, rfl⟩ := hz
  change (((h * y * h⁻¹ : A4) : P4)).cycleType = {3}
  change ((h : P4) * (y : P4) * (h : P4)⁻¹).cycleType = {3}
  rw [Equiv.Perm.cycleType_conj]
  exact hy

lemma orbit_union_eq_three_cycles (y : A4) (hy : Equiv.Perm.IsThreeCycle (y : P4)) :
    (MulAction.orbit (ConjAct A4) y : Set A4) ∪
        (MulAction.orbit (ConjAct A4) y⁻¹ : Set A4) =
      {z : A4 | Equiv.Perm.IsThreeCycle (z : P4)} := by
  ext z
  constructor
  · intro hz
    rcases hz with hz | hz
    · exact orbit_subset_three_cycles y hy hz
    · exact orbit_subset_three_cycles y⁻¹ (by simpa using hy.inv) hz
  · intro hz
    rcases three_cycle_conj_or_inv_conj y z hy hz with ⟨h, hz'⟩ | ⟨h, hz'⟩
    · left
      rw [mem_orbit_conj_iff]
      exact ⟨h, hz'⟩
    · right
      rw [mem_orbit_conj_iff]
      exact ⟨h, hz'⟩

lemma orbit_partition_three_cycle (y : A4) (hy : Equiv.Perm.IsThreeCycle (y : P4)) :
    (MulAction.orbit (ConjAct A4) y : Set A4).ncard = 4 ∧
    (MulAction.orbit (ConjAct A4) y⁻¹ : Set A4).ncard = 4 ∧
    Disjoint (MulAction.orbit (ConjAct A4) y : Set A4)
      (MulAction.orbit (ConjAct A4) y⁻¹ : Set A4) ∧
    (MulAction.orbit (ConjAct A4) y : Set A4) ∪
        (MulAction.orbit (ConjAct A4) y⁻¹ : Set A4) =
      {z : A4 | Equiv.Perm.IsThreeCycle (z : P4)} := by
  let O1 : Set A4 := MulAction.orbit (ConjAct A4) y
  let O2 : Set A4 := MulAction.orbit (ConjAct A4) y⁻¹
  have hO1 : O1.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]
    exact conj_orbit_card y hy
  have hO2 : O2.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]
    exact conj_orbit_card y⁻¹ (by simpa using hy.inv)
  have hU : O1 ∪ O2 = {z : A4 | Equiv.Perm.IsThreeCycle (z : P4)} :=
    orbit_union_eq_three_cycles y hy
  have hthree : ({z : A4 | Equiv.Perm.IsThreeCycle (z : P4)} : Set A4).ncard = 8 := by
    have hset : ({z : A4 | Equiv.Perm.IsThreeCycle (z : P4)} : Set A4) =
        (({z : A4 | (z : P4).cycleType = {3}} : Finset A4) : Set A4) := by
      ext z
      simp [Equiv.Perm.IsThreeCycle]
    rw [hset, Set.ncard_coe_finset, card_three_cycles_A4]
  have hUncard : (O1 ∪ O2).ncard = 8 := by rw [hU, hthree]
  have hinc : (O1 ∪ O2).ncard + (O1 ∩ O2).ncard = O1.ncard + O2.ncard :=
    Set.ncard_union_add_ncard_inter O1 O2
  rw [hUncard, hO1, hO2] at hinc
  have hinter0 : (O1 ∩ O2).ncard = 0 := by omega
  have hinter_empty : O1 ∩ O2 = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite (O1 ∩ O2))).mp hinter0
  have hdisj : Disjoint O1 O2 := Set.disjoint_iff_inter_eq_empty.mpr hinter_empty
  exact ⟨hO1, hO2, hdisj, hU⟩

theorem main :
    (Equiv.Perm.IsThreeCycle gp ∧ gp 0 = 1 ∧ gp 1 = 2 ∧ gp 2 = 0) ∧
    (gp ∈ A4 ∧
      ∀ (N : Subgroup A4), N.Normal → xA ∈ N → gA * xA * gA⁻¹ ∈ N) ∧
    (gp * xp * gp⁻¹ = Equiv.swap 1 2 * Equiv.swap 0 3) ∧
    ((∀ (N : Subgroup A4), N.Normal → xA ∈ N → xA * (gA * xA * gA⁻¹) ∈ N) ∧
     xp * (gp * xp * gp⁻¹) = Equiv.swap 0 2 * Equiv.swap 1 3 ∧
     xp * (gp * xp * gp⁻¹) ≠ Equiv.swap 0 2 * Equiv.swap 2 1 ∧
     xp * (Equiv.swap 1 2 * Equiv.swap 0 3) = Equiv.swap 0 2 * Equiv.swap 1 3 ∧
     xp * (Equiv.swap 1 2 * Equiv.swap 0 3) ≠ Equiv.swap 0 2 * Equiv.swap 2 1) ∧
    ((gp * xp * gp⁻¹) 0 = 3 ∧ (gp * xp * gp⁻¹) 2 = 1 ∧
     (xp * (gp * xp * gp⁻¹)) 0 = 2 ∧ (xp * (gp * xp * gp⁻¹)) 2 = 0) ∧
    (∀ (N : Subgroup A4), N.Normal → xA ∈ N →
      ∀ (y : A4), y ∈ N → Equiv.Perm.IsThreeCycle (y : P4) →
      ∀ z : A4, Equiv.Perm.IsThreeCycle (z : P4) → z ∈ N) ∧
    (({g : A4 | (g : P4).cycleType = {3}} : Finset A4).card = 8) ∧
    (∀ (y : A4), Equiv.Perm.IsThreeCycle (y : P4) →
      (MulAction.orbit (ConjAct A4) y : Set A4).ncard = 4 ∧
      (MulAction.orbit (ConjAct A4) y⁻¹ : Set A4).ncard = 4 ∧
      Disjoint (MulAction.orbit (ConjAct A4) y : Set A4)
        (MulAction.orbit (ConjAct A4) y⁻¹ : Set A4) ∧
      (MulAction.orbit (ConjAct A4) y : Set A4) ∪
          (MulAction.orbit (ConjAct A4) y⁻¹ : Set A4) =
        {z : A4 | Equiv.Perm.IsThreeCycle (z : P4)}) ∧
    (Subgroup.closure {z : A4 | Equiv.Perm.IsThreeCycle (z : P4)} = ⊤) ∧
    (∀ (N : Subgroup A4), N.Normal → xA ∈ N →
      (∀ z : A4, Equiv.Perm.IsThreeCycle (z : P4) → z ∈ N) → N = ⊤) := by
  refine ⟨⟨gp_isThreeCycle, gp_action⟩, ⟨gp_mem, ?_⟩, gp_conj_xp,
    ⟨?_, product_actual, product_not_claimed, raw_product_actual, raw_product_not_claimed⟩,
    evaluation_facts, ?_, card_three_cycles_A4, ?_, closure_three_cycles_A4, ?_⟩
  · intro N hN hx
    exact hN.conj_mem xA hx gA
  · intro N hN hx
    exact N.mul_mem hx (hN.conj_mem xA hx gA)
  · intro N hN hx y hyN hy z hz
    exact all_three_cycles_mem_of_normal N hN y hyN hy z hz
  · intro y hy
    exact orbit_partition_three_cycle y hy
  · intro N hN hx hall
    exact eq_top_of_all_three_cycles N hall

end Arche.Lessons.EasyPieces.FourPointsProof
