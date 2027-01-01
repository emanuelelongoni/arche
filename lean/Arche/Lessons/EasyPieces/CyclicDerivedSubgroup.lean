import Mathlib

/-! Certificate of `x.grp.solvable.derived-series.11.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.CyclicDerivedSubgroup

universe u

/-- A group is metabelian if its second derived subgroup is trivial. -/
def Metabelian (G : Type*) [Group G] : Prop :=
  Subgroup.derivedSeries G 2 = ⊥

abbrev S4 : Type := Equiv.Perm (Fin 4)
abbrev A4 : Subgroup S4 := alternatingGroup (Fin 4)
abbrev V4 : Subgroup A4 := alternatingGroup.kleinFour (Fin 4)

/-! ### General part -/

lemma cyclic_commutator_metabelian {G : Type*} [Group G]
    (hG : IsCyclic (_root_.commutator G)) : Metabelian G := by
  unfold Metabelian
  rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.derivedSeries_succ,
    Subgroup.derivedSeries_one, Subgroup.commutator_self_eq_bot_iff]
  haveI : IsCyclic (_root_.commutator G) := hG
  infer_instance

lemma characteristic_of_isCyclic {H : Type*} [Group H] [IsCyclic H]
    (K : Subgroup H) : K.Characteristic := by
  classical
  obtain ⟨c, hc⟩ :=
    isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic H)
  have hKle : K ≤ Subgroup.zpowers c := by
    rw [hc]
    exact le_top
  obtain ⟨m, rfl⟩ := (Subgroup.le_zpowers_iff c K).mp hKle
  rw [Subgroup.characteristic_iff_map_le]
  intro φ
  rw [MonoidHom.map_zpowers, Subgroup.zpowers_le, map_pow]
  have hφc : φ.toMonoidHom c ∈ Subgroup.zpowers c := by
    rw [hc]
    exact Subgroup.mem_top _
  rw [Subgroup.mem_zpowers_iff] at hφc
  obtain ⟨k, hk⟩ := hφc
  rw [← hk]
  have hpow : (c ^ k) ^ m = (c ^ m) ^ k := by
    rw [← zpow_natCast (c ^ k) m, zpow_comm, zpow_natCast]
  rw [hpow]
  exact Subgroup.zpow_mem_zpowers (c ^ m) k

lemma normal_of_isCyclic_commutator {G : Type*} [Group G]
    (hG : IsCyclic (_root_.commutator G)) :
    ∀ K : Subgroup G, K ≤ _root_.commutator G → K.Normal := by
  intro K hK
  let K' : Subgroup (_root_.commutator G) := K.subgroupOf (_root_.commutator G)
  haveI : IsCyclic (_root_.commutator G) := hG
  haveI hchar : K'.Characteristic := characteristic_of_isCyclic K'
  have hnormal : (K'.map (_root_.commutator G).subtype).Normal :=
    ConjAct.normal_of_characteristic_of_normal (H := _root_.commutator G) (K := K')
  have hmap : K'.map (_root_.commutator G).subtype = K :=
    Subgroup.map_subgroupOf_eq_of_le hK
  rwa [hmap] at hnormal

/-! ### Counterexample in `A₄` -/

def P0 : S4 := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3

lemma P0_cycleType : P0.cycleType = {2, 2} := by
  rw [P0, Equiv.Perm.cycleType_swap_mul_swap_of_nodup]
  decide

lemma P0_mem_A4 : P0 ∈ A4 := by
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, P0_cycleType]
  decide

def p0 : A4 := ⟨P0, P0_mem_A4⟩

lemma V4_isMulCommutative : IsMulCommutative V4 := by
  haveI : IsKleinFour (alternatingGroup.kleinFour (Fin 4)) :=
    alternatingGroup.kleinFour_isKleinFour (α := Fin 4) (by simp)
  exact IsKleinFour.isMulCommutative

lemma commutator_A4_eq_V4 : _root_.commutator A4 = V4 :=
  (alternatingGroup.kleinFour_eq_commutator (α := Fin 4) (by simp)).symm

lemma p0_mem_V4 : p0 ∈ V4 := by
  rw [V4, ← SetLike.mem_coe, alternatingGroup.coe_kleinFour_of_card_eq_four (by simp)]
  simp [p0, P0_cycleType]

lemma zpowers_p0_le_commutator :
    Subgroup.zpowers p0 ≤ _root_.commutator A4 := by
  rw [commutator_A4_eq_V4]
  exact Subgroup.zpowers_le.mpr p0_mem_V4

lemma p0_sq : p0 ^ 2 = 1 := by
  apply Subtype.ext
  change P0 ^ 2 = 1
  decide

lemma p0_ne_one : p0 ≠ 1 := by
  intro h
  have hv := congrArg (fun f : S4 => f 0) (congrArg Subtype.val h)
  have h0 : P0 0 = (0 : Fin 4) := by
    simpa [p0] using hv
  have h1 : P0 0 = (1 : Fin 4) := by
    decide
  have h10 : (1 : Fin 4) = 0 := by rw [← h1, h0]
  exact absurd h10 (by decide)

def C0 : S4 := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2

lemma C0_mem_A4 : C0 ∈ A4 := by
  rw [Equiv.Perm.mem_alternatingGroup, C0, Equiv.Perm.sign_mul]
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  rw [Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]
  simp

def c0 : A4 := ⟨C0, C0_mem_A4⟩

lemma conj_C0_P0_apply_zero : (C0 * P0 * C0⁻¹) 0 = 3 := by
  decide

lemma P0_apply_zero : P0 0 = 1 := by
  decide

lemma conj_ne_one : c0 * p0 * c0⁻¹ ≠ (1 : A4) := by
  intro h
  have hv := congrArg (fun f : S4 => f 0) (congrArg Subtype.val h)
  have h0 : (C0 * P0 * C0⁻¹) 0 = (0 : Fin 4) := by
    simpa [c0, p0] using hv
  rw [conj_C0_P0_apply_zero] at h0
  exact absurd h0 (by decide)

lemma conj_ne_p0 : c0 * p0 * c0⁻¹ ≠ p0 := by
  intro h
  have hv := congrArg (fun f : S4 => f 0) (congrArg Subtype.val h)
  have h0 : (C0 * P0 * C0⁻¹) 0 = P0 0 := by
    simpa [c0, p0] using hv
  rw [conj_C0_P0_apply_zero, P0_apply_zero] at h0
  exact absurd h0 (by decide)

lemma mem_zpowers_of_sq_eq_one {G : Type*} [Group G] {g x : G}
    (hg : g ^ 2 = 1) (hx : x ∈ Subgroup.zpowers g) : x = 1 ∨ x = g := by
  rw [Subgroup.mem_zpowers_iff] at hx
  obtain ⟨k, rfl⟩ := hx
  have hred : g ^ k = g ^ (k % (2 : ℤ)) := zpow_eq_zpow_emod' k hg
  rw [hred]
  rcases Int.emod_two_eq_zero_or_one k with hk | hk
  · left
    rw [hk, zpow_zero]
  · right
    rw [hk, zpow_one]

lemma zpowers_p0_set : (Subgroup.zpowers p0 : Set A4) = {1, p0} := by
  ext x
  constructor
  · intro hx
    rcases mem_zpowers_of_sq_eq_one p0_sq hx with hx1 | hxp
    · simp [hx1]
    · simp [hxp]
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx1 | hxp
    · rw [hx1]
      exact Subgroup.one_mem _
    · rw [hxp]
      exact Subgroup.mem_zpowers p0

lemma zpowers_p0_not_normal : ¬ (Subgroup.zpowers p0).Normal := by
  intro hN
  have hmem : c0 * p0 * c0⁻¹ ∈ Subgroup.zpowers p0 :=
    hN.conj_mem p0 (Subgroup.mem_zpowers p0) c0
  rcases mem_zpowers_of_sq_eq_one p0_sq hmem with h1 | hp
  · exact conj_ne_one h1
  · exact conj_ne_p0 hp

theorem main :
    (∀ (G : Type u) [Group G],
      IsCyclic (_root_.commutator G) →
      Metabelian G ∧
        ∀ K : Subgroup G, K ≤ _root_.commutator G → K.Normal) ∧
    (IsMulCommutative V4 ∧
      _root_.commutator A4 = V4 ∧
      ∃ p : A4,
        (p : S4) = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∧
        p ^ 2 = 1 ∧ p ≠ 1 ∧
        (Subgroup.zpowers p : Set A4) = {1, p} ∧
        Subgroup.zpowers p ≤ _root_.commutator A4 ∧
        ¬ (Subgroup.zpowers p).Normal) := by
  constructor
  · intro G _ hG
    exact ⟨cyclic_commutator_metabelian hG,
      normal_of_isCyclic_commutator hG⟩
  · exact ⟨V4_isMulCommutative, commutator_A4_eq_V4, p0, rfl, p0_sq, p0_ne_one,
      zpowers_p0_set, zpowers_p0_le_commutator, zpowers_p0_not_normal⟩

end Arche.Lessons.EasyPieces.CyclicDerivedSubgroup
