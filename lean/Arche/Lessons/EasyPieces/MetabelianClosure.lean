import Mathlib

/-! Certificate of `x.grp.solvable.closure-properties.02.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.MetabelianClosure

open Subgroup
open scoped commutatorElement

def Metabelian (G : Type*) [Group G] : Prop :=
  Subgroup.derivedSeries G 2 = ⊥

abbrev S4 := Equiv.Perm (Fin 4)
abbrev S3 := Equiv.Perm (Fin 3)
abbrev A4 : Subgroup S4 := alternatingGroup (Fin 4)

noncomputable def V4 : Subgroup S4 :=
  (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype

instance kleinFour_char : (alternatingGroup.kleinFour (Fin 4)).Characteristic :=
  alternatingGroup.characteristic_kleinFour (α := Fin 4) (by simp)

instance V4_char : V4.Characteristic :=
  Subgroup.characteristic_of_characteristic_of_characteristic
    (H := A4) (K := alternatingGroup.kleinFour (Fin 4))

instance V4_normal : V4.Normal := inferInstance

lemma V4_isMulCommutative : IsMulCommutative V4 := by
  haveI : IsKleinFour (alternatingGroup.kleinFour (Fin 4)) :=
    alternatingGroup.kleinFour_isKleinFour (α := Fin 4) (by simp)
  haveI : IsMulCommutative (alternatingGroup.kleinFour (Fin 4)) :=
    IsKleinFour.isMulCommutative
  change IsMulCommutative ((alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype)
  infer_instance

lemma V4_card : Nat.card V4 = 4 := by
  rw [V4, Subgroup.card_map_of_injective A4.subtype_injective]
  exact alternatingGroup.kleinFour_card_of_card_eq_four (α := Fin 4) (by simp)

def P0 : S4 := Equiv.swap 0 1 * Equiv.swap 2 3
def P1 : S4 := Equiv.swap 0 2 * Equiv.swap 1 3
def P2 : S4 := Equiv.swap 0 3 * Equiv.swap 1 2

def P : Fin 3 → S4 := ![P0, P1, P2]

lemma P_injective : Function.Injective P := by
  decide

lemma P0_cycleType : P0.cycleType = {2, 2} := by
  rw [P0, Equiv.Perm.cycleType_swap_mul_swap_of_nodup]
  decide

lemma P1_cycleType : P1.cycleType = {2, 2} := by
  rw [P1, Equiv.Perm.cycleType_swap_mul_swap_of_nodup]
  decide

lemma P2_cycleType : P2.cycleType = {2, 2} := by
  rw [P2, Equiv.Perm.cycleType_swap_mul_swap_of_nodup]
  decide

lemma P0_mem_A4 : P0 ∈ A4 := by
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, P0_cycleType]
  decide

lemma P1_mem_A4 : P1 ∈ A4 := by
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, P1_cycleType]
  decide

lemma P2_mem_A4 : P2 ∈ A4 := by
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, P2_cycleType]
  decide

lemma P0_mem_V4 : P0 ∈ V4 := by
  rw [V4, Subgroup.mem_map]
  refine ⟨⟨P0, P0_mem_A4⟩, ?_, rfl⟩
  rw [← SetLike.mem_coe, alternatingGroup.coe_kleinFour_of_card_eq_four (by simp)]
  simp [P0_cycleType]

lemma P1_mem_V4 : P1 ∈ V4 := by
  rw [V4, Subgroup.mem_map]
  refine ⟨⟨P1, P1_mem_A4⟩, ?_, rfl⟩
  rw [← SetLike.mem_coe, alternatingGroup.coe_kleinFour_of_card_eq_four (by simp)]
  simp [P1_cycleType]

lemma P2_mem_V4 : P2 ∈ V4 := by
  rw [V4, Subgroup.mem_map]
  refine ⟨⟨P2, P2_mem_A4⟩, ?_, rfl⟩
  rw [← SetLike.mem_coe, alternatingGroup.coe_kleinFour_of_card_eq_four (by simp)]
  simp [P2_cycleType]

lemma P_mem_V4 (i : Fin 3) : P i ∈ V4 := by
  fin_cases i
  · simpa [P] using P0_mem_V4
  · simpa [P] using P1_mem_V4
  · simpa [P] using P2_mem_V4

-- Action on the three partitions of Fin 4 into two pairs
def pairFun (σ : S4) (i : Fin 3) : Fin 3 :=
  if σ * P i * σ⁻¹ = P0 then 0
  else if σ * P i * σ⁻¹ = P1 then 1
  else 2

lemma pairFun_conj_all :
    ∀ (σ : S4) (i : Fin 3), σ * P i * σ⁻¹ = P (pairFun σ i) := by
  decide

lemma pairFun_one (i : Fin 3) : pairFun 1 i = i := by
  apply P_injective
  rw [← pairFun_conj_all 1 i]
  simp

lemma pairFun_mul (σ τ : S4) (i : Fin 3) :
    pairFun (σ * τ) i = pairFun σ (pairFun τ i) := by
  apply P_injective
  rw [← pairFun_conj_all (σ * τ) i, ← pairFun_conj_all σ (pairFun τ i),
    ← pairFun_conj_all τ i]
  group

instance : MulAction S4 (Fin 3) where
  smul := pairFun
  one_smul := pairFun_one
  mul_smul := pairFun_mul

def φ : S4 →* S3 := MulAction.toPermHom S4 (Fin 3)

lemma φ_apply (σ : S4) (i : Fin 3) : (φ σ) i = pairFun σ i := rfl

lemma pairFun_eq_of_conj {σ : S4} {i k : Fin 3}
    (h : σ * P i * σ⁻¹ = P k) : pairFun σ i = k :=
  P_injective (by rw [← pairFun_conj_all σ i, h])

lemma V4_le_ker : V4 ≤ φ.ker := by
  haveI := V4_isMulCommutative
  intro x hx
  rw [MonoidHom.mem_ker]
  apply Equiv.ext
  intro i
  have hcomm : x * P i = P i * x := by
    have h := mul_comm' (⟨x, hx⟩ : V4) ⟨P i, P_mem_V4 i⟩
    exact congrArg Subtype.val h
  have hfix : x * P i * x⁻¹ = P i := by
    rw [hcomm]
    group
  rw [φ_apply]
  exact pairFun_eq_of_conj hfix

lemma explicit_of_fix :
    ∀ (σ : S4), (∀ i : Fin 3, pairFun σ i = i) →
      σ = 1 ∨ σ = P0 ∨ σ = P1 ∨ σ = P2 := by
  decide

lemma ker_le_explicit (σ : S4) (h : σ ∈ φ.ker) :
    σ = 1 ∨ σ = P0 ∨ σ = P1 ∨ σ = P2 := by
  apply explicit_of_fix
  intro i
  have hφ : φ σ = 1 := (MonoidHom.mem_ker).mp h
  have hi : (φ σ) i = (1 : S3) i := by rw [hφ]
  simpa [φ_apply] using hi

lemma explicit_le_V4 (σ : S4)
    (h : σ = 1 ∨ σ = P0 ∨ σ = P1 ∨ σ = P2) : σ ∈ V4 := by
  rcases h with rfl | rfl | rfl | rfl
  · exact V4.one_mem
  · exact P0_mem_V4
  · exact P1_mem_V4
  · exact P2_mem_V4

lemma ker_le_V4 (σ : S4) (h : σ ∈ φ.ker) : σ ∈ V4 :=
  explicit_le_V4 σ (ker_le_explicit σ h)

lemma ker_eq_V4 : φ.ker = V4 := le_antisymm ker_le_V4 V4_le_ker

lemma φ_surj : Function.Surjective φ := by
  decide

noncomputable def S4V4EquivS3 : (S4 ⧸ V4) ≃* S3 :=
  (QuotientGroup.quotientMulEquivOfEq ker_eq_V4.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ φ_surj)

-- ===== generic derived series lemmas =====

lemma derivedSeries_subgroup_le_map {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    (Subgroup.derivedSeries H n).map H.subtype ≤ Subgroup.derivedSeries G n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih ih

lemma derivedSeries_subgroup_bot {G : Type*} [Group G] (H : Subgroup G) {n : ℕ}
    (h : Subgroup.derivedSeries G n = ⊥) : Subgroup.derivedSeries H n = ⊥ := by
  have h1 := derivedSeries_subgroup_le_map H n
  rw [h] at h1
  have h2 : (Subgroup.derivedSeries H n).map H.subtype = ⊥ := le_bot_iff.mp h1
  exact (Subgroup.map_eq_bot_iff_of_injective (H := Subgroup.derivedSeries H n) H.subtype_injective).mp h2

lemma derivedSeries_quotient_bot {G : Type*} [Group G] (N : Subgroup G) [N.Normal] {n : ℕ}
    (h : Subgroup.derivedSeries G n = ⊥) :
    Subgroup.derivedSeries (G ⧸ N) n = ⊥ := by
  have hs := QuotientGroup.mk'_surjective N
  rw [← Subgroup.map_derivedSeries_eq (f := QuotientGroup.mk' N) hs n, h]
  simp

lemma derivedSeries_le_of_quotient_derivedSeries_bot {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] {n : ℕ}
    (h : Subgroup.derivedSeries (G ⧸ N) n = ⊥) :
    Subgroup.derivedSeries G n ≤ N := by
  have hs := QuotientGroup.mk'_surjective N
  have hmap : (Subgroup.derivedSeries G n).map (QuotientGroup.mk' N) = ⊥ := by
    rw [Subgroup.map_derivedSeries_eq (f := QuotientGroup.mk' N) hs n, h]
  rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap

-- ===== commutator of S4 and A4 =====

lemma commutator_le_alternating {α : Type*} [Fintype α] [DecidableEq α] :
    _root_.commutator (Equiv.Perm α) ≤ alternatingGroup α := by
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro g _ h _
  rw [Equiv.Perm.mem_alternatingGroup, map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

lemma threeCycle_mem_commutator {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} (hg : g.IsThreeCycle) :
    g ∈ _root_.commutator (Equiv.Perm α) := by
  have hcard := hg.card_supportFinset
  have hne : g.supportFinset.Nonempty := by
    rw [← Finset.card_pos, hcard]
    norm_num
  obtain ⟨a, ha⟩ := hne
  have hg_eq : g = Equiv.swap a (g a) * Equiv.swap (g a) (g (g a)) :=
    (hg.eq_swap_mul_swap_iff_mem_supportFinset).mpr ha
  set s : Equiv.Perm α := Equiv.swap a (g a)
  set t : Equiv.Perm α := Equiv.swap (g a) (g (g a))
  have hs_inv : s⁻¹ = s := by
    simp [s, Equiv.symm_swap]
  have ht_inv : t⁻¹ = t := by
    simp [t, Equiv.symm_swap]
  have hst : ⁅s, t⁆ = g * g := by
    rw [commutatorElement_def, hs_inv, ht_inv]
    have h1 : s * t * s * t = (s * t) * (s * t) := by simp only [mul_assoc]
    rw [h1, ← hg_eq]
  have hcomm_mem : ⁅s, t⁆ ∈ _root_.commutator (Equiv.Perm α) := by
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top s) (Subgroup.mem_top t)
  have hg2 : g * g ∈ _root_.commutator (Equiv.Perm α) := by
    rw [← hst]
    exact hcomm_mem
  have h3pow : g ^ 3 = 1 := by
    rw [← pow_orderOf_eq_one g, hg.orderOf]
  have hg_eq_sq : g = (g * g) * (g * g) := by
    have h4 : (g * g) * (g * g) = g ^ 4 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
    rw [h4, show (4 : ℕ) = 3 + 1 from rfl, pow_succ, h3pow, one_mul]
  rw [hg_eq_sq]
  exact mul_mem hg2 hg2

lemma commutator_S4_eq_A4 : _root_.commutator S4 = A4 := by
  apply le_antisymm commutator_le_alternating
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro g hg
  exact threeCycle_mem_commutator hg

lemma derivedSeries_S4_one : Subgroup.derivedSeries S4 1 = A4 := by
  rw [Subgroup.derivedSeries_one, commutator_S4_eq_A4]

lemma commutator_A4_eq_kleinFour :
    _root_.commutator A4 = alternatingGroup.kleinFour (Fin 4) :=
  (alternatingGroup.kleinFour_eq_commutator (α := Fin 4) (by simp)).symm

lemma derivedSeries_S4_two : Subgroup.derivedSeries S4 2 = V4 := by
  calc Subgroup.derivedSeries S4 2
      = ⁅Subgroup.derivedSeries S4 1, Subgroup.derivedSeries S4 1⁆ := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.derivedSeries_succ]
    _ = ⁅A4, A4⁆ := by rw [derivedSeries_S4_one]
    _ = (_root_.commutator A4).map A4.subtype :=
        (Subgroup.map_subtype_commutator A4).symm
    _ = (alternatingGroup.kleinFour (Fin 4)).map A4.subtype := by
        rw [commutator_A4_eq_kleinFour]
    _ = V4 := rfl

lemma V4_ne_bot : V4 ≠ ⊥ := by
  intro h
  have hc := V4_card
  rw [h] at hc
  simp at hc

lemma derivedSeries_S4_three : Subgroup.derivedSeries S4 3 = ⊥ := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Subgroup.derivedSeries_succ, derivedSeries_S4_two,
    Subgroup.commutator_self_eq_bot_iff]
  exact V4_isMulCommutative

lemma not_metabelian_S4 : ¬ Metabelian S4 := by
  intro h
  have h2 : Subgroup.derivedSeries S4 2 = ⊥ := h
  rw [derivedSeries_S4_two] at h2
  exact V4_ne_bot h2

-- ===== S3 and A4 metabelian =====

lemma derivedSeries_S3_two : Subgroup.derivedSeries S3 2 = ⊥ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one]
  have hle : _root_.commutator S3 ≤ alternatingGroup (Fin 3) := commutator_le_alternating
  have hbot : ⁅alternatingGroup (Fin 3), alternatingGroup (Fin 3)⁆ = ⊥ := by
    rw [Subgroup.commutator_self_eq_bot_iff]
    exact alternatingGroup.isMulCommutative_of_card_le_three (α := Fin 3) (by simp)
  apply le_antisymm ?_ bot_le
  exact (Subgroup.commutator_mono hle hle).trans (le_of_eq hbot)

lemma metabelian_S3 : Metabelian S3 := derivedSeries_S3_two

lemma derivedSeries_A4_two : Subgroup.derivedSeries A4 2 = ⊥ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one,
    commutator_A4_eq_kleinFour, Subgroup.commutator_self_eq_bot_iff]
  haveI : IsKleinFour (alternatingGroup.kleinFour (Fin 4)) :=
    alternatingGroup.kleinFour_isKleinFour (α := Fin 4) (by simp)
  exact IsKleinFour.isMulCommutative

lemma metabelian_A4 : Metabelian A4 := derivedSeries_A4_two

lemma derivedSeries_V4_one : Subgroup.derivedSeries V4 1 = ⊥ := by
  rw [Subgroup.derivedSeries_one, commutator_eq_bot_iff]
  exact V4_isMulCommutative

lemma card_quot_A4 : Nat.card (S4 ⧸ A4) = 2 := by
  rw [← Subgroup.index_eq_card]
  exact alternatingGroup.index_eq_two (α := Fin 4)

lemma quot_A4_isMulCommutative : IsMulCommutative (S4 ⧸ A4) := by
  rw [Subgroup.Normal.quotient_commutative_iff_commutator_le, commutator_S4_eq_A4]

-- ===== extension bounds from part 3 =====

lemma derivedSeries_three_bot_of_abelian_subgroup_metabelian_quotient
    {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : IsMulCommutative N) (hQ : Metabelian (G ⧸ N)) :
    Subgroup.derivedSeries G 3 = ⊥ := by
  have h2N : Subgroup.derivedSeries G 2 ≤ N :=
    derivedSeries_le_of_quotient_derivedSeries_bot N (n := 2) hQ
  have hstep : Subgroup.derivedSeries G 3 =
      ⁅Subgroup.derivedSeries G 2, Subgroup.derivedSeries G 2⁆ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Subgroup.derivedSeries_succ]
  rw [hstep]
  apply le_antisymm ?_ bot_le
  refine (Subgroup.commutator_mono h2N h2N).trans ?_
  have hbot : ⁅N, N⁆ = ⊥ := Subgroup.commutator_self_eq_bot_iff.mpr hN
  rw [hbot]

lemma derivedSeries_three_bot_of_metabelian_subgroup_abelian_quotient
    {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : Metabelian N) (hQ : IsMulCommutative (G ⧸ N)) :
    Subgroup.derivedSeries G 3 = ⊥ := by
  have hN' : Subgroup.derivedSeries N 2 = ⊥ := hN
  have h1N : Subgroup.derivedSeries G 1 ≤ N := by
    rw [Subgroup.derivedSeries_one]
    exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ
  have hG2 : Subgroup.derivedSeries G 2 ≤ ⁅N, N⁆ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.derivedSeries_succ]
    exact Subgroup.commutator_mono h1N h1N
  have hNN : ⁅⁅N, N⁆, ⁅N, N⁆⁆ = ⊥ := by
    have hcalc : (Subgroup.derivedSeries N 2).map N.subtype = ⁅⁅N, N⁆, ⁅N, N⁆⁆ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.derivedSeries_succ,
        Subgroup.map_commutator, Subgroup.derivedSeries_one]
      simp only [Subgroup.map_subtype_commutator]
    have hmap : (Subgroup.derivedSeries N 2).map N.subtype = ⊥ := by
      rw [hN']
      simp
    rw [← hcalc]
    exact hmap
  have hstep : Subgroup.derivedSeries G 3 =
      ⁅Subgroup.derivedSeries G 2, Subgroup.derivedSeries G 2⁆ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Subgroup.derivedSeries_succ]
  rw [hstep]
  apply le_antisymm ?_ bot_le
  exact (Subgroup.commutator_mono hG2 hG2).trans (le_of_eq hNN)


lemma metabelian_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : Metabelian H) : Metabelian G := by
  have hH : Subgroup.derivedSeries H 2 = ⊥ := h
  have hsurj : Function.Surjective e.toMonoidHom := e.surjective
  have hmap : (Subgroup.derivedSeries G 2).map e.toMonoidHom = ⊥ := by
    rw [Subgroup.map_derivedSeries_eq (f := e.toMonoidHom) hsurj 2, hH]
  exact (Subgroup.map_eq_bot_iff_of_injective
    (H := Subgroup.derivedSeries G 2) (EquivLike.injective e)).mp hmap

lemma metabelian_quot_V4 : Metabelian (S4 ⧸ V4) :=
  metabelian_of_mulEquiv S4V4EquivS3 metabelian_S3

universe u

theorem main :
    -- (a) and (b): subgroup/quotient bounds, n-wise, hence closure for metabelian groups
    (∀ (G : Type u) [Group G] (H : Subgroup G) (n : ℕ),
      Subgroup.derivedSeries G n = ⊥ → Subgroup.derivedSeries H n = ⊥) ∧
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal] (n : ℕ),
      Subgroup.derivedSeries G n = ⊥ → Subgroup.derivedSeries (G ⧸ N) n = ⊥) ∧
    (∀ (G : Type u) [Group G] (H : Subgroup G),
      Metabelian G → Metabelian H) ∧
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal],
      Metabelian G → Metabelian (G ⧸ N)) ∧
    -- (c) counterexample: S₄ and V₄
    (V4.Normal ∧
      IsMulCommutative V4 ∧
      Nonempty ((S4 ⧸ V4) ≃* S3) ∧
      Metabelian (S4 ⧸ V4) ∧
      Metabelian S3 ∧
      ¬ Metabelian S4) ∧
    -- (d) counterexample: S₄ and A₄
    (A4.Normal ∧
      Metabelian A4 ∧
      _root_.commutator A4 = alternatingGroup.kleinFour (Fin 4) ∧
      Subgroup.derivedSeries V4 1 = ⊥ ∧
      Nat.card (S4 ⧸ A4) = 2 ∧
      IsMulCommutative (S4 ⧸ A4) ∧
      ¬ Metabelian S4) ∧
    -- S₄ has derived length exactly 3, so it reaches the extension bound
    (Subgroup.derivedSeries S4 1 = A4 ∧
      Subgroup.derivedSeries S4 2 = V4 ∧
      Subgroup.derivedSeries S4 3 = ⊥ ∧ ¬ Metabelian S4) ∧
    -- extension bound consequences in (c) and (d): dl(G) ≤ 3
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal],
      IsMulCommutative N → Metabelian (G ⧸ N) → Subgroup.derivedSeries G 3 = ⊥) ∧
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal],
      Metabelian N → IsMulCommutative (G ⧸ N) → Subgroup.derivedSeries G 3 = ⊥) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ H n h
    exact derivedSeries_subgroup_bot H h
  · intro G _ N _ n h
    exact derivedSeries_quotient_bot N h
  · intro G _ H h
    exact derivedSeries_subgroup_bot H h
  · intro G _ N _ h
    exact derivedSeries_quotient_bot N h
  · exact ⟨V4_normal, V4_isMulCommutative, ⟨S4V4EquivS3⟩, metabelian_quot_V4,
      metabelian_S3, not_metabelian_S4⟩
  · exact ⟨inferInstance, metabelian_A4, commutator_A4_eq_kleinFour, derivedSeries_V4_one,
      card_quot_A4, quot_A4_isMulCommutative, not_metabelian_S4⟩
  · exact ⟨derivedSeries_S4_one, derivedSeries_S4_two, derivedSeries_S4_three,
      not_metabelian_S4⟩
  · intro G _ N _ hN hQ
    exact derivedSeries_three_bot_of_abelian_subgroup_metabelian_quotient N hN hQ
  · intro G _ N _ hN hQ
    exact derivedSeries_three_bot_of_metabelian_subgroup_abelian_quotient N hN hQ

end Arche.Lessons.EasyPieces.MetabelianClosure
