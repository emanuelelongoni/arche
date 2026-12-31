import Mathlib

/-! Certificate of `dev.grp.nilpotent.fitting.four-elements/s4-layers`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.LayersOfS4

open Equiv.Perm
open scoped Pointwise

abbrev S4 : Type := Equiv.Perm (Fin 4)
abbrev A4 : Subgroup S4 := alternatingGroup (Fin 4)
abbrev V4 : Subgroup A4 := alternatingGroup.kleinFour (Fin 4)

instance V4_normal : V4.Normal :=
  alternatingGroup.normal_kleinFour (α := Fin 4) (by simp)

/-- The cycle `(0 1 2)` on `Fin 4`, corresponding to `(1 2 3)` under the shift
`i ↦ i+1`. -/
def tauS : S4 := Equiv.swap (0 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 1

lemma tauS_isThreeCycle : Equiv.Perm.IsThreeCycle tauS := by
  simpa [tauS] using
    (Equiv.Perm.isThreeCycle_swap_mul_swap_same
      (a := (0 : Fin 4)) (b := 2) (c := 1) (by decide) (by decide) (by decide))

lemma tauS_mem_A4 : tauS ∈ A4 :=
  tauS_isThreeCycle.mem_alternatingGroup

def tauA : A4 := ⟨tauS, tauS_mem_A4⟩

/-- Conjugation by `g` fixes every element of the quotient `G ⧸ N`. -/
def FixedOnQuot {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (g : G) : Prop :=
  ∀ x : G, ((g * x * g⁻¹ : G) : G ⧸ N) = (x : G ⧸ N)

/-- Conjugation by `g` fixes every element of the normal subgroup `H`. -/
def FixedOnSubgroup {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (g : G) : Prop :=
  ∀ h : H, g * (h : G) * g⁻¹ = (h : G)

lemma conj_fixed_quot_of_comm {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    [IsMulCommutative (G ⧸ N)] (g x : G) :
    ((g * x * g⁻¹ : G) : G ⧸ N) = (x : G ⧸ N) := by
  change (QuotientGroup.mk' N) (g * x * g⁻¹) = (QuotientGroup.mk' N) x
  rw [map_mul, map_mul, map_inv]
  rw [mul_comm' ((QuotientGroup.mk' N) g) ((QuotientGroup.mk' N) x)]
  rw [mul_assoc, mul_inv_cancel, mul_one]

-- The three non-identity elements of the Klein four subgroup.
def d1 : S4 := Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3
def d2 : S4 := Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2
def d3 : S4 := Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3

lemma d1_cycleType : d1.cycleType = {2, 2} := by
  simpa [d1] using
    (Equiv.Perm.cycleType_swap_mul_swap_of_nodup
      (x := (0 : Fin 4)) (y := 1) (z := 2) (t := 3) (by decide))

lemma d2_cycleType : d2.cycleType = {2, 2} := by
  simpa [d2] using
    (Equiv.Perm.cycleType_swap_mul_swap_of_nodup
      (x := (0 : Fin 4)) (y := 3) (z := 1) (t := 2) (by decide))

lemma d3_cycleType : d3.cycleType = {2, 2} := by
  simpa [d3] using
    (Equiv.Perm.cycleType_swap_mul_swap_of_nodup
      (x := (0 : Fin 4)) (y := 2) (z := 1) (t := 3) (by decide))

lemma d1_mem_A4 : d1 ∈ A4 :=
  Equiv.Perm.cycleType_eq_two_two_subset_alternatingGroup d1_cycleType

lemma d2_mem_A4 : d2 ∈ A4 :=
  Equiv.Perm.cycleType_eq_two_two_subset_alternatingGroup d2_cycleType

lemma d3_mem_A4 : d3 ∈ A4 :=
  Equiv.Perm.cycleType_eq_two_two_subset_alternatingGroup d3_cycleType

def a1 : A4 := ⟨d1, d1_mem_A4⟩
def a2 : A4 := ⟨d2, d2_mem_A4⟩
def a3 : A4 := ⟨d3, d3_mem_A4⟩

lemma a1_mem_V4 : a1 ∈ V4 :=
  Subgroup.subset_closure (show (a1 : A4).val.cycleType = {2, 2} from d1_cycleType)

lemma a2_mem_V4 : a2 ∈ V4 :=
  Subgroup.subset_closure (show (a2 : A4).val.cycleType = {2, 2} from d2_cycleType)

lemma a3_mem_V4 : a3 ∈ V4 :=
  Subgroup.subset_closure (show (a3 : A4).val.cycleType = {2, 2} from d3_cycleType)

def v1 : V4 := ⟨a1, a1_mem_V4⟩
def v2 : V4 := ⟨a2, a2_mem_V4⟩
def v3 : V4 := ⟨a3, a3_mem_V4⟩

lemma conj_v1 : MulAut.conjNormal tauA v1 = v2 := by
  apply Subtype.ext
  apply Subtype.ext
  change tauS * d1 * tauS⁻¹ = d2
  decide

lemma conj_v2 : MulAut.conjNormal tauA v2 = v3 := by
  apply Subtype.ext
  apply Subtype.ext
  change tauS * d2 * tauS⁻¹ = d3
  decide

lemma conj_v3 : MulAut.conjNormal tauA v3 = v1 := by
  apply Subtype.ext
  apply Subtype.ext
  change tauS * d3 * tauS⁻¹ = d1
  decide

lemma d1_ne_one : d1 ≠ 1 := by decide
lemma d2_ne_one : d2 ≠ 1 := by decide
lemma d3_ne_one : d3 ≠ 1 := by decide
lemma d1_ne_d2 : d1 ≠ d2 := by decide
lemma d1_ne_d3 : d1 ≠ d3 := by decide
lemma d2_ne_d3 : d2 ≠ d3 := by decide

lemma v1_ne_one : v1 ≠ 1 := by
  intro h
  have h' : ((v1 : A4) : S4) = 1 := by
    simpa using congrArg (fun x : V4 => ((x : A4) : S4)) h
  change d1 = 1 at h'
  exact d1_ne_one h'

lemma v2_ne_one : v2 ≠ 1 := by
  intro h
  have h' : ((v2 : A4) : S4) = 1 := by
    simpa using congrArg (fun x : V4 => ((x : A4) : S4)) h
  change d2 = 1 at h'
  exact d2_ne_one h'

lemma v3_ne_one : v3 ≠ 1 := by
  intro h
  have h' : ((v3 : A4) : S4) = 1 := by
    simpa using congrArg (fun x : V4 => ((x : A4) : S4)) h
  change d3 = 1 at h'
  exact d3_ne_one h'

lemma v1_ne_v2 : v1 ≠ v2 := by
  intro h
  have h' : ((v1 : A4) : S4) = ((v2 : A4) : S4) := by
    simpa using congrArg (fun x : V4 => ((x : A4) : S4)) h
  change d1 = d2 at h'
  exact d1_ne_d2 h'

lemma v1_ne_v3 : v1 ≠ v3 := by
  intro h
  have h' : ((v1 : A4) : S4) = ((v3 : A4) : S4) := by
    simpa using congrArg (fun x : V4 => ((x : A4) : S4)) h
  change d1 = d3 at h'
  exact d1_ne_d3 h'

lemma v2_ne_v3 : v2 ≠ v3 := by
  intro h
  have h' : ((v2 : A4) : S4) = ((v3 : A4) : S4) := by
    simpa using congrArg (fun x : V4 => ((x : A4) : S4)) h
  change d2 = d3 at h'
  exact d2_ne_d3 h'

lemma card_S4 : Nat.card S4 = 24 := by
  rw [S4, Nat.card_perm]
  norm_num

lemma card_A4 : Nat.card A4 = 12 :=
  alternatingGroup.card_of_card_eq_four (α := Fin 4) (by simp)

lemma card_V4 : Nat.card V4 = 4 :=
  alternatingGroup.kleinFour_card_of_card_eq_four (α := Fin 4) (by simp)

lemma card_quot_S4_A4 : Nat.card (S4 ⧸ A4) = 2 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (s := A4)
  rw [card_S4, card_A4] at h
  omega

lemma card_quot_A4_V4 : Nat.card (A4 ⧸ V4) = 3 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (s := V4)
  change Nat.card A4 = Nat.card (A4 ⧸ V4) * Nat.card V4 at h
  rw [card_A4, card_V4] at h
  omega

lemma A4_lt_top : A4 < (⊤ : Subgroup S4) := by
  rw [lt_top_iff_ne_top]
  intro h
  have hc : Nat.card A4 = Nat.card (⊤ : Subgroup S4) := by rw [h]
  rw [card_A4, Subgroup.card_top, card_S4] at hc
  omega

lemma V4_lt_top : V4 < (⊤ : Subgroup A4) := by
  rw [lt_top_iff_ne_top]
  intro h
  have hc : Nat.card V4 = Nat.card (⊤ : Subgroup A4) := by rw [h]
  rw [card_V4, Subgroup.card_top, card_A4] at hc
  omega

lemma V4_ne_bot : V4 ≠ ⊥ := by
  haveI : Finite V4 := Nat.finite_of_card_ne_zero (by rw [card_V4]; norm_num)
  rw [← Subgroup.one_lt_card_iff_ne_bot]
  rw [card_V4]
  norm_num

lemma V4_isMulCommutative : IsMulCommutative V4 := by
  haveI : IsKleinFour V4 :=
    alternatingGroup.kleinFour_isKleinFour (α := Fin 4) (by simp)
  exact IsKleinFour.isMulCommutative

lemma quot_A4_V4_comm : IsMulCommutative (A4 ⧸ V4) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : IsCyclic (A4 ⧸ V4) := isCyclic_of_prime_card card_quot_A4_V4
  infer_instance

lemma fixed_top_quot : FixedOnQuot A4 tauS := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : IsCyclic (S4 ⧸ A4) := isCyclic_of_prime_card card_quot_S4_A4
  exact fun x => conj_fixed_quot_of_comm (N := A4) tauS x

lemma fixed_middle_quot : FixedOnQuot V4 tauA := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : IsCyclic (A4 ⧸ V4) := isCyclic_of_prime_card card_quot_A4_V4
  exact fun x => conj_fixed_quot_of_comm (N := V4) tauA x

lemma tau_coset_ne_one : ((tauA : A4) : A4 ⧸ V4) ≠ 1 := by
  intro h
  have hmem := (QuotientGroup.eq_one_iff (tauA : A4)).mp h
  rw [← SetLike.mem_coe,
    alternatingGroup.coe_kleinFour_of_card_eq_four (α := Fin 4) (by simp)] at hmem
  rcases hmem with h1 | hct
  · have htau : tauS = 1 := by
      have := congrArg (fun x : A4 => (x : S4)) (show (tauA : A4) = 1 from h1)
      simpa [tauA] using this
    exact tauS_isThreeCycle.ne_one htau
  · have hct3 := tauS_isThreeCycle.cycleType
    change tauS.cycleType = {2, 2} at hct
    rw [hct3] at hct
    have hc := congrArg Multiset.card hct
    simp at hc

lemma not_fixed_on_V4 : ¬ FixedOnSubgroup V4 tauA := by
  intro hfix
  have ha := hfix v1
  have hconj : MulAut.conjNormal tauA v1 = v1 := by
    apply Subtype.ext
    simpa [MulAut.conjNormal_apply] using ha
  have : v2 = v1 := by
    rw [← conj_v1, hconj]
  exact v1_ne_v2 this.symm

lemma mem_V4_implies_fixed_on_V4 :
    (tauA : A4) ∈ V4 → FixedOnSubgroup V4 tauA := by
  intro hmem h
  haveI : IsMulCommutative V4 := V4_isMulCommutative
  let t : V4 := ⟨tauA, hmem⟩
  have hcommV : t * h = h * t := mul_comm' t h
  have hcommA : tauA * (h : A4) = (h : A4) * tauA := by
    simpa [t] using congrArg (fun x : V4 => (x : A4)) hcommV
  calc
    tauA * (h : A4) * tauA⁻¹ = (h : A4) * tauA * tauA⁻¹ := by rw [hcommA]
    _ = (h : A4) := by simp

lemma moves_three :
    ∃ a b c : V4,
      a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ v : V4, v = 1 ∨ v = a ∨ v = b ∨ v = c) ∧
      MulAut.conjNormal tauA a = b ∧
      MulAut.conjNormal tauA b = c ∧
      MulAut.conjNormal tauA c = a := by
  refine ⟨v1, v2, v3, v1_ne_one, v2_ne_one, v3_ne_one,
    v1_ne_v2, v1_ne_v3, v2_ne_v3, ?_, conj_v1, conj_v2, conj_v3⟩
  haveI : Fintype V4 := Fintype.ofFinite V4
  have hcardF : Fintype.card V4 = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_V4
  intro v
  have h1not : (1 : V4) ∉ ({v1, v2, v3} : Finset V4) := by
    simp [v1_ne_one.symm, v2_ne_one.symm, v3_ne_one.symm]
  have h2not : v1 ∉ ({v2, v3} : Finset V4) := by
    simp [v1_ne_v2, v1_ne_v3]
  have h3not : v2 ∉ ({v3} : Finset V4) := by
    simp [v2_ne_v3]
  have hsetcard : ({1, v1, v2, v3} : Finset V4).card = 4 := by
    rw [Finset.card_insert_of_notMem h1not, Finset.card_insert_of_notMem h2not,
        Finset.card_insert_of_notMem h3not, Finset.card_singleton]
  have hfuniv : ({1, v1, v2, v3} : Finset V4) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [hsetcard, Finset.card_univ, hcardF]
  have hv : v ∈ ({1, v1, v2, v3} : Finset V4) := by
    rw [hfuniv]
    exact Finset.mem_univ v
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  exact hv

lemma subsingleton_mulAut_of_card_two {G : Type*} [Group G] (h : Nat.card G = 2) :
    Subsingleton (MulAut G) := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by omega : Nat.card G ≠ 0)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : IsCyclic G := isCyclic_of_prime_card h
  have hcard : Nat.card (MulAut G) = 1 := by
    rw [IsCyclic.card_mulAut, h]
    norm_num
  exact (Nat.card_eq_one_iff_unique.mp hcard).1

lemma double_transposition_of_commutes_with_conjugates (z : S4) (hz : z ≠ 1)
    (hcomm : ∀ g : S4, z * (g * z * g⁻¹) = (g * z * g⁻¹) * z) :
    z = d1 ∨ z = d2 ∨ z = d3 := by
  revert z
  decide

lemma centralizer_double_transpositions (z : S4)
    (h1 : z * d1 = d1 * z) (h2 : z * d2 = d2 * z) (h3 : z * d3 = d3 * z) :
    z = 1 ∨ z = d1 ∨ z = d2 ∨ z = d3 := by
  revert z
  decide

/-- The Klein four subgroup regarded as a subgroup of `S4`. -/
abbrev VS4 : Subgroup S4 := V4.map A4.subtype

instance VS4_normal : VS4.Normal := by
  haveI : V4.Characteristic :=
    alternatingGroup.characteristic_kleinFour (α := Fin 4) (by simp)
  infer_instance

lemma d1_mem_VS4 : d1 ∈ VS4 := by
  change A4.subtype a1 ∈ V4.map A4.subtype
  exact Subgroup.mem_map_of_mem A4.subtype a1_mem_V4

lemma d2_mem_VS4 : d2 ∈ VS4 := by
  change A4.subtype a2 ∈ V4.map A4.subtype
  exact Subgroup.mem_map_of_mem A4.subtype a2_mem_V4

lemma d3_mem_VS4 : d3 ∈ VS4 := by
  change A4.subtype a3 ∈ V4.map A4.subtype
  exact Subgroup.mem_map_of_mem A4.subtype a3_mem_V4

lemma V4_isPGroup_two : IsPGroup 2 V4 := by
  apply IsPGroup.of_card (p := 2) (n := 2)
  rw [card_V4]
  norm_num

lemma VS4_nilpotent : Group.IsNilpotent VS4 := by
  haveI : Finite V4 := Nat.finite_of_card_ne_zero (by rw [card_V4]; norm_num)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Group.IsNilpotent V4 := V4_isPGroup_two.isNilpotent
  let e : V4 ≃* VS4 :=
    Subgroup.equivMapOfInjective V4 A4.subtype (Subgroup.subtype_injective A4)
  exact Group.nilpotent_of_mulEquiv e

lemma tauS_not_mem_VS4 : tauS ∉ VS4 := by
  intro hmem
  rw [VS4, Subgroup.mem_map] at hmem
  obtain ⟨x, hxV, hxval⟩ := hmem
  have hxeq : x = tauA := Subtype.ext hxval
  rw [hxeq] at hxV
  exact tau_coset_ne_one ((QuotientGroup.eq_one_iff (tauA : A4)).mpr hxV)

lemma normal_nilpotent_le_VS4 (H : Subgroup S4) [H.Normal] [Group.IsNilpotent H] :
    H ≤ VS4 := by
  by_cases hbot : H = ⊥
  · intro x hx
    rw [hbot, Subgroup.mem_bot] at hx
    subst x
    exact Subgroup.one_mem VS4
  · haveI : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hbot
    have hcenter_ne : Subgroup.center H ≠ ⊥ := Group.IsNilpotent.center_ne_bot H
    obtain ⟨w, hw_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hcenter_ne
    let zS : S4 := ((w : H) : S4)
    have hzS_ne : zS ≠ 1 := by
      intro h
      apply hw_ne
      apply Subtype.ext
      apply Subtype.ext
      exact h
    have hy_center (g : S4) :
        (MulAut.conjNormal g (w : H) : H) ∈ Subgroup.center H := by
      change (MulAut.conjNormal g (w : H) : H) ∈ Set.center H
      rw [MulEquivClass.apply_mem_center_iff]
      exact w.2
    have hcomm_all : ∀ g : S4, zS * (g * zS * g⁻¹) = (g * zS * g⁻¹) * zS := by
      intro g
      have hcommH : (w : H) * (MulAut.conjNormal g (w : H) : H) =
          (MulAut.conjNormal g (w : H) : H) * (w : H) :=
        (Subgroup.mem_center_iff.mp (hy_center g)) (w : H)
      have hcommS := congrArg (fun t : H => (t : S4)) hcommH
      simpa [zS, MulAut.conjNormal_apply] using hcommS
    have hzD : zS = d1 ∨ zS = d2 ∨ zS = d3 :=
      double_transposition_of_commutes_with_conjugates zS hzS_ne hcomm_all
    have hz_cycle : zS.cycleType = {2, 2} := by
      rcases hzD with h | h | h
      · rw [h]; exact d1_cycleType
      · rw [h]; exact d2_cycleType
      · rw [h]; exact d3_cycleType
    have hcentral_di (di : S4) (hdi_cycle : di.cycleType = {2, 2}) :
        ∀ h : H, (h : S4) * di = di * (h : S4) := by
      intro h
      have hconj : IsConj zS di := by
        rw [Equiv.Perm.isConj_iff_cycleType_eq, hz_cycle, hdi_cycle]
      rw [isConj_iff] at hconj
      obtain ⟨g, hg⟩ := hconj
      have hyc := hy_center g
      have hcy := (Subgroup.mem_center_iff.mp hyc) h
      have hcyS := congrArg (fun t : H => (t : S4)) hcy
      have hyval : ((MulAut.conjNormal g (w : H) : H) : S4) = di := by
        rw [MulAut.conjNormal_apply]
        exact hg
      simpa [hyval] using hcyS
    have hd1 := hcentral_di d1 d1_cycleType
    have hd2 := hcentral_di d2 d2_cycleType
    have hd3 := hcentral_di d3 d3_cycleType
    intro x hx
    have hx1 : x * d1 = d1 * x := hd1 ⟨x, hx⟩
    have hx2 : x * d2 = d2 * x := hd2 ⟨x, hx⟩
    have hx3 : x * d3 = d3 * x := hd3 ⟨x, hx⟩
    have hxc := centralizer_double_transpositions x hx1 hx2 hx3
    rcases hxc with h | h | h | h
    · subst x; exact Subgroup.one_mem VS4
    · subst x; exact d1_mem_VS4
    · subst x; exact d2_mem_VS4
    · subst x; exact d3_mem_VS4

theorem main :
    A4 < (⊤ : Subgroup S4) ∧
    V4 < (⊤ : Subgroup A4) ∧
    V4 ≠ ⊥ ∧
    Nat.card (S4 ⧸ A4) = 2 ∧
    Nat.card (A4 ⧸ V4) = 3 ∧
    Nat.card V4 = 4 ∧
    FixedOnQuot A4 tauS ∧
    FixedOnQuot V4 tauA ∧
    ¬ FixedOnSubgroup V4 tauA ∧
    ((tauA : A4) ∈ V4 → FixedOnSubgroup V4 tauA) ∧
    (∃ a b c : V4,
      a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ v : V4, v = 1 ∨ v = a ∨ v = b ∨ v = c) ∧
      MulAut.conjNormal tauA a = b ∧
      MulAut.conjNormal tauA b = c ∧
      MulAut.conjNormal tauA c = a) ∧
    (∀ (G : Type) [Group G], Nat.card G = 2 → Subsingleton (MulAut G)) ∧
    IsMulCommutative (A4 ⧸ V4) ∧
    ((tauA : A4) : A4 ⧸ V4) ≠ 1 ∧
    Group.IsNilpotent VS4 ∧
    VS4.Normal ∧
    (∀ H : Subgroup S4, H.Normal → Group.IsNilpotent H → H ≤ VS4) ∧
    tauS ∉ VS4 ∧
    (∀ H : Subgroup S4, H.Normal → Group.IsNilpotent H → tauS ∉ H) := by
  refine ⟨A4_lt_top, V4_lt_top, V4_ne_bot,
    card_quot_S4_A4, card_quot_A4_V4, card_V4,
    fixed_top_quot, fixed_middle_quot, not_fixed_on_V4,
    mem_V4_implies_fixed_on_V4, moves_three, ?_, quot_A4_V4_comm,
    tau_coset_ne_one, VS4_nilpotent, VS4_normal, ?_,
    tauS_not_mem_VS4, ?_⟩
  · intro G _ hG
    exact subsingleton_mulAut_of_card_two hG
  · intro H hHn hHnil
    haveI : H.Normal := hHn
    haveI : Group.IsNilpotent H := hHnil
    exact normal_nilpotent_le_VS4 H
  · intro H hHn hHnil hmem
    haveI : H.Normal := hHn
    haveI : Group.IsNilpotent H := hHnil
    exact tauS_not_mem_VS4 (normal_nilpotent_le_VS4 H hmem)

end Arche.Lessons.EasyPieces.LayersOfS4
