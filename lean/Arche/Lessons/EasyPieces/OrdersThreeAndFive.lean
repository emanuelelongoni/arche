import Mathlib

/-! Certificate of `grp.zoo.eg-a5-generated-by-orders-three-and-five`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/
set_option maxRecDepth 30000
open Equiv Equiv.Perm
namespace Arche.Lessons.EasyPieces.OrdersThreeAndFive

abbrev A4 := alternatingGroup (Fin 4)

lemma card_A5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup]
  norm_num

lemma eq_top_of_index_le_four (H : Subgroup (alternatingGroup (Fin 5))) (h : H.index ≤ 4) : H = ⊤ := by
  by_contra hne
  have hsimple := alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin 5) (by norm_num)
    (N := H.normalCore)
  have hbound : H.normalCore.index ≤ Nat.factorial H.index :=
    Subgroup.index_normalCore_le_factorial_index H
  rcases hsimple with hbot | htop
  · rw [hbot, Subgroup.index_bot, card_A5] at hbound
    interval_cases H.index <;> norm_num at hbound
  · have hle : (⊤ : Subgroup (alternatingGroup (Fin 5))) ≤ H := by
      simpa [htop] using (Subgroup.normalCore_le H)
    exact hne (eq_top_iff.mpr hle)

lemma general_pair (u v : alternatingGroup (Fin 5)) (hu : orderOf u = 3) (hv : orderOf v = 5) :
    Subgroup.closure ({u, v} : Set (alternatingGroup (Fin 5))) = ⊤ := by
  let H : Subgroup (alternatingGroup (Fin 5)) := Subgroup.closure ({u, v} : Set _)
  have hui : u ∈ H := Subgroup.subset_closure (by simp)
  have hvi : v ∈ H := Subgroup.subset_closure (by simp)
  have h3 : 3 ∣ Nat.card H := by
    simpa [hu] using Subgroup.orderOf_dvd_natCard H hui
  have h5 : 5 ∣ Nat.card H := by
    simpa [hv] using Subgroup.orderOf_dvd_natCard H hvi
  have h15 : 15 ∣ Nat.card H := by
    simpa using (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
  have hmul : Nat.card H * H.index = 60 := by
    rw [Subgroup.card_mul_index, card_A5]
  have hnpos : 0 < Nat.card H := by
    by_contra hzero
    have h0 : Nat.card H = 0 := by omega
    rw [h0, zero_mul] at hmul
    omega
  have h15le : 15 ≤ Nat.card H := Nat.le_of_dvd hnpos h15
  have hle : 15 * H.index ≤ Nat.card H * H.index :=
    Nat.mul_le_mul_right H.index h15le
  have hidx : H.index ≤ 4 := by omega
  have htop : H = ⊤ := eq_top_of_index_le_four H hidx
  simpa [H] using htop

def u3 : alternatingGroup (Fin 5) :=
  ⟨c[0,1,2], by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def u3b : alternatingGroup (Fin 5) :=
  ⟨c[2,3,4], by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def u5 : alternatingGroup (Fin 5) :=
  ⟨c[0,1,2,3,4], by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def s5 : alternatingGroup (Fin 5) :=
  ⟨c[1,4] * c[2,3], by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def a5 : alternatingGroup (Fin 5) :=
  ⟨c[0,1,2], by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def b5 : alternatingGroup (Fin 5) :=
  ⟨c[1,2,3], by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

lemma u3_order : orderOf u3 = 3 := by
  rw [← Subgroup.orderOf_coe]
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply orderOf_eq_prime (p := 3)
  · decide
  · decide

lemma u3b_order : orderOf u3b = 3 := by
  rw [← Subgroup.orderOf_coe]
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply orderOf_eq_prime (p := 3)
  · decide
  · decide

lemma u5_order : orderOf u5 = 5 := by
  rw [← Subgroup.orderOf_coe]
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply orderOf_eq_prime (p := 5)
  · decide
  · decide

lemma u3_mul_u3b : u3 * u3b = u5 := by
  apply Subtype.ext
  decide

lemma explicit_pair_gen :
    Subgroup.closure ({u3, u3b} : Set (alternatingGroup (Fin 5))) = ⊤ := by
  have hprod_order : orderOf (u3 * u3b) = 5 := by
    rw [u3_mul_u3b]
    exact u5_order
  have hgen : Subgroup.closure ({u3, u3 * u3b} : Set (alternatingGroup (Fin 5))) = ⊤ :=
    general_pair u3 (u3 * u3b) u3_order hprod_order
  let H : Subgroup (alternatingGroup (Fin 5)) :=
    Subgroup.closure ({u3, u3b} : Set (alternatingGroup (Fin 5)))
  have hu : u3 ∈ H := Subgroup.subset_closure (by simp)
  have hb : u3b ∈ H := Subgroup.subset_closure (by simp)
  have hsubset : ({u3, u3 * u3b} : Set (alternatingGroup (Fin 5))) ⊆ H := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact H.mul_mem hu hb
  have hle : Subgroup.closure ({u3, u3 * u3b} : Set (alternatingGroup (Fin 5))) ≤ H := by
    rw [Subgroup.closure_le]
    exact hsubset
  rw [hgen] at hle
  exact top_le_iff.mp hle

-- The dihedral pair.

def phiD : DihedralGroup 5 →* alternatingGroup (Fin 5) where
  toFun
    | DihedralGroup.r i => u5 ^ i.val
    | DihedralGroup.sr i => u5 ^ (-i).val * s5
  map_one' := by rfl
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] <;>
      fin_cases i <;> fin_cases j <;> decide

lemma phiD_injective : Function.Injective phiD := by
  rw [injective_iff_map_eq_one]
  intro x hx
  rcases x with i | i <;> fin_cases i <;>
    dsimp [phiD] at hx ⊢ <;>
    first
    | rfl
    | exact absurd hx (by decide)

lemma d5_range_eq :
    phiD.range = Subgroup.closure ({u5, s5} : Set (alternatingGroup (Fin 5))) := by
  let H : Subgroup (alternatingGroup (Fin 5)) :=
    Subgroup.closure ({u5, s5} : Set (alternatingGroup (Fin 5)))
  have hp : u5 ∈ H := Subgroup.subset_closure (by simp)
  have hs : s5 ∈ H := Subgroup.subset_closure (by simp)
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    rcases y with i | i
    · dsimp [phiD]
      exact H.pow_mem hp i.val
    · dsimp [phiD]
      exact H.mul_mem (H.pow_mem hp (-i).val) hs
  · rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · apply MonoidHom.mem_range.mpr
      refine ⟨DihedralGroup.r 1, ?_⟩
      change u5 ^ ((1 : ZMod 5).val) = u5
      rw [ZMod.val_one_eq_one_mod]
      norm_num
    · apply MonoidHom.mem_range.mpr
      refine ⟨DihedralGroup.sr 0, ?_⟩
      change u5 ^ (-(0 : ZMod 5)).val * s5 = s5
      norm_num

lemma d5_card :
    Nat.card (Subgroup.closure ({u5, s5} : Set (alternatingGroup (Fin 5)))) = 10 := by
  let e : DihedralGroup 5 ≃* phiD.range :=
    MulEquiv.ofBijective phiD.rangeRestrict (by
      constructor
      · intro a b hab
        apply phiD_injective
        exact congrArg Subtype.val hab
      · intro x
        obtain ⟨y, hy⟩ := MonoidHom.mem_range.mp x.2
        exact ⟨y, Subtype.ext hy⟩)
  have hcard_range : Nat.card phiD.range = Nat.card (DihedralGroup 5) :=
    (Nat.card_congr e.toEquiv).symm
  calc
    Nat.card (Subgroup.closure ({u5, s5} : Set (alternatingGroup (Fin 5))))
        = Nat.card phiD.range := by rw [d5_range_eq]
    _ = Nat.card (DihedralGroup 5) := hcard_range
    _ = 10 := DihedralGroup.nat_card

lemma d5_iso :
    Nonempty (DihedralGroup 5 ≃*
      Subgroup.closure ({u5, s5} : Set (alternatingGroup (Fin 5)))) := by
  classical
  let e : DihedralGroup 5 ≃* phiD.range :=
    MulEquiv.ofBijective phiD.rangeRestrict (by
      constructor
      · intro a b hab
        apply phiD_injective
        exact congrArg Subtype.val hab
      · intro x
        obtain ⟨y, hy⟩ := MonoidHom.mem_range.mp x.2
        exact ⟨y, Subtype.ext hy⟩)
  exact ⟨e.trans (MulEquiv.subgroupCongr d5_range_eq)⟩

lemma d5_ne_top :
    Subgroup.closure ({u5, s5} : Set (alternatingGroup (Fin 5))) ≠ ⊤ := by
  intro h
  let H : Subgroup (alternatingGroup (Fin 5)) :=
    Subgroup.closure ({u5, s5} : Set (alternatingGroup (Fin 5)))
  have hcardeq : Nat.card H = Nat.card (alternatingGroup (Fin 5)) :=
    (Subgroup.card_eq_iff_eq_top H).mpr (by simpa [H] using h)
  have hcardH : Nat.card H = 10 := by simpa [H] using d5_card
  rw [hcardH, card_A5] at hcardeq
  norm_num at hcardeq

-- The A_4 pair.

def a4 : A4 := ⟨c[0,1,2], by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def b4 : A4 := ⟨c[1,2,3], by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def d1 : A4 := a4 * b4
def d2 : A4 := a4 * d1 * a4⁻¹
def d3 : A4 := a4 ^ 2 * d1 * (a4 ^ 2)⁻¹

lemma a4_b4_generate_top :
    Subgroup.closure ({a4, b4} : Set A4) = ⊤ := by
  classical
  let L : Subgroup A4 := Subgroup.closure ({a4, b4} : Set A4)
  let K : Subgroup A4 := alternatingGroup.kleinFour (α := Fin 4)
  have haL : a4 ∈ L := Subgroup.subset_closure (by simp)
  have hbL : b4 ∈ L := Subgroup.subset_closure (by simp)
  have hd1L : d1 ∈ L := L.mul_mem haL hbL
  have hd2L : d2 ∈ L := L.mul_mem (L.mul_mem haL hd1L) (L.inv_mem haL)
  have hd3L : d3 ∈ L := L.mul_mem (L.mul_mem (L.pow_mem haL 2) hd1L) (L.inv_mem (L.pow_mem haL 2))
  have hd1K : d1 ∈ K := by
    apply Subgroup.subset_closure
    change (d1 : Perm (Fin 4)).cycleType = {2, 2}
    decide
  have hd2K : d2 ∈ K := by
    apply Subgroup.subset_closure
    change (d2 : Perm (Fin 4)).cycleType = {2, 2}
    decide
  have hd3K : d3 ∈ K := by
    apply Subgroup.subset_closure
    change (d3 : Perm (Fin 4)).cycleType = {2, 2}
    decide
  have h1K : (1 : A4) ∈ K := K.one_mem
  let S : Set A4 := (({1, d1, d2, d3} : Finset A4) : Set A4)
  have hSK : S ⊆ K := by
    intro x hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [h1K, hd1K, hd2K, hd3K]
  have hScard : Nat.card S = 4 := by
    rw [Nat.card_coe_set_eq]
    dsimp [S]
    rw [Set.ncard_coe_finset]
    decide
  have hKcard : Nat.card K = 4 := by
    simpa using alternatingGroup.kleinFour_card_of_card_eq_four (α := Fin 4) (by norm_num)
  have hS_eq_K : S = (K : Set A4) := by
    apply Set.eq_of_subset_of_card_le hSK
    simpa [Nat.card_eq_fintype_card] using (le_of_eq (hKcard.trans hScard.symm))
  have hKL : K ≤ L := by
    intro x hx
    have hxS : x ∈ S := by
      rw [hS_eq_K]
      exact hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hxS
    rcases hxS with rfl | rfl | rfl | rfl
    exacts [L.one_mem, hd1L, hd2L, hd3L]
  have haK : a4 ∉ K := by
    intro ha
    have haS : a4 ∈ S := by
      rw [hS_eq_K]
      exact ha
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at haS
    rcases haS with h | h | h | h
    · exact (by decide : a4 ≠ 1) h
    · exact (by decide : a4 ≠ d1) h
    · exact (by decide : a4 ≠ d2) h
    · exact (by decide : a4 ≠ d3) h
  have hKindex : K.index = 3 := by
    rw [Subgroup.index_eq_card_div]
    have hA4card : Nat.card A4 = 12 := by
      simpa using alternatingGroup.card_of_card_eq_four (α := Fin 4) (by norm_num)
    rw [hA4card, hKcard]
  have hmul : K.relIndex L * L.index = 3 := by
    simpa [hKindex] using (Subgroup.relIndex_mul_index (H := K) (K := L) hKL)
  have hri_ne_one : K.relIndex L ≠ 1 := by
    intro hri
    have hLK : L ≤ K := (Subgroup.relIndex_eq_one).mp hri
    exact haK (hLK haL)
  have hdiv : K.relIndex L ∣ 3 := ⟨L.index, hmul.symm⟩
  have hri_eq_three : K.relIndex L = 3 := by
    have hcases := (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdiv
    rcases hcases with h1 | h3
    · exact absurd h1 hri_ne_one
    · exact h3
  have hLindex : L.index = 1 := by
    rw [hri_eq_three] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) (by simpa using hmul)
  exact (Subgroup.index_eq_one).mp hLindex

def s4 : Finset (Fin 5) := {0, 1, 2, 3}

def e4 : Fin 4 ≃ (s4 : Type) where
  toFun i := ⟨⟨i.val, by fin_cases i <;> decide⟩, by
    fin_cases i <;> simp [s4]⟩
  invFun x := ⟨x.1.val, by
    have hx := x.2
    simp [s4] at hx
    omega⟩
  left_inv i := by ext; rfl
  right_inv x := by
    apply Subtype.ext
    apply Fin.ext
    rfl

def ψ : A4 →* alternatingGroup (Fin 5) :=
  (alternatingGroup.ofSubtype s4).comp
    ((Equiv.altCongrHom e4) : A4 →* alternatingGroup (s4 : Type))

lemma ψ_coe (a : A4) : (ψ a : Perm (Fin 5)) =
    Perm.ofSubtype ((Equiv.altCongrHom e4 a : alternatingGroup (s4 : Type)) : Perm (s4 : Type)) := by
  rw [ψ, MonoidHom.comp_apply, alternatingGroup.coe_ofSubtype]
  rfl

lemma ψ_apply_of_mem (a : A4) {x : Fin 5} (hx : x ∈ s4) :
    (ψ a : Perm (Fin 5)) x = ↑(e4 ((a : Perm (Fin 4)) (e4.symm ⟨x, hx⟩))) := by
  rw [ψ_coe]
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
  rw [Equiv.altCongrHom_apply_coe]
  rw [Equiv.permCongr_apply]

lemma ψ_apply_of_not_mem (a : A4) {x : Fin 5} (hx : x ∉ s4) :
    (ψ a : Perm (Fin 5)) x = x := by
  rw [ψ_coe]
  exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

lemma ψ_a4 : ψ a4 = a5 := by
  apply Subtype.ext
  ext x
  fin_cases x
  · rw [ψ_apply_of_mem a4 (by simp [s4])]; rfl
  · rw [ψ_apply_of_mem a4 (by simp [s4])]; rfl
  · rw [ψ_apply_of_mem a4 (by simp [s4])]; rfl
  · rw [ψ_apply_of_mem a4 (by simp [s4])]; rfl
  · rw [ψ_apply_of_not_mem a4 (by simp [s4])]; rfl

lemma ψ_b4 : ψ b4 = b5 := by
  apply Subtype.ext
  ext x
  fin_cases x
  · rw [ψ_apply_of_mem b4 (by simp [s4])]; rfl
  · rw [ψ_apply_of_mem b4 (by simp [s4])]; rfl
  · rw [ψ_apply_of_mem b4 (by simp [s4])]; rfl
  · rw [ψ_apply_of_mem b4 (by simp [s4])]; rfl
  · rw [ψ_apply_of_not_mem b4 (by simp [s4])]; rfl

lemma ψ_injective : Function.Injective ψ := by
  intro x y h
  have h1 : (alternatingGroup.ofSubtype s4) ((Equiv.altCongrHom e4) x) =
      (alternatingGroup.ofSubtype s4) ((Equiv.altCongrHom e4) y) := by
    simpa [ψ, MonoidHom.comp_apply] using h
  have h2 := (alternatingGroup.ofSubtype_injective (s := s4)) h1
  exact (Equiv.altCongrHom e4).injective h2

lemma a5_b5_closure_eq_range :
    Subgroup.closure ({a5, b5} : Set (alternatingGroup (Fin 5))) = ψ.range := by
  have hset : ψ '' ({a4, b4} : Set A4) = ({a5, b5} : Set (alternatingGroup (Fin 5))) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl
      · exact Or.inl ψ_a4
      · exact Or.inr ψ_b4
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨a4, by simp, ψ_a4⟩
      · exact ⟨b4, by simp, ψ_b4⟩
  calc
    Subgroup.closure ({a5, b5} : Set (alternatingGroup (Fin 5)))
        = Subgroup.closure (ψ '' ({a4, b4} : Set A4)) := by rw [hset]
    _ = (Subgroup.closure ({a4, b4} : Set A4)).map ψ := by rw [MonoidHom.map_closure]
    _ = (⊤ : Subgroup A4).map ψ := by rw [a4_b4_generate_top]
    _ = ψ.range := Subgroup.map_top ψ

lemma a5_b5_card :
    Nat.card (Subgroup.closure ({a5, b5} : Set (alternatingGroup (Fin 5)))) = 12 := by
  classical
  let e : A4 ≃* ψ.range :=
    MulEquiv.ofBijective ψ.rangeRestrict (by
      constructor
      · intro x y hxy
        apply ψ_injective
        exact congrArg Subtype.val hxy
      · intro x
        obtain ⟨y, hy⟩ := MonoidHom.mem_range.mp x.2
        exact ⟨y, Subtype.ext hy⟩)
  have hcard_range : Nat.card ψ.range = Nat.card A4 :=
    (Nat.card_congr e.toEquiv).symm
  have hA4card : Nat.card A4 = 12 := by
    simpa using alternatingGroup.card_of_card_eq_four (α := Fin 4) (by norm_num)
  rw [a5_b5_closure_eq_range, hcard_range, hA4card]

lemma a5_b5_iso :
    Nonempty (A4 ≃*
      Subgroup.closure ({a5, b5} : Set (alternatingGroup (Fin 5)))) := by
  classical
  let e : A4 ≃* ψ.range :=
    MulEquiv.ofBijective ψ.rangeRestrict (by
      constructor
      · intro x y hxy
        apply ψ_injective
        exact congrArg Subtype.val hxy
      · intro x
        obtain ⟨y, hy⟩ := MonoidHom.mem_range.mp x.2
        exact ⟨y, Subtype.ext hy⟩)
  exact ⟨e.trans (MulEquiv.subgroupCongr a5_b5_closure_eq_range.symm)⟩

lemma a5_b5_ne_top :
    Subgroup.closure ({a5, b5} : Set (alternatingGroup (Fin 5))) ≠ ⊤ := by
  intro h
  let H : Subgroup (alternatingGroup (Fin 5)) :=
    Subgroup.closure ({a5, b5} : Set (alternatingGroup (Fin 5)))
  have hcardeq : Nat.card H = Nat.card (alternatingGroup (Fin 5)) :=
    (Subgroup.card_eq_iff_eq_top H).mpr (by simpa [H] using h)
  have hcardH : Nat.card H = 12 := by simpa [H] using a5_b5_card
  rw [hcardH, card_A5] at hcardeq
  norm_num at hcardeq

lemma a5_order : orderOf a5 = 3 := by
  rw [← Subgroup.orderOf_coe]
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply orderOf_eq_prime (p := 3)
  · decide
  · decide

lemma b5_order : orderOf b5 = 3 := by
  rw [← Subgroup.orderOf_coe]
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply orderOf_eq_prime (p := 3)
  · decide
  · decide

lemma a5_b5_fix_four :
    ((a5 : Perm (Fin 5)) 4 = 4) ∧ ((b5 : Perm (Fin 5)) 4 = 4) ∧
      (∀ g ∈ Subgroup.closure ({a5, b5} : Set (alternatingGroup (Fin 5))),
        (g : Perm (Fin 5)) 4 = 4) := by
  constructor
  · decide
  constructor
  · decide
  intro g hg
  rw [a5_b5_closure_eq_range] at hg
  obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hg
  exact ψ_apply_of_not_mem x (by simp [s4])

theorem main :
    (∀ u v : alternatingGroup (Fin 5),
      orderOf u = 3 → orderOf v = 5 →
        Subgroup.closure ({u, v} : Set (alternatingGroup (Fin 5))) = ⊤) ∧
    ((c[0,1,2] : Perm (Fin 5)) * (c[2,3,4] : Perm (Fin 5)) = c[0,1,2,3,4]) ∧
    (orderOf u3 = 3 ∧ orderOf u3b = 3 ∧ orderOf u5 = 5 ∧ u3 * u3b = u5 ∧
      Subgroup.closure ({u3, u3b} : Set (alternatingGroup (Fin 5))) = ⊤ ∧
      u3 ∈ Subgroup.closure ({u3, u3b} : Set (alternatingGroup (Fin 5))) ∧
      (u3 * u3b) ∈ Subgroup.closure ({u3, u3b} : Set (alternatingGroup (Fin 5)))) ∧
    (orderOf u5 = 5 ∧
      Nat.card (Subgroup.closure ({u5, s5} : Set (alternatingGroup (Fin 5)))) = 10 ∧
      Subgroup.closure ({u5, s5} : Set (alternatingGroup (Fin 5))) ≠ ⊤ ∧
      Nonempty (DihedralGroup 5 ≃*
        Subgroup.closure ({u5, s5} : Set (alternatingGroup (Fin 5))))) ∧
    (orderOf a5 = 3 ∧ orderOf b5 = 3 ∧
      (a5 : Perm (Fin 5)) 4 = 4 ∧ (b5 : Perm (Fin 5)) 4 = 4 ∧
      Nat.card (Subgroup.closure ({a5, b5} : Set (alternatingGroup (Fin 5)))) = 12 ∧
      Subgroup.closure ({a5, b5} : Set (alternatingGroup (Fin 5))) ≠ ⊤ ∧
      (∀ g ∈ Subgroup.closure ({a5, b5} : Set (alternatingGroup (Fin 5))),
        (g : Perm (Fin 5)) 4 = 4) ∧
      Nonempty (A4 ≃*
        Subgroup.closure ({a5, b5} : Set (alternatingGroup (Fin 5))))) := by
  refine ⟨general_pair, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨u3_order, u3b_order, u5_order, u3_mul_u3b, explicit_pair_gen, ?_, ?_⟩
    · exact Subgroup.subset_closure (by simp)
    · exact (Subgroup.closure ({u3, u3b} : Set (alternatingGroup (Fin 5)))).mul_mem
        (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
  · refine ⟨u5_order, d5_card, d5_ne_top, d5_iso⟩
  · rcases a5_b5_fix_four with ⟨ha, hb, hall⟩
    exact ⟨a5_order, b5_order, ha, hb, a5_b5_card, a5_b5_ne_top, hall, a5_b5_iso⟩

end Arche.Lessons.EasyPieces.OrdersThreeAndFive
