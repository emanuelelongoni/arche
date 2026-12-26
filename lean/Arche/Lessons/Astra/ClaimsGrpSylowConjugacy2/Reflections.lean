import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
import Arche.Lessons.Cosets.CentreAndCentralisers

namespace Arche.Lessons.Astra.ClaimsGrpSylowConjugacy2.Reflections

open EuclideanGeometry DihedralGroup
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
open Arche.Lessons.Cosets.CentreAndCentralisers
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem conjugateReflection (s : AffineSubspace ℝ Plane) [Nonempty s]
    (g : Plane ≃ᵢ Plane) (x : Plane) :
    g (reflection s (g.symm x)) = reflection (s.map g.toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap) x := by
  have h := reflection_map s g.toRealAffineIsometryEquiv.toAffineIsometry (g.symm x)
  rw [AffineIsometryEquiv.coe_toAffineIsometry,IsometryEquiv.coeFn_toRealAffineIsometryEquiv,g.apply_symm_apply] at h
  exact h.symm

theorem twiceOdd {G : Type*} [Group G] {m : ℕ} (hg : Nat.card G = 2*m) (hm : Odd m) :
    (∀ s t : G, orderOf s = 2 → orderOf t = 2 → IsConj s t) ∧
    {g : G | orderOf g = 2}.ncard ∣ m ∧
    (∀ n : ℕ, Odd n → ∀ i : ZMod n, ∀ u : DihedralGroup n,
      Commute (sr i) u ↔ u = 1 ∨ u = sr i) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hg]; have := hm.pos; omega)
  have card (P : Sylow 2 G) : Nat.card P = 2 := by
    have nd : ¬ 2 ∣ m := fun h => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h)
    simpa using sylowCard (n := 1) (by simpa using hg : Nat.card G = 2^1*m) nd P
  refine ⟨?_,?_,?_⟩
  · intro s t hs ht
    obtain ⟨P,hP⟩ := memSome (p := 2) (k := 1) (g := s) (by simpa using hs)
    obtain ⟨Q,hQ⟩ := memSome (p := 2) (k := 1) (g := t) (by simpa using ht)
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G P Q
    have ha : g*s*g⁻¹ ∈ g • P := ⟨s,hP,rfl⟩
    obtain ⟨_,_,only⟩ := (Nat.card_eq_two_iff' (1 : ↥(g • P : Sylow 2 G))).mp (card (g • P))
    have hn : s ≠ 1 := by intro e; rw [e,orderOf_one] at hs; contradiction
    have hn' : t ≠ 1 := by intro e; rw [e,orderOf_one] at ht; contradiction
    have e := (only ⟨_,ha⟩ fun h => hn (conj_eq_one_iff.mp (congrArg Subtype.val h))).trans
      (only ⟨_,hQ⟩ fun h => hn' (congrArg Subtype.val h)).symm
    exact isConj_iff.mpr ⟨g,congrArg Subtype.val e⟩
  · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
    have h := P.toSubgroup.index_mul_card
    rw [hg, show Nat.card P.toSubgroup = 2 from card P] at h
    rw [elementsOfOrder card,show 2-1=1 by decide,mul_one]
    exact P.card_dvd_index.trans (dvd_of_eq (by omega))
  · intro n odd i u
    have he : (Subgroup.centralizer ({sr i} : Set (DihedralGroup n)) : Set (DihedralGroup n)) =
        {1, sr i} := by
      have h := centreExercise16OddReflectionCentraliser odd (-i)
      change (Subgroup.centralizer ({sr (- -i)} : Set (DihedralGroup n)) : Set (DihedralGroup n)) =
        {1, sr (- -i)} at h
      rwa [neg_neg] at h
    have e := Set.ext_iff.mp he u
    rw [commute_iff_eq,eq_comm]
    simpa only [SetLike.mem_coe,Subgroup.mem_centralizer_singleton_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff,commute_iff_eq] using e

-- ZMod 0 is definitionally ℤ.
abbrev D := DihedralGroup 0

def act : D → ZMod 0 → ZMod 0
  | r j, x => x + (j : ZMod 0)
  | sr j, x => -(j : ZMod 0) - x

abbrev mirror (c : ZMod 0) : D := sr (-c)

def H (c : ZMod 0) : Subgroup D where
  carrier := {u | u = 1 ∨ u = mirror c}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp [mirror,sr_mul_self]
  inv_mem' := by rintro _ (rfl|rfl) <;> simp [mirror]

lemma shiftInfinite (j : ZMod 0) (hj : j ≠ 0) : orderOf (r j : D) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro k hk
  rw [r_pow,one_def]
  exact fun h => (mul_ne_zero (show (j:ℤ) ≠ 0 from hj) (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)) (r.inj h)

lemma distinctProduct (c d : ZMod 0) (ne : c ≠ d) : orderOf (mirror c * mirror d) = 0 := by
  rw [mirror,mirror,sr_mul_sr]
  exact shiftInfinite (-d - -c) (sub_ne_zero.mpr (mt neg_inj.mp (Ne.symm ne)))

def PowerTwo (K : Subgroup D) := ∀ x ∈ K, ∃ j : ℕ, orderOf x = 2^j

lemma largest (c : ZMod 0) (K : Subgroup D) (le : H c ≤ K) (h : PowerTwo K) : K = H c := by
  apply le_antisymm _ le
  rintro (j|j) hj
  · by_cases hz : (j : ZMod 0) = 0
    · exact Or.inl (congrArg r hz)
    obtain ⟨n,hn⟩ := h _ hj
    exact ((pow_ne_zero n (by decide : (2:ℕ) ≠ 0)) (hn.symm.trans (shiftInfinite j hz))).elim
  · have e : sr j = mirror (-(j:ZMod 0)) := by unfold mirror; rw [neg_neg]
    by_cases hz : c = -(j:ZMod 0)
    · exact Or.inr (hz.symm ▸ e)
    obtain ⟨n,hn⟩ := h _ (K.mul_mem (le (show mirror c ∈ H c from Or.inr rfl)) hj)
    rw [e,distinctProduct _ _ hz] at hn
    exact ((pow_ne_zero n (by decide : (2:ℕ) ≠ 0)) hn.symm).elim

lemma conjPair (c d : ZMod 0) (g : D) :
    (H c).map (MulAut.conj g).toMonoidHom = H d ↔ g * mirror c * g⁻¹ = mirror d := by
  constructor
  · intro h
    have e : g * mirror c * g⁻¹ ∈ H d := h ▸
      (show g * mirror c * g⁻¹ ∈ (H c).map (MulAut.conj g).toMonoidHom from
        ⟨mirror c, Or.inr rfl,rfl⟩)
    exact (show _ ∨ _ from e).resolve_left fun a => by
      have b := conj_eq_one_iff.mp a
      simp [mirror,← r_zero] at b
  · intro h
    ext u
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases (show x = 1 ∨ x = mirror c from hx) with rfl|rfl
      · exact Or.inl (map_one _)
      · exact Or.inr h
    · intro hu
      rcases (show u = 1 ∨ u = mirror d from hu) with rfl|rfl
      · exact Subgroup.one_mem _
      · exact ⟨mirror c,Or.inr rfl,h⟩

theorem infiniteRow :
    Function.Injective act ∧
    (∀ g h x, act (g*h) x = act g (act h x)) ∧
    (∀ c x : ZMod 0, act (r c) x = x+c ∧ act (mirror c) x = c-x) ∧
    (∀ g : D, ∃ c : ZMod 0, g = r c ∨ g = mirror c) ∧
    (∀ c : ZMod 0, (∀ x : D, x ∈ H c ↔ x = 1 ∨ x = mirror c) ∧ PowerTwo (H c) ∧
      ∀ K : Subgroup D, H c ≤ K → PowerTwo K → K = H c) ∧
    (∀ c d : ZMod 0, (∃ g : D, (H c).map (MulAut.conj g).toMonoidHom = H d) ↔ Even (c-d)) ∧
    (∀ c d : ZMod 0, c ≠ d → orderOf (mirror c * mirror d) = 0) := by
  refine ⟨?_,?_,?_,?_,?_,?_,distinctProduct⟩
  · rintro (i|i) (j|j) e <;> have a := congrFun e 0 <;> have b := congrFun e 1 <;>
      simp [act] at a b
    · exact congrArg r a
    · have e : (2 : ZMod 0) = 0 := by linear_combination b - a
      exact (show (2:ℤ) ≠ 0 by decide) e |>.elim
    · have e : (2 : ZMod 0) = 0 := by linear_combination a - b
      exact (show (2:ℤ) ≠ 0 by decide) e |>.elim
    · exact congrArg sr a
  · rintro (i|i) (j|j) x <;> simp only [act,r_mul_r,sr_mul_r,sr_mul_sr,r_mul_sr] <;> ring
  · intro c x
    exact ⟨rfl,by change - -c - x = c - x; rw [neg_neg]⟩
  · rintro (i|i)
    · exact ⟨i,Or.inl rfl⟩
    · exact ⟨-i,Or.inr (by simp [mirror])⟩
  · intro c
    refine ⟨fun _ => Iff.rfl,?_,largest c⟩
    intro x hx
    rcases (show x = 1 ∨ x = mirror c from hx) with rfl|rfl
    · exact ⟨0,orderOf_one⟩
    · exact ⟨1,by simp [mirror]⟩
  · simp_rw [conjPair]
    intro c d
    constructor
    · rintro ⟨(i|i),h⟩
      · rw [mirror,mirror,inv_r,r_mul_sr,sr_mul_r,sr.injEq] at h
        exact ⟨-i,by linear_combination -h⟩
      · rw [mirror,mirror,inv_sr,sr_mul_sr,r_mul_sr,sr.injEq] at h
        exact ⟨c+i,by linear_combination -h⟩
    · rintro ⟨k,hk⟩
      refine ⟨r (-k),?_⟩
      rw [mirror,mirror,inv_r,r_mul_sr,sr_mul_r,sr.injEq]
      linear_combination -hk

end
end Arche.Lessons.Astra.ClaimsGrpSylowConjugacy2.Reflections
