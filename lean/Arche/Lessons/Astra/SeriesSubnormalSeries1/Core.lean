import Mathlib

namespace Arche.Lessons.Astra.SeriesSubnormalSeries1.Core

open Subgroup
variable {G : Type*} [Group G] [Finite G] (π : Set ℕ)

def Supported (H : Subgroup G) : Prop := ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p ∈ π

omit [Finite G] in
/-- The order of a product of normal subgroups divides the product of their orders. -/
lemma join {H K : Subgroup G} [K.Normal] (a : Supported π H) (b : Supported π K) :
    Supported π (H ⊔ K) := by
  have d : Nat.card (H ⊔ K : Subgroup G) ∣ Nat.card H * Nat.card K := by
    rw [← K.relIndex_mul_card (H ⊔ K), relIndex_sup_right,inf_eq_left.mpr le_sup_right]
    exact Nat.mul_dvd_mul (K.relIndex_dvd_card H) dvd_rfl
  intro p hp h
  exact (hp.dvd_mul.mp (h.trans d)).elim (a p hp) (b p hp)

def Largest (O : Subgroup G) : Prop :=
  ∀ M : Subgroup G, M.Normal → Supported π M → M ≤ O

/-- A maximal normal π-subgroup contains every other one by taking their product. -/
theorem largest : ∃ O : Subgroup G, O.Normal ∧ Supported π O ∧ Largest π O ∧ O.Characteristic := by
  let S := {M : Subgroup G | M.Normal ∧ Supported π M}
  have e : S.Nonempty := by
    refine ⟨⊥,inferInstance,?_⟩
    intro p hp h
    rw [card_bot] at h
    exact (hp.not_dvd_one h).elim
  obtain ⟨O,⟨hn,hs⟩,max⟩ := S.toFinite.exists_maximal e
  have big : Largest π O := by
    intro M hM hπ
    exact le_sup_left.trans (max (show M ⊔ O ∈ S from
      ⟨inferInstance,join π hπ hs⟩) le_sup_right)
  refine ⟨O,hn,hs,big,characteristic_iff_map_le.mpr ?_⟩
  intro φ
  apply big _ (hn.map _ φ.surjective)
  intro p hp h
  rw [card_map_of_injective φ.injective] at h
  exact hs p hp h

/-- Induct on the length of a witnessing subnormal chain, restricting its
initial segment to the last normal subgroup at each step. -/
lemma climb (n : ℕ) (f : ℕ → Subgroup G) (mono : Monotone f)
    (step : ∀ i, ((f i).subgroupOf (f (i+1))).Normal) (last : f n = ⊤)
    (support : Supported π (f 0)) {O : Subgroup G} (big : Largest π O) :
    f 0 ≤ O := by
  induction n generalizing G with
  | zero =>
    apply big _ _ support
    rw [last]
    infer_instance
  | succ n ih =>
    let K := f n
    have kn : K.Normal := by
      have h := (normal_subgroupOf_iff_le_normalizer (mono (Nat.le_succ n))).mp (step n)
      rw [last,top_le_iff] at h
      exact normalizer_eq_top_iff.mp h
    let g (i : ℕ) := (f i).subgroupOf K
    have step' (i : ℕ) : ((g i).subgroupOf (g (i+1))).Normal := by
      constructor
      intro a ha b
      exact (step i).conj_mem (⟨a.val.val,a.property⟩ : f (i+1)) ha
        (⟨b.val.val,b.property⟩ : f (i+1))
    have h0 : f 0 ≤ K := mono (Nat.zero_le n)
    have support' : Supported π (g 0) := by
      intro p hp h
      have c : Nat.card (g 0) = Nat.card (f 0) :=
        Nat.card_congr (subgroupOfEquivOfLe h0).toEquiv
      exact support p hp (c ▸ h)
    obtain ⟨L,_,hs,hl,hch⟩ := largest (G := K) π
    have hle : g 0 ≤ L := ih g (fun _ _ h => subgroupOf_mono _ (mono h)) step'
      (subgroupOf_self _) support' hl
    have hl' : L.map K.subtype ≤ O := by
      apply big _ (by infer_instance)
      intro p hp h
      rw [card_map_of_injective K.subtype_injective] at h
      exact hs p hp h
    intro x hx
    exact hl' ⟨⟨x,h0 hx⟩,hle hx,rfl⟩

theorem characteristic {H : Subgroup G} (sn : H.IsSubnormal)
    (cop : (Nat.card H).Coprime H.index) : H.Characteristic ∧ H.Normal := by
  let primes := {p : ℕ | p ∣ Nat.card H}
  obtain ⟨O,hn,hs,big,hc⟩ := largest (G := G) primes
  obtain ⟨n,f,hf,step,first,last⟩ := IsSubnormal.isSubnormal_iff.mp sn
  have le : H ≤ O := by
    have supp : Supported primes H := fun _ _ h => h
    rw [← first] at supp ⊢
    exact climb primes n f hf step last supp big
  have d : Nat.card O ∣ Nat.card H := by
    have c : (Nat.card O).Coprime H.index :=
      Nat.coprime_of_dvd fun p hp h i =>
        hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd (show p ∣ Nat.card H from hs p hp h) i)
    apply c.dvd_of_dvd_mul_right
    rw [card_mul_index]
    exact O.card_subgroup_dvd_card
  have eq := eq_of_le_of_card_ge le (Nat.le_of_dvd Nat.card_pos d)
  rw [eq]
  exact ⟨hc,hn⟩

theorem certificate :
    (∀ H : Subgroup G, H.IsSubnormal → (Nat.card H).Coprime H.index →
      H.Characteristic ∧ H.Normal) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], ∀ P : Sylow p G,
      P.toSubgroup.IsSubnormal → P.toSubgroup.Normal) :=
  ⟨fun _ sn cop => characteristic sn cop,
    fun _ _ P sn => (characteristic sn P.card_coprime_index).2⟩

end Arche.Lessons.Astra.SeriesSubnormalSeries1.Core
