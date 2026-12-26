import Arche.Lessons.GroupSeries.RemakDecompositionTools
import Arche.Lessons.Products.InternalDirectProduct

namespace Arche.Lessons.Astra.SeriesIndecomposableGroups1.Compose

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.RemakDecompositionTools
open Arche.Lessons.Products.InternalDirectProduct
open scoped Pointwise

variable {G : Type*} [Group G] {H K A B : Subgroup G}

lemma liftNormal (d : IsDirectProduct H K) (i : A ≤ H) (h : (A.subgroupOf H).Normal) :
    A.Normal := by
  obtain ⟨_,_,s,m⟩ := d
  have t := normalInFactorLiftsByConjugation H K m
    (by rw [← Subgroup.mul_normal,s,Subgroup.coe_top]) (A.subgroupOf H)
  rwa [Subgroup.subgroupOf_map_subtype,inf_eq_left.mpr i] at t

lemma noOverlap (meet : H ⊓ K = ⊥) (ib : B ≤ H) (ia : A ≤ H)
    (disj : A ⊓ B = ⊥) [K.Normal] : A ⊓ (B ⊔ K) = ⊥ := by
  apply bot_unique
  intro x hx
  have hx' : x ∈ (↑(B ⊔ K) : Set G) := hx.2
  rw [Subgroup.mul_normal] at hx'
  obtain ⟨b,hb,k,hk,e⟩ := Set.mem_mul.mp hx'
  have both : k ∈ H ⊓ K := ⟨by simpa [← e] using H.mul_mem (H.inv_mem (ib hb)) (ia hx.1),hk⟩
  rw [meet, Subgroup.mem_bot] at both
  rw [both,mul_one] at e
  have : x ∈ A ⊓ B := ⟨hx.1,e ▸ hb⟩
  rwa [disj] at this

theorem nested (d : IsDirectProduct H K) (ia : A ≤ H) (ib : B ≤ H)
    (ha : (A.subgroupOf H).Normal) (hb : (B.subgroupOf H).Normal)
    (s : A ⊔ B = H) (m : A ⊓ B = ⊥) :
    A.Normal ∧ B.Normal ∧ (↑(B ⊔ K) : Set G) = (B : Set G) * (K : Set G) ∧
    IsDirectProduct A (B ⊔ K) ∧ IsDirectFactor A := by
  haveI := liftNormal d ia ha
  haveI := liftNormal d ib hb
  obtain ⟨_,_,full,meet⟩ := d
  have split : IsDirectProduct A (B ⊔ K) :=
    ⟨inferInstance,inferInstance,by rw [← sup_assoc,s,full],noOverlap meet ib ia m⟩
  exact ⟨inferInstance,inferInstance,Subgroup.mul_normal _ _,split,_,split⟩

/-- Starting with the prefix P, add each factor in order. Each is normal in U,
meets the prefix trivially, and the final join must be Q. -/
def Blocks (U P : Subgroup G) : List (Subgroup G) → Subgroup G → Prop
  | [], Q => P = Q
  | A :: l, Q => A ≤ U ∧ (A.subgroupOf U).Normal ∧ A ⊓ P = ⊥ ∧ Blocks U (P ⊔ A) l Q

lemma append (d : IsDirectProduct H K) (l r : List (Subgroup G))
    (hl : Blocks H ⊥ l H) (hr : Blocks K ⊥ r K) : Blocks ⊤ ⊥ (l ++ r) ⊤ := by
  have other : IsDirectProduct K H := ⟨d.2.1,d.1,(sup_comm _ _).trans d.2.2.1,
    (inf_comm _ _).trans d.2.2.2⟩
  haveI := d.1
  have right (P : Subgroup G) (inc : P ≤ K) (h : Blocks K P r K) :
      Blocks ⊤ (P ⊔ H) r ⊤ := by
    clear hr
    induction r generalizing P with
    | nil =>
      change P = K at h
      change P ⊔ H = ⊤
      rw [h, other.2.2.1]
    | cons A r ih =>
      rw [Blocks] at h ⊢
      obtain ⟨ia,na,m,t⟩ := h
      refine ⟨le_top,(liftNormal other ia na).subgroupOf _,noOverlap other.2.2.2 inc ia m,?_⟩
      rw [sup_right_comm]
      exact ih _ (sup_le inc ia) t
  suffices ∀ P, Blocks H P l H → Blocks ⊤ P (l ++ r) ⊤ from this _ hl
  clear hl
  induction l with
  | nil =>
    intro P h
    change P = H at h
    simpa [h] using right ⊥ bot_le hr
  | cons A l ih =>
    intro P h
    rw [Blocks] at h
    haveI := liftNormal d h.1 h.2.1
    exact ⟨le_top,inferInstance,h.2.2.1,ih _ h.2.2.2⟩

theorem certificate : (type_of% (@nested)) ∧ (type_of% (@append)) := ⟨@nested,@append⟩
end Arche.Lessons.Astra.SeriesIndecomposableGroups1.Compose
