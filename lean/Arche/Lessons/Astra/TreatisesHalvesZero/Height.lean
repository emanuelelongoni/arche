import Arche.Lessons.Astra.TreatisesHalvesZero.Shared

namespace Arche.Lessons.Astra.TreatisesHalvesZero.Height
open Finset Shared
variable {α : Type*} [DecidableEq α] (S : Surface α) (h : α → ℝ)
  (inj : Set.InjOn h S.V)

def change (t : Finset α) (v : α) : Prop :=
  (∃ x ∈ t, h v < h x) ∧ (∃ y ∈ t, h y < h v)
def peak (v : α) : Prop :=
  ∀ t ∈ S.F, v ∈ t → ∀ x ∈ t, x ≠ v → h x < h v
def hollow (v : α) : Prop :=
  ∀ t ∈ S.F, v ∈ t → ∀ x ∈ t, x ≠ v → h v < h x

open scoped Classical
noncomputable def changes (v : α) := ((S.star v).filter fun t => change h t v).card
noncomputable def passes (v : α) := changes S h v / 2 - 1

include inj

lemma middle (t : Finset α) (ht : t ∈ S.F) : (t.filter (change h t)).card = 1 := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp (S.tri t ht)
  have nx := S.vertex ht (show x ∈ _ by simp)
  have ny := S.vertex ht (show y ∈ _ by simp)
  have nz := S.vertex ht (show z ∈ _ by simp)
  have hxy := (inj.ne nx ny xy)
  have hxz := (inj.ne nx nz xz)
  have hyz := (inj.ne ny nz yz)
  rw [card_eq_one]
  have aux (a : α) (ha : a ∈ ({x,y,z} : Finset α)) (hm : change h {x,y,z} a) :
      ({x,y,z} : Finset α).filter (change h {x,y,z}) = {a} := by
    ext b
    simp [change] at ha hm ⊢
    grind
  rcases lt_or_gt_of_ne hxy with l|l <;>
    rcases lt_or_gt_of_ne hxz with m|m <;> rcases lt_or_gt_of_ne hyz with n|n <;>
    first
      | linarith
      | exact ⟨x,aux x (by simp) (by simp [change]; grind)⟩
      | exact ⟨y,aux y (by simp) (by simp [change]; grind)⟩
      | exact ⟨z,aux z (by simp) (by simp [change]; grind)⟩

lemma even (v : α) : Even (changes S h v) := by
  let U := S.V.filter fun x => h v < h x ∧ ∃ t ∈ S.F, ({v,x} : Finset α) ⊆ t
  let n (t : Finset α) := (t.filter fun x => h v < h x).card
  have b := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S.star v) (t := U) (fun t x => x ∈ t)
  simp only [bipartiteAbove,bipartiteBelow] at b
  have ab (t) (ht : t ∈ S.star v) : (U.filter (· ∈ t)).card = n t := by
    unfold n
    congr 1
    ext x
    obtain ⟨ft,vt⟩ := mem_filter.mp ht
    simp only [U,mem_filter]
    exact ⟨fun a => ⟨a.2,a.1.2.1⟩,fun a => ⟨⟨S.vertex ft a.1,a.2,t,ft,by simp [vt,a.1]⟩,a.1⟩⟩
  have bl (x) (hx : x ∈ U) : ((S.star v).filter fun t => x ∈ t).card = 2 := by
    have ex := (mem_filter.mp hx).2.2
    have ne : v ≠ x := fun e => (mem_filter.mp hx).2.1.ne (congrArg h e)
    simpa [Surface.star,filter_filter,insert_subset_iff] using
        S.twice {v,x} (by simp [ne]) ex
  rw [sum_congr rfl ab,sum_congr (s₁ := U) rfl bl] at b
  have aux (t) (ht : t ∈ S.star v) :
      n t = (if change h t v then 1 else 0) + 2 * (n t / 2) := by
    obtain ⟨ht,hv⟩ := mem_filter.mp ht
    obtain ⟨x,y,ne,he⟩ := card_eq_two.mp (show (t.erase v).card = 2 by
      rw [card_erase_of_mem hv,S.tri t ht])
    have hvx : x ∈ t.erase v := by rw [he]; simp
    have hvy : y ∈ t.erase v := by rw [he]; simp
    obtain ⟨xv,xt⟩ := mem_erase.mp hvx
    obtain ⟨yv,yt⟩ := mem_erase.mp hvy
    have vx := inj.ne (S.vertex ht xt) (S.vertex ht hv) xv
    have vy := inj.ne (S.vertex ht yt) (S.vertex ht hv) yv
    have te : t = {v,x,y} := by rw [← he,insert_erase hv]
    rw [te]
    rcases lt_or_gt_of_ne vx with l|l <;> rcases lt_or_gt_of_ne vy with m|m <;>
      simp [n,filter_insert,filter_singleton,change,l,m,l.not_gt,m.not_gt,ne]
  rw [sum_congr rfl aux,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at b
  unfold changes
  simp only [sum_boole,Nat.cast_id] at b
  rw [even_iff_two_dvd]
  omega

end Arche.Lessons.Astra.TreatisesHalvesZero.Height
