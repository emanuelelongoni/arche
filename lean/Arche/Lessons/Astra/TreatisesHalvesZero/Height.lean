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
    exact ⟨fun a => ⟨a.2,a.1.2.1⟩,fun a => ⟨⟨S.vertex ft a.1,a.2,t,ft,insert_subset_iff.mpr ⟨vt,singleton_subset_iff.mpr a.1⟩⟩,a.1⟩⟩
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

lemma extreme (v : α) : changes S h v = 0 ↔ peak S h v ∨ hollow S h v := by
  simp only [changes,card_eq_zero,filter_eq_empty_iff,Surface.star,mem_filter,and_imp]
  constructor
  · intro hn
    by_cases hp : peak S h v
    · exact Or.inl hp
    right
    unfold peak at hp
    push Not at hp
    obtain ⟨t,ht,vt,x,xt,xv,hx⟩ := hp
    have link := S.link v (fun a => h v < h a) (by
      intro r hr vr a ar av b br bv
      constructor
      · intro l
        exact lt_of_not_ge fun m => hn hr vr
          ⟨⟨a,ar,l⟩,b,br,m.lt_of_ne (inj.ne (S.vertex hr br) (S.vertex hr vr) bv)⟩
      · intro l
        exact lt_of_not_ge fun m => hn hr vr
          ⟨⟨b,br,l⟩,a,ar,m.lt_of_ne (inj.ne (S.vertex hr ar) (S.vertex hr vr) av)⟩)
    intro r hr vr y yr yv
    exact (link t ht vt x xt xv r hr vr y yr yv).mp
      (hx.lt_of_ne (inj.ne (S.vertex ht vt) (S.vertex ht xt) xv.symm))
  · rintro (hp|hh) t ht vt ⟨⟨x,xt,hx⟩,y,yt,hy⟩
    · exact hx.not_gt (hp t ht vt x xt (fun e => hx.ne (congrArg h e.symm)))
    · exact hy.not_gt (hh t ht vt y yt (fun e => hy.ne (congrArg h e)))

lemma local_count (v : α) (hv : v ∈ S.V) :
    (1:ℤ) - changes S h v / 2 =
      (if peak S h v then 1 else 0) - (passes S h v : ℤ) +
      (if hollow S h v then 1 else 0) := by
  have dis : ¬ (peak S h v ∧ hollow S h v) := by
    obtain ⟨t,ht,vt⟩ := S.memV.mp hv
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (t.erase v).card by
      rw [card_erase_of_mem vt,S.tri t ht]; decide)
    obtain ⟨xv,xt⟩ := mem_erase.mp hx
    exact fun ⟨p,q⟩ => (p t ht vt x xt xv).not_gt (q t ht vt x xt xv)
  have he := extreme S h inj v
  obtain ⟨k,hk⟩ := even S h inj v
  unfold passes
  by_cases hp : peak S h v <;> by_cases hh : hollow S h v <;> simp [hp,hh] at dis he ⊢ <;> omega

theorem halves_height :
    (∀ v ∈ S.V, Even (changes S h v) ∧
      (changes S h v = 0 ↔ peak S h v ∨ hollow S h v) ∧
      ∀ j : ℕ, changes S h v = 2*j →
        (1:ℝ) - (∑ t ∈ S.star v, if change h t v then (1:ℝ)/2 else 0) = 1 - j) ∧
    ((S.V.filter (peak S h)).card : ℤ) - (∑ v ∈ S.V, passes S h v : ℕ) +
      (S.V.filter (hollow S h)).card = S.chi ∧
    (S.chi = 0 → 2 ≤ ∑ v ∈ S.V, passes S h v) := by
  have e : ((S.V.filter (peak S h)).card : ℤ) - (∑ v ∈ S.V, passes S h v : ℕ) +
      (S.V.filter (hollow S h)).card = S.chi := by
    have tot := S.exchange (fun t v => if change h t v then (1:ℤ) else 0)
    simp only [sum_boole] at tot
    rw [sum_congr (s₁ := S.F) rfl (g := fun _ => (1:ℤ))
      (fun t ht => by rw [middle S h inj t ht]; simp),sum_const,nsmul_eq_mul,mul_one] at tot
    have count := sum_congr (s₁ := S.V) rfl (local_count S h inj)
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,
      ← Nat.cast_sum] at count
    have aux (v : α) (_ : v ∈ S.V) : 2 * ((changes S h v : ℤ) / 2) = changes S h v := by
      obtain ⟨k,hk⟩ := even S h inj v
      omega
    have d := sum_congr (s₁ := S.V) rfl aux
    change (∑ v ∈ S.V, (changes S h v : ℤ)) = _ at tot
    rw [← mul_sum,tot] at d
    have := S.twiceChi
    rw [← count]
    omega
  refine ⟨fun v _ => ⟨even S h inj v,extreme S h inj v,?_⟩,e,?_⟩
  · intro j hj
    unfold changes at hj
    rw [← sum_filter,sum_const,nsmul_eq_mul,hj]
    push_cast
    ring
  · intro hz
    obtain ⟨t,ht⟩ := S.inhabited
    have ne := (card_pos.mp (show 0 < t.card by rw [S.tri t ht]; decide)).mono (S.vertex ht)
    obtain ⟨x,hx,mx⟩ := exists_max_image S.V h ne
    obtain ⟨y,hy,my⟩ := exists_min_image S.V h ne
    have xp : peak S h x := fun r hr _ z zr zx =>
      (mx z (S.vertex hr zr)).lt_of_ne (inj.ne (S.vertex hr zr) hx zx)
    have yh : hollow S h y := fun r hr _ z zr zy =>
      (my z (S.vertex hr zr)).lt_of_ne (inj.ne hy (S.vertex hr zr) zy.symm)
    have hp := card_pos.mpr (show (S.V.filter (peak S h)).Nonempty from ⟨x,mem_filter.mpr ⟨hx,xp⟩⟩)
    have hh := card_pos.mpr (show (S.V.filter (hollow S h)).Nonempty from ⟨y,mem_filter.mpr ⟨hy,yh⟩⟩)
    omega

end Arche.Lessons.Astra.TreatisesHalvesZero.Height
