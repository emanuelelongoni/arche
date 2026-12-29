import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Rectangle
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Inclusion

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Radial
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Core Paths Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree

open Strips Straight

open Rectangle

lemma bounds_cell (i : Fin n) (p : Plane) :
    rho (some i) p ≤ 1/2 ↔
      (i.val:ℝ) ≤ p.1 ∧ p.1 ≤ (i.val:ℝ)+1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [rho_some,max_le_iff,abs_le,abs_le]
  constructor
  · rintro ⟨⟨a,b⟩,d,e⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,d,e⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

lemma apart {i j : Fin n} {p : Plane} (ne : i ≠ j) (h : rho (some i) p ≤ 1/2) :
    1/2 ≤ rho (some j) p := by
  obtain ⟨a,b,_⟩ := (bounds_cell i p).mp h
  rw [rho_some]
  exact le_max_of_le_left (other ne a b)

lemma rad (i : Fin n) (q : rect n) : 1/6 ≤ rho (some i) q.val := by
  simpa [coreGap,gap,sign,coreRad] using q.property.1 (some i)

lemma rad_ne (i : Fin n) (q : rect n) : rho (some i) q.val ≠ 0 :=
  (lt_of_lt_of_le (by norm_num) (rad i q)).ne'

/-- The extra displacement in a unit cell is zero on its boundary.
Thus even on a shared vertical edge the sum has at most one nonzero term. -/
def extra (i : Fin n) (z : unitInterval × rect n) : Plane :=
  (z.1.val * max 0 (1/2 - rho (some i) z.2.val) / rho (some i) z.2.val) •
    coords (some i) z.2.val

def push (z : unitInterval × rect n) := z.2.val + ∑ i : Fin n, extra i z

lemma extra_zero (z : unitInterval × rect n) (i : Fin n) (h : 1/2 ≤ rho (some i) z.2.val) :
    extra i z = 0 := by
  rw [extra,max_eq_left (sub_nonpos.mpr h)]
  simp

lemma fixed (t : unitInterval) (q : rect n) (h : q.val ∈ graph n) : push (t,q) = q.val := by
  rw [push,Finset.sum_eq_zero (fun i _ => extra_zero (t,q) i (h.2 i)),add_zero]

lemma radial (t : unitInterval) (q : rect n) (i : Fin n) (h : rho (some i) q.val ≤ 1/2) :
    rho (some i) (push (t,q)) = mix t (rho (some i) q.val) (1/2) := by
  let r := rho (some i) q.val
  let k := t.val*(1/2-r)/r
  have p : 0 < r := lt_of_lt_of_le (by norm_num) (rad i q)
  have g : 0 ≤ k := div_nonneg (mul_nonneg t.property.1 (sub_nonneg.mpr h)) p.le
  have e : extra i (t,q) = k • coords (some i) q.val := by
    unfold extra
    dsimp only
    rw [max_eq_right (sub_nonneg.mpr h)]
  have l : push (t,q) = point (some i) ((1+k) • coords (some i) q.val) := by
    rw [push,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ ne => extra_zero (t,q) j (apart ne.symm h)),e]
    ext <;> simp [point,coords,axes,Shared.center] <;> ring
  rw [l,rho,coords_point,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1+k)]
  change (1+k)*r = mix t r (1/2)
  rw [add_mul,one_mul,show k*r = _ from div_mul_cancel₀ _ p.ne']
  unfold mix
  ring

lemma inside (t : unitInterval) (q : rect n) :
    push (t,q) ∈ rect n ∧ (t = 1 → push (t,q) ∈ graph n) := by
  by_cases h : q.val ∈ graph n
  · rw [fixed t q h]
    exact ⟨q.property,fun _ => h⟩
  have ex : ∃ i : Fin n, rho (some i) q.val < 1/2 := by
    by_contra! e
    exact h ⟨q.property.2,e⟩
  obtain ⟨i,hi⟩ := ex
  have he := radial t q i hi.le
  have w : rho (some i) (push (t,q)) ≤ 1/2 := he.trans_le (mix_le t hi.le le_rfl)
  obtain ⟨a,b,d,e⟩ := (bounds_cell _ _).mp w
  have m : push (t,q) ∈ box n :=
    ⟨(unit_bounds i).1.trans a,b.trans (unit_bounds i).2,d,e⟩
  constructor
  · apply full m
    intro j
    by_cases ne : i = j
    · subst j
      rw [he]
      exact le_mix t (rad i q) (by norm_num)
    exact le_trans (by norm_num) (apart ne w)
  · rintro rfl
    refine ⟨m,fun j => ?_⟩
    by_cases ne : i = j
    · subst j
      rw [he]
      simp [mix]
    exact apart ne w

@[fun_prop] lemma push_cont (n : ℕ) : Continuous (push (n := n)) := by
  unfold push extra
  fun_prop (disch := exact fun z => rad_ne _ z.2)

def project (n : ℕ) : C(rect n, graph n) :=
  ⟨fun q => ⟨_,(inside 1 q).2 rfl⟩,
    ((push_cont n).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem retract_cells (x : graph n) : Bijective (FundamentalGroup.map (inRect n) x) :=
  retract_group (inRect n) (project n) (fun q => Subtype.ext (fixed _ _ q.property))
    { toFun := fun z => ⟨_,(inside z.1 z.2).1⟩
      continuous_toFun := (push_cont n).subtype_mk _
      map_zero_left := fun q => Subtype.ext (by simp [push,extra])
      map_one_left := fun _ => rfl } x (fun t => Subtype.ext (fixed t _ x.property))

theorem ladder_inclusion (x : graph n) : Bijective (FundamentalGroup.map (embed n) x) :=
  Inclusion.iso_comp _ _ _ (retract_cells x) (retract_box _)

def back (n : ℕ) := (project n).comp (clamp n)

lemma left (q : graph n) : back n (embed n q) = q := by
  have h : clamp n (embed n q) = inRect n q := Subtype.ext
    (approach_box 1 _ q.property.1)
  rw [back,ContinuousMap.comp_apply,h]
  exact Subtype.ext (fixed 1 _ q.property)

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Radial
