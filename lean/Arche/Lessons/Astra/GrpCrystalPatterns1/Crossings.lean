import Arche.Lessons.Astra.GrpCrystalPatterns1.Lists

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Crossings
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Bundles Point Rows Negative Flip Peaks Lattices Residues Catalogue
open Arche.Lessons.Astra.GrpCrystalPatterns1.Positive

variable {Γ : Group2} {b : Grid} {n : ℕ} {σ : Orth} {x : ℂ} {g : Motion}

lemma mirror_sq (a : Mirror Γ) : a.1 * a.1 = 1 := by
  obtain ⟨z,h⟩ := a.2.2.2
  exact Count.stab_inj (p := z) (by rw [Count.mul_app',h,h]) rfl
    (by rw [map_mul,refl_sq a.2.2.1,map_one])

lemma self (a : Mirror Γ) (z : ℂ) : a.1 (a.1 z) = z := by
  rw [← Count.mul_app',mirror_sq]; rfl

/-- Two nonparallel mirrors cross at the unique fixed point of their product. -/
lemma cross (a b : Mirror Γ) (ne : lin a.1 ≠ lin b.1) :
    ∃! z, a.1 z = z ∧ b.1 z = z := by
  have p : dt (lin (a.1*b.1)) = 1 := by rw [map_mul,dt_mul,a.2.2.1,b.2.2.1]; norm_num
  have q : lin (a.1*b.1) ≠ 1 := by
    rw [map_mul]
    intro t; exact ne ((eq_inv_of_mul_eq_one_left t).trans (refl_inv b.2.2.1))
  obtain ⟨z,f,u⟩ := Count.step1 p q
  change ∀ y, (a.1*b.1) y = y → y = z at u
  rw [Count.mul_app'] at f
  have same : a.1 z = b.1 z := by
    calc
      _ = a.1 (a.1 (b.1 z)) := congrArg a.1 f.symm
      _ = _ := self _ _
  have y := u (b.1 z) (by rw [Count.mul_app',self,same])
  exact ⟨z,⟨same.trans y,y⟩,fun w h => u _ (by rw [Count.mul_app',h.2,h.1])⟩

lemma one_border (a b : Mirror Γ) (ne : lin a.1 ≠ lin b.1) : Nat.card (Border Γ) = 1 := by
  have link (p q : Mirror Γ) (w : lin p.1 ≠ lin q.1) : border p = border q :=
    step_eq (.inl (cross p q w).exists)
  have f (p : Mirror Γ) : border p = border a := by
    by_cases v : lin p.1 = lin a.1
    · exact (link p b (v.symm ▸ ne)).trans (link a b ne).symm
    · exact link p a v
  exact at_most_one (fun p q => (f p).trans (f q).symm) ⟨a⟩

lemma no_lift (h : ¬Twos.SomeLift Γ) : Nat.card (Border Γ) = 0 :=
  disconnected fun a => h ⟨_,a.2.2.1,a.1,a.2.1,rfl,mirror_sq a⟩

lemma two_axes (f : Fits b 2) : Nat.card (Border (Full b 2 κ 0)) = 1 := by
  let a : Mirror (Full b 2 κ 0) := ⟨_,rev_mem b 2 κ 0,
    by rw [lin_mirror,κ_sign],0,mirror_zero _ _⟩
  let v : Mirror (Full b 2 κ 0) := ⟨_,τ_offset (kappa_zero f),
    by rw [lin_mirror,τ_sign],0,mirror_zero _ _⟩
  apply one_border a v
  change lin (mirrorLift κ 0) ≠ lin (mirrorLift τ 0)
  rw [lin_mirror,lin_mirror]
  intro d
  have u := congrArg (fun A : Orth => A 1) d
  norm_num [κ_apply,τ_apply] at u

def carried (h : g ∈ Γ) (a : Mirror Γ) : Mirror Γ := Transfer.mirror (byMotion h) a

lemma move (h : g ∈ Γ) (a : Mirror Γ) :
    (carried h a).1 = g * a.1 * g⁻¹ := rfl

lemma higher (r : Row) (q : 2 < r.n) (j : ℕ) (p : 0 < (RowCorners r).count j) :
    Nat.card (Border r.group) = 1 := by
  rw [← (Lists.mixed r j).2] at p
  obtain ⟨_,x,_,_,w,_⟩ := (Set.ncard_pos (finite_classes (row_crystal r) j True)).mp p
  obtain ⟨g,m,s,u⟩ := w.mpr trivial
  let a : Mirror r.group := ⟨g,m,s,x,u⟩
  have t : ρ r.n ∈ r.group := base_le _ _ _ _ (rot_base _ _)
  apply one_border a (carried t a)
  rw [move,map_mul,map_mul,map_inv,lin_ρ]
  intro e
  have d := eq_mul_inv_iff_mul_eq.mp e
  have c := conjugate a.2.2.1 (R_sign r.n)
  rw [d,mul_inv_cancel_right] at c
  have p2 : R r.n ^ 2 = 1 := by rw [pow_two]; exact mul_eq_one_iff_eq_inv.mpr c
  have k := orderOf_dvd_of_pow_eq_one p2
  rw [R,ζ_order (by omega)] at k
  exact (not_le_of_gt q) (Nat.le_of_dvd (by decide) k)

end Arche.Lessons.Astra.GrpCrystalPatterns1.Crossings
