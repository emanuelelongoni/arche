import Mathlib

/-! Count regions by inserting one hyperplane. An old strict sign cell
splits precisely when it meets the new hyperplane. -/

namespace Arche.Lessons.Astra.ClaimsPolytopes1.Regions
open Set Filter Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [DecidableEq ι]
variable (h : ι → E →ᴬ[ℝ] ℝ)

def flat (S : Set E) := ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, (1-t) • x + t • y ∈ S

def wall (i : ι) := {x | h i x = 0}

def cell (A b : Finset ι) :=
  {x : E | ∀ i ∈ A, if i ∈ b then 0 < h i x else h i x < 0}

def cells (A : Finset ι) (S : Set E) : Finset (Finset ι) := by
  classical
  exact A.powerset.filter (fun b => (S ∩ cell h A b).Nonempty)

variable {h} {A b : Finset ι} {S : Set E} {i : ι}

lemma mem_cells : b ∈ cells h A S ↔ b ⊆ A ∧ (S ∩ cell h A b).Nonempty := by
  simp [cells]

lemma affine (g : E →ᴬ[ℝ] ℝ) (x y : E) (t : ℝ) :
    g ((1-t) • x + t • y) = (1-t) * g x + t * g y := by
  simpa only [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_ring] using
    g.toAffineMap.apply_lineMap x y t

lemma flat_wall (h : ι → E →ᴬ[ℝ] ℝ) (i : ι) : flat (wall h i) := by
  intro x hx y hy t
  change h i x = 0 at hx
  change h i y = 0 at hy
  change h i _ = 0
  rw [affine,hx,hy]
  ring

lemma flat_inter {U : Set E} (hs : flat S) (hu : flat U) : flat (S ∩ U) :=
  fun x hx y hy t => ⟨hs x hx.1 y hy.1 t,hu x hx.2 y hy.2 t⟩

lemma flat_convex (hs : flat S) : Convex ℝ S := by
  intro x hx y hy a b _ _ eq
  rw [show a = 1-b by linarith]
  exact hs x hx y hy b

lemma cell_open (h : ι → E →ᴬ[ℝ] ℝ) (A b : Finset ι) : IsOpen (cell h A b) := by
  have e : cell h A b = ⋂ i ∈ A, {x | if i ∈ b then 0 < h i x else h i x < 0} := by
    ext x
    simp [cell]
  rw [e]
  apply isOpen_biInter_finset
  intro i _
  by_cases hi : i ∈ b
  · simp only [ite_eq_left hi]
    exact isOpen_lt continuous_const (h i).continuous
  · simp only [ite_eq_right hi]
    exact isOpen_lt (h i).continuous continuous_const

lemma cell_convex (h : ι → E →ᴬ[ℝ] ℝ) (A b : Finset ι) : Convex ℝ (cell h A b) := by
  intro x hx y hy u v hu hv eq i hi
  specialize hx i hi
  specialize hy i hi
  have e : h i (u • x + v • y) = u * h i x + v * h i y := by
    rw [show u = 1-v by linarith,affine]
  rw [e]
  have p : 0 < u ∨ 0 < v := by linarith
  split_ifs at hx hy ⊢
  · rcases p with p|p
    · exact add_pos_of_pos_of_nonneg (mul_pos p hx) (mul_nonneg hv hy.le)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hu hx.le) (mul_pos p hy)
  · rcases p with p|p
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg p hx) (mul_nonpos_of_nonneg_of_nonpos hv hy.le)
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hu hx.le) (mul_neg_of_pos_of_neg p hy)

lemma both (hs : flat S) (off : ∃ y ∈ S, h i y ≠ 0)
    (meet : (S ∩ wall h i ∩ cell h A b).Nonempty) :
    (S ∩ {x | h i x < 0} ∩ cell h A b).Nonempty ∧
    (S ∩ {x | 0 < h i x} ∩ cell h A b).Nonempty := by
  obtain ⟨x,⟨hx,zero⟩,cx⟩ := meet
  obtain ⟨y,hy,ne⟩ := off
  change h i x = 0 at zero
  let p (t : ℝ) := (1-t) • x + t • y
  have cp : Continuous p := by unfold p; fun_prop
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), p t ∈ cell h A b :=
    (cp.tendsto 0).eventually ((cell_open h A b).eventually_mem (by simpa [p]))
  obtain ⟨t,ct,ct',ht⟩ := ((ev.and ((continuous_neg.tendsto' 0 0 (by simp)).eventually ev)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) |>.and self_mem_nhdsWithin).exists
  change 0 < t at ht
  have e (s) : h i (p s) = s * h i y := by simp only [p,affine,zero,mul_zero,zero_add]
  rcases ne.lt_or_gt with l|l
  · exact ⟨⟨p t,⟨hs x hx y hy t,by rw [e]; exact mul_neg_of_pos_of_neg ht l⟩,ct⟩,
      ⟨p (-t),⟨hs x hx y hy (-t),by rw [e]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr ht) l⟩,ct'⟩⟩
  · exact ⟨⟨p (-t),⟨hs x hx y hy (-t),by rw [e]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) l⟩,ct'⟩,
      ⟨p t,⟨hs x hx y hy t,by rw [e]; exact mul_pos ht l⟩,ct⟩⟩

