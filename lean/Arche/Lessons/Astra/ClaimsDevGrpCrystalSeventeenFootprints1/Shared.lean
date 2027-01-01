import Arche.Lessons.Astra.GrpCrystalPatterns1.Coordinates

/-! From the hypotheses on translations to crystallographic groups of Euclidean motions. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Shared
open Set
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

/-- Exactly the two hypotheses on the shifts in the reading. D is the determinant. -/
structure Net (Γ : Group2) : Prop where
  rank : ∃ p ∈ lattice Γ, ∃ q ∈ lattice Γ, D p q ≠ 0
  gap : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ lattice Γ, z ≠ 0 → ε ≤ ‖z‖

def Short (Γ : Group2) (p : ℂ) : Prop :=
  p ∈ lattice Γ ∧ p ≠ 0 ∧ ∀ z ∈ lattice Γ, z ≠ 0 → ‖p‖ ≤ ‖z‖

def Second (Γ : Group2) (p q : ℂ) : Prop :=
  q ∈ lattice Γ ∧ D p q ≠ 0 ∧ ∀ z ∈ lattice Γ, D p z ≠ 0 → ‖q‖ ≤ ‖z‖

def Generates (M : AddSubgroup ℂ) (p q : ℂ) : Prop :=
  ∀ z, z ∈ M ↔ ∃ k : ℤ × ℤ, lc p q k = z

def Similarity (f : ℂ → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ z w, dist (f z) (f w) = r * dist z w

variable {Γ Δ : Group2} {n : ℕ} {σ A : Orth} {p q z : ℂ}

theorem left_ne (h : D p q ≠ 0) : p ≠ 0 := by
  rintro rfl
  simp [D] at h

theorem right_ne (h : D p q ≠ 0) : q ≠ 0 := by
  rintro rfl
  simp [D] at h

theorem write_pair (h : D p q ≠ 0) (z : ℂ) : ∃ a b : ℝ, a • p + b • q = z := by
  have eq := (D_ne_iff.mpr h).span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin,Complex.finrank_real_complex])
  rw [Matrix.range_cons_cons_empty] at eq
  exact Submodule.mem_span_pair.mp (eq ▸ Submodule.mem_top : z ∈ Submodule.span ℝ {p,q})

theorem lc_mem {M : AddSubgroup ℂ} (hp : p ∈ M) (hq : q ∈ M) (k : ℤ × ℤ) :
    lc p q k ∈ M := by
  rw [lc_apply, ← zsmul_eq_mul, ← zsmul_eq_mul]
  exact add_mem (zsmul_mem hp _) (zsmul_mem hq _)

theorem part_image (u : A ∈ pointGroup Γ) :
    A '' (lattice Γ : Set ℂ) = lattice Γ := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ m => pointGroup_maps u m) ?_
  exact fun z m => ⟨A⁻¹ z,pointGroup_maps (inv_mem u) m,apply_inv_self' _ _⟩

/-- Each ball of radius ε/2 contains at most one shift. -/
theorem Net.finite (h : Net Γ) (r : ℝ) : {v | v ∈ lattice Γ ∧ ‖v‖ ≤ r}.Finite := by
  obtain ⟨ε,pos,gap⟩ := h.gap
  obtain ⟨T,_,fin,cover⟩ := (isCompact_closedBall (0 : ℂ) r).finite_cover_balls
    (half_pos pos)
  have single (x : ℂ) : ((lattice Γ : Set ℂ) ∩ Metric.ball x (ε/2)).Subsingleton := by
    intro y hy z hz
    by_contra ne
    have e := gap _ (sub_mem hy.1 hz.1) (sub_ne_zero.mpr ne)
    rw [← dist_eq_norm] at e
    have ey := Metric.mem_ball.mp hy.2
    have ez := Metric.mem_ball.mp hz.2
    linarith [dist_triangle_right y z x]
  refine (fin.biUnion fun x _ => (single x).finite).subset ?_
  rintro v ⟨m,le⟩
  obtain ⟨x,hx,b⟩ := mem_iUnion₂.mp (cover (mem_closedBall_zero_iff.mpr le))
  exact mem_iUnion₂.mpr ⟨x,hx,m,b⟩

/-- A linear part is determined by the two images, each in a bounded part of L. -/
theorem Net.parts (h : Net Γ) : Finite (pointGroup Γ) := by
  obtain ⟨a,ma,b,mb,d⟩ := h.rank
  let S (v : ℂ) := {w | w ∈ lattice Γ ∧ ‖w‖ ≤ ‖v‖}
  have fin (v : ℂ) : Finite (S v) := (h.finite _).to_subtype
  let f : pointGroup Γ → S a × S b := fun u =>
    (⟨u.val a, pointGroup_maps u.property ma, (u.val.norm_map _).le⟩,
     ⟨u.val b, pointGroup_maps u.property mb, (u.val.norm_map _).le⟩)
  refine Finite.of_injective f fun u v e => ?_
  have ea : u.val a = v.val a := congrArg (fun t : S a × S b => t.1.val) e
  have eb : u.val b = v.val b := congrArg (fun t : S a × S b => t.2.val) e
  apply Subtype.ext
  ext1 z
  obtain ⟨x,y,rfl⟩ := write_pair d z
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,ea,eb]

/-- On a fibre of the linear-part map the differences of images of 0 are shifts. -/
theorem Net.crystal (h : Net Γ) : IsCrystallographic Γ := by
  obtain ⟨a,ma,b,mb,d⟩ := h.rank
  refine ⟨fun r => ?_, ‖a‖+‖b‖, fun z => ?_⟩
  · have := h.parts
    let T (A : Orth) := {g : Motion | g ∈ Γ ∧ lin g = A ∧ ‖g 0‖ ≤ r}
    have fin (A) (u : A ∈ pointGroup Γ) : (T A).Finite := by
      obtain ⟨k,hk,rfl⟩ := u
      apply Set.Finite.of_finite_image (f := fun g : Motion => g 0 - k 0)
      · refine (h.finite (r + ‖k 0‖)).subset ?_
        rintro _ ⟨g,⟨hg,e,le⟩,rfl⟩
        refine ⟨?_,(norm_sub_le _ _).trans (add_le_add_left le _)⟩
        have m := eq_tr (γ := g*k⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
        have val : (g*k⁻¹) 0 = g 0 - k 0 := by
          rw [mul_zero',inv_zero',e,map_neg,apply_inv_self',sub_eq_add_neg]
        change g 0 - k 0 ∈ lattice Γ
        rw [mem_lattice,← val,← m]
        exact mul_mem hg (inv_mem hk)
      · intro x hx y hy eq
        exact motion_ext (hx.2.1.trans hy.2.1.symm) (sub_left_inj.mp eq)
    refine ((Set.toFinite (pointGroup Γ : Set Orth)).biUnion fin).subset ?_
    rintro g ⟨mg,le⟩
    exact mem_iUnion₂.mpr ⟨lin g,⟨g,mg,rfl⟩,mg,rfl,le⟩
  · obtain ⟨k,hk⟩ := lc_cover d z
    exact ⟨tr (lc a b k),lc_mem ma mb k,by simpa using hk⟩

theorem Net.of_crystal (h : IsCrystallographic Γ) : Net Γ := by
  obtain ⟨b,hb⟩ := lattice_basis h
  have m (i) := (hb _).mpr (Submodule.subset_span (mem_range_self i))
  have li := b.linearIndependent
  rw [show (b : Fin 2 → ℂ) = ![b 0, b 1] by ext i; fin_cases i <;> rfl] at li
  refine ⟨⟨b 0,m 0,b 1,m 1,D_ne_iff.mp li⟩, ?_⟩
  obtain ⟨g,_,ne,min⟩ := shortest h (fun g => g 0 ≠ 0)
    ⟨tr (b 0),m 0,by simpa using b.ne_zero 0⟩
  exact ⟨_,norm_pos_iff.mpr ne,fun w mw nw =>
    by simpa using min (tr w) mw (by simpa using nw)⟩

theorem Net.least (h : Net Γ) (T : ℂ → Prop) (e : ∃ w ∈ lattice Γ, T w) :
    ∃ p ∈ lattice Γ, T p ∧ ∀ z ∈ lattice Γ, T z → ‖p‖ ≤ ‖z‖ := by
  obtain ⟨w,mw,hw⟩ := e
  have f : {z | z ∈ lattice Γ ∧ T z ∧ ‖z‖ ≤ ‖w‖}.Finite :=
    (h.finite _).subset fun _ u => ⟨u.1,u.2.2⟩
  obtain ⟨y,⟨my,t,le⟩,min⟩ := Set.exists_min_image _ (fun z => ‖z‖) f ⟨w,mw,hw,le_rfl⟩
  refine ⟨y,my,t, fun z mz tz => ?_⟩
  rcases le_total ‖z‖ ‖w‖ with a|a
  · exact min _ ⟨mz,tz,a⟩
  · exact le.trans a

theorem Net.first (h : Net Γ) : ∃ p, Short Γ p := by
  obtain ⟨a,m,_,_,d⟩ := h.rank
  exact h.least (· ≠ 0) ⟨a,m,left_ne d⟩

theorem Net.next (h : Net Γ) (u : p ≠ 0) : ∃ q, Second Γ p q := by
  apply h.least (fun q => D p q ≠ 0)
  obtain ⟨a,ma,b,mb,d⟩ := h.rank
  by_cases e : D p a = 0
  · refine ⟨b,mb,fun f => u ?_⟩
    apply Complex.ext
    · apply mul_right_cancel₀ d
      unfold D at *
      rw [Complex.zero_re,zero_mul]
      linear_combination a.re * f - b.re * e
    · apply mul_right_cancel₀ d
      unfold D at *
      rw [Complex.zero_im,zero_mul]
      linear_combination a.im * f - b.im * e
  · exact ⟨a,ma,e⟩

theorem Net.turns (h : Net Γ) : ∃ n, allowed n ∧ pointGroup (half Γ) = C n :=
  Rotations.step1 (half_crystallographic h.crystal) (Point.all_rot Γ)

theorem movement {g : Motion} (sg : dt (lin g) = 1) (u : lin g ≠ 1) :
    ∃! z : ℂ, g z = z := by
  obtain ⟨z,e,h⟩ := Count.step1 sg u
  exact ⟨z,e,h⟩

/-- The fibre of the linear-part map through a given motion. -/
theorem fibre {g y : Motion} (m : y ∈ Γ) (e : lin g = lin y) :
    g ∈ Γ ↔ ∃ z ∈ lattice Γ, g = tr z * y := by
  constructor
  · intro mg
    have d := eq_tr (γ := g*y⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
    refine ⟨(g*y⁻¹) 0,?_,by rw [← d,inv_mul_cancel_right]⟩
    rw [mem_lattice,← d]
    exact mul_mem mg (inv_mem m)
  · rintro ⟨z,mz,rfl⟩
    exact mul_mem mz m

theorem two_parts (s : dt σ = -1) (e : pointGroup Γ = Subgroup.zpowers σ)
    {g : Motion} (m : g ∈ Γ) : lin g = 1 ∨ lin g = σ := by
  obtain ⟨j,hj⟩ : lin g ∈ Subgroup.zpowers σ := e ▸ ⟨g,m,rfl⟩
  change σ ^ j = _ at hj
  have two : σ^2 = 1 := by rw [pow_two,refl_sq s]
  rcases Int.even_or_odd' j with ⟨k, rfl|rfl⟩
  · left; rw [← hj,zpow_mul]; norm_cast; rw [two,one_zpow]
  · right; rw [← hj,zpow_add,zpow_mul]; norm_cast; rw [two,one_zpow,one_mul,pow_one]

theorem rev_part (s : dt σ = -1) (e : pointGroup Γ = Subgroup.zpowers σ)
    {g : Motion} (m : g ∈ Γ) (u : dt (lin g) = -1) : lin g = σ := by
  refine (two_parts s e m).resolve_left fun x => ?_
  have one : dt (1 : Orth) = 1 := LinearMap.det_id
  rw [x,one] at u; norm_num at u

theorem square_shift {g : Motion} (s : dt (lin g) = -1) :
    g ^ 2 = tr (g 0 + lin g (g 0)) := by
  rw [pow_two]
  have v := eq_tr (γ := g*g) (by rw [map_mul,refl_sq s])
  rwa [mul_zero'] at v

theorem sq_change {g : Motion} {e : ℂ} (sq : g ^ 2 = tr e) (v : ℂ) :
    (tr v * g) ^ 2 = tr (e + v + lin g v) := by
  rw [show (tr v * g) ^ 2 = tr v * (g * tr v * g⁻¹) * g^2 by
    simp only [pow_two,mul_assoc,inv_mul_cancel_left],conj_tr,sq,
    tr_mul,tr_mul]
  congr 1
  abel

end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Shared
