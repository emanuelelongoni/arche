import Arche.Lessons.GeoRiemannRoch.SquareRoot

/-! The orders of `x`, `y` and `dx` at every point of the surface of `y² = F(x)`, for
`geo.riemann-roch.eg-hyperelliptic`. -/

open Set Module Complex Filter Topology Polynomial
open scoped Manifold
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.RootOrders
open Shared Lift Mero Laurent Arche.Lessons.GeoRiemannRoch.Finite Spaces Canonical GenusTwo
  RiemannRoch SquareRoot

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- `f - a` has a zero only where `f` has the value `a`. -/
lemma other {f : Chart X → ℂ → ℂ} (hf : f ∈ Mer X 0) (nc : f ∉ Submodule.span ℂ {one}) {p : X}
    (h : 0 ≤ dv f p) {a : ℂ} (ha : a ≠ val f p) : dv (minus f a) p = 0 := by
  have f0 := (degree_ne hf nc).1
  have m := minus_mem hf a
  have m0 := (minus_poles hf nc a).1
  have o : 0 ≤ ord f p := by rw [dv_spec hf f0]; exact_mod_cast h
  have o' := (minus_ord hf a p).2 o
  have an := mer_an hf (pt_mem p) (by rwa [pt_symm])
  have c : cf (minus f a (ph p)) (pt p) 0 = val f p + -a :=
    cf_an (an.add analyticAt_const) (minus_near f a p)
  have k := (cf_ord (n := 0) (m.1.1 _ _ (pt_mem p)) o').not.1 (by
    rw [c, ← sub_eq_add_neg]; exact sub_ne_zero.2 ha.symm)
  change ¬ ((0 + 1 : ℤ) : WithTop ℤ) ≤ ord (minus f a) p at k
  rw [dv_spec m m0] at k o'
  have k : ¬ (0 + 1 : ℤ) ≤ dv (minus f a) p := fun l => k (by exact_mod_cast l)
  have o' : 0 ≤ dv (minus f a) p := by exact_mod_cast o'
  omega

variable {F : ℂ[X]} {x y : Chart X → ℂ → ℂ} {g : ℕ}

/-- The orders of `y` and `dx` at a point, by the value of `x` there. -/
lemma local_orders (R : Root F x y) (dF : F.natDegree = 2 * g + 1) (nd : F.roots.Nodup) (p : X) :
    (dv x p < 0 → dv x p = -2 ∧ dv y p = -(2 * g + 1) ∧ dv (ddx x) p = -3) ∧
    (0 ≤ dv x p → F.eval (val x p) = 0 →
      dv (minus x (val x p)) p = 2 ∧ dv y p = 1 ∧ dv (ddx x) p = 1) ∧
    (0 ≤ dv x p → F.eval (val x p) ≠ 0 → dv y p = 0 ∧ dv (ddx x) p = 0) := by
  classical
  have F0 : F ≠ 0 := by rintro rfl; simp at dF
  have x0 := (degree_ne R.memx R.nc).1
  obtain ⟨y0, sum⟩ := R.sum F0 nd
  have s := sum p
  obtain ⟨-, r⟩ := ram_eq R.memx R.nc
  obtain ⟨r1, r2, r3⟩ := r p
  rw [R.two] at r2
  have q : poles x p = max (-dv x p) 0 := by simp [poles]
  have card : (F.roots.toFinset.card : ℤ) = 2 * g + 1 := by
    rw [Multiset.toFinset_card_of_nodup nd, splits_iff_card_roots.1 (IsAlgClosed.splits F), dF]
    push_cast; rfl
  refine ⟨fun h => ?_, fun h z => ?_, fun h z => ?_⟩
  · have e : ram x p = -dv x p := ite_eq_left h
    rw [Finset.sum_congr rfl (g := fun _ => dv x p) fun a _ => by
      have := congrArg (fun D : X →₀ ℤ => D p) (minus_poles R.memx R.nc a).2
      simp only [poles, Finsupp.mapRange_apply] at this; omega, Finset.sum_const, nsmul_eq_mul,
      card] at s
    rw [e] at r1 r2 r3
    have : dv x p = -1 ∨ dv x p = -2 := by omega
    rcases this with t | t
    · rw [t] at s; omega
    · rw [t] at s q r3; refine ⟨t, by omega, by omega⟩
  · have e : ram x p = dv (minus x (val x p)) p := ite_eq_right (not_lt.2 h)
    rw [Finset.sum_eq_single_of_mem (val x p)
      (Multiset.mem_toFinset.2 ((mem_roots F0).2 z)) fun a _ ha => other R.memx R.nc h ha] at s
    omega
  · have e : ram x p = dv (minus x (val x p)) p := ite_eq_right (not_lt.2 h)
    rw [Finset.sum_eq_zero fun a ha => other R.memx R.nc h (by
      rintro rfl; exact z ((mem_roots F0).1 (Multiset.mem_toFinset.1 ha)))] at s
    have yy : dv y p = 0 := by omega
    refine ⟨yy, ?_⟩
    have : ram x p ≠ 2 := fun two => by
      obtain ⟨U, hU, eq, inj⟩ := R.equation p
      have ax := mer_an R.memx (pt_mem p) (by
        rw [pt_symm, dv_spec R.memx x0]; exact_mod_cast h)
      have oy : ord y p = 0 := by rw [dv_spec R.memy y0, yy]; rfl
      have ay := mer_an R.memy (pt_mem p) (by rw [pt_symm, oy])
      have vy : y (ph p) (pt p) ≠ 0 := by
        rw [← cf_an ay (by rfl)]
        refine (cf_ord (n := 0) ay.meromorphicAt oy.ge).not.2 fun l => ?_
        have l : ((0 + 1 : ℤ) : WithTop ℤ) ≤ ord y p := l
        rw [oy] at l
        have : (0 + 1 : ℤ) ≤ 0 := by exact_mod_cast l
        omega
      refine two_sheets (F := fun z => F.eval z) ax ay ?_ vy
        (by filter_upwards [hU] with z hz using eq z hz) hU inj
      rw [← meromorphicOrderAt_congr (minus_near x _ p)]
      refine (dv_spec (minus_mem R.memx _) (minus_poles R.memx R.nc _).1 p).trans ?_
      rw [← two, e]; rfl
    omega

/-- The point over `∞`. -/
lemma infinity (R : Root F x y) (dF : F.natDegree = 2 * g + 1) (nd : F.roots.Nodup) :
    ∃ Q : X, dv x Q = -2 ∧ ∀ p, p ≠ Q → 0 ≤ dv x p := by
  classical
  have two := R.two
  obtain ⟨Q, hQ⟩ : ∃ Q, 0 < poles x Q := by
    by_contra k
    push Not at k
    have : deg (poles x) ≤ 0 := Finset.sum_nonpos fun p _ => k p
    rw [GenusTwo.degree] at two; omega
  have hQ : dv x Q < 0 := by simp only [poles, Finsupp.mapRange_apply] at hQ; omega
  have o := ((local_orders R dF nd Q).1 hQ).1
  refine ⟨Q, o, fun p hp => ?_⟩
  have := ge_two hp.symm fun z _ => poles_nonneg x z
  rw [GenusTwo.degree] at two
  rw [two] at this; simp only [poles, Finsupp.mapRange_apply] at this; omega

/-- Over each zero of `F` lies one point. -/
lemma branch (R : Root F x y) (dF : F.natDegree = 2 * g + 1) (nd : F.roots.Nodup) {a : ℂ}
    (ha : F.eval a = 0) : ∃! p : X, 0 ≤ dv x p ∧ val x p = a := by
  classical
  have two := degree_value R.memx R.nc a
  rw [R.two] at two
  obtain ⟨P, hP⟩ : ∃ P, 0 < zeros (minus x a) P := by
    by_contra k
    push Not at k
    have : deg (zeros (minus x a)) ≤ 0 := Finset.sum_nonpos fun p _ => k p
    omega
  have hP : 0 < dv (minus x a) P := by simp only [zeros, Finsupp.mapRange_apply] at hP; omega
  have n : 0 ≤ dv x P := by
    have := congrArg (fun D : X →₀ ℤ => D P) (minus_poles R.memx R.nc a).2
    simp only [poles, Finsupp.mapRange_apply] at this; omega
  have v : val x P = a := by
    by_contra k; have := other R.memx R.nc n (Ne.symm k); omega
  refine ⟨P, ⟨n, v⟩, fun p ⟨h1, h2⟩ => ?_⟩
  by_contra ne
  have e1 := ((local_orders R dF nd P).2.1 n (by rw [v, ha])).1
  have e2 := ((local_orders R dF nd p).2.1 h1 (by rw [h2, ha])).1
  have := ge_two ne fun z _ => zeros_nonneg (minus x a) z
  rw [v] at e1; rw [h2] at e2
  rw [two] at this; simp only [zeros, Finsupp.mapRange_apply] at this; omega

end Arche.Lessons.GeoRiemannRoch.RootOrders
