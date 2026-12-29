import Arche.Lessons.Astra.GrpCrystalPatterns1.Table

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Lines
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Bundles Point Rows Negative Flip Peaks Lattices Residues Catalogue Models Crossings
open Arche.Lessons.Astra.GrpCrystalPatterns1.Positive Arche.Lessons.Astra.GrpCrystalPatterns1.Affine

variable {Γ : Group2} {σ : Orth}

lemma direction (s : dt σ = -1) : ∃ d : ℂ, d ≠ 0 ∧ σ d = d := by
  by_cases e : σ 1 + 1 = 0
  · obtain ⟨a,p⟩ := refl_form s
    rw [p,map_one,mul_one] at e
    refine ⟨Complex.I,Complex.I_ne_zero,?_⟩
    rw [p,Complex.conj_I,eq_neg_of_add_eq_zero_left e,neg_mul_neg,one_mul]
  · exact ⟨_,e,by rw [map_add,refl_self s,add_comm]⟩

lemma scalar (s : dt σ = -1) {d u : ℂ} (h : d ≠ 0) (v : σ d = d) (w : σ u = u) :
    ∃ r : ℝ, u = r • d := by
  obtain ⟨a,p⟩ := refl_form s
  rw [p] at v w
  have t : conj (u/d) = u/d := by
    rw [map_div₀]
    calc
      _ = (a:ℂ)*conj u / ((a:ℂ)*conj d) := (mul_div_mul_left _ _ (Circle.coe_ne_zero a)).symm
      _ = _ := by rw [v,w]
  have z := congrArg Complex.im t
  rw [Complex.conj_im] at z
  have b : ((u/d).re:ℂ) = u/d := by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]; linarith
  exact ⟨(u/d).re,by rw [Complex.real_smul,b,div_mul_cancel₀ _ h]⟩

/-- Each reversing motion with a fixed point fixes exactly one real line. -/
theorem line (a : Mirror Γ) :
    ∃ z d : ℂ, d ≠ 0 ∧ ∀ w, a.1 w = w ↔ ∃ r : ℝ, w = z + r • d := by
  obtain ⟨z,p⟩ := a.2.2.2
  obtain ⟨d,h,q⟩ := direction a.2.2.1
  refine ⟨z,d,h,fun w => ?_⟩
  have t := Count.sub_map a.1 w z
  rw [p] at t
  constructor
  · intro l
    rw [l] at t
    obtain ⟨r,m⟩ := scalar a.2.2.1 h q t.symm
    exact ⟨r,by rw [← m]; abel⟩
  · rintro ⟨r,rfl⟩
    rw [add_sub_cancel_left,map_smul,q] at t
    exact sub_left_inj.mp (t.trans (add_sub_cancel_left z (r • d)).symm)

theorem unique (a b : Mirror Γ) (h : ∀ z, a.1 z = z ↔ b.1 z = z) : a = b := by
  obtain ⟨z,d,n,f⟩ := line a
  have p := (f z).mpr ⟨0,by simp⟩
  have q := (f (z+d)).mpr ⟨1,by simp⟩
  by_cases e : lin a.1 = lin b.1
  · exact Subtype.ext (Count.stab_inj p ((h _).mp p) e)
  · have u := (cross a b e).unique ⟨q,(h _).mp q⟩ ⟨p,(h _).mp p⟩
    exact False.elim (n (add_eq_left.mp u))

lemma finite_of_empty (v : ∀ _ : Mirror Γ, False) : Finite (Border Γ) := by
  have : IsEmpty (Border Γ) := ⟨fun u => v u.out⟩
  infer_instance

lemma bord (t : Kind) : Finite (Border t.group) := by
  by_cases u : Nat.card (Border t.group) ≠ 0
  · exact Nat.finite_of_card_ne_zero u
  push Not at u
  have p : Nat.card (Border t.group) = (table t).borders :=
    congrArg Data.borders (Table.compute t)
  rw [u] at p
  apply finite_of_empty
  intro a
  cases t with
  | pos r =>
    have w : dt (lin a.1) = 1 := base_sign (fits r) a.2.1
    linarith [a.2.2.1]
  | pm => exact (by decide : (0:ℕ) ≠ 2) p
  | cm => exact zero_ne_one p
  | pg =>
    have t : IsOfFinOrder (⟨a.1,a.2.1⟩ : pg) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by rw [pow_two]; exact Subtype.ext (mirror_sq a)⟩
    have d : a.1 = 1 := congrArg (fun u : pg => (u:Motion)) (pg_torsionfree _ t)
    have r := a.2.2.1
    rw [d,map_one,dt_one] at r; norm_num at r
  | mixed r =>
    have d : r = .pgg := by
      cases r <;> first | rfl | exact False.elim (zero_ne_one p)
    subst r
    exact Twos.neither ⟨_,a.2.2.1,a.1,a.2.1,rfl,mirror_sq a⟩

theorem finite (h : IsCrystallographic Γ) :
    {u | ∃ z, Centre Γ z ∧ fold Γ z = u}.Finite ∧ Finite (Border Γ) := by
  have := finite_O h
  constructor
  · apply (Set.finite_range (proj Γ)).subset
    rintro u ⟨z,p,rfl⟩
    exact ⟨idOf p,rfl⟩
  · obtain ⟨t,i⟩ := Catalogue.classify h
    obtain ⟨T⟩ := transport h (crystal t) i
    have := bord t
    exact Finite.of_injective _ (Transfer.borders T).injective

end Arche.Lessons.Astra.GrpCrystalPatterns1.Lines
