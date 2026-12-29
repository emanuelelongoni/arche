import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Shared

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Nets
open Set
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Shared

variable {Γ Δ : Group2} {n : ℕ} {σ A : Orth} {p q z : ℂ}

/-- The ceiling in the triangle inequality cannot be attained with two
nonzero components in independent directions. -/
theorem smaller (d : D p q ≠ 0) (le : ‖p‖ ≤ ‖q‖) {x y : ℝ}
    (ax : |x| ≤ 1/2) (ay : |y| ≤ 1/2) (ny : y ≠ 0) :
    ‖x • p + y • q‖ < ‖q‖ := by
  have pq := norm_pos_iff.mpr (right_ne d)
  have by' := mul_le_mul_of_nonneg_right ay pq.le
  by_cases z : x = 0
  · rw [z,zero_smul,zero_add,norm_smul,Real.norm_eq_abs]
    linarith
  have diff : ¬ SameRay ℝ (x • p) (y • q) := by
    intro same
    obtain ⟨r,_,e⟩ := same.exists_pos_left (smul_ne_zero z (left_ne d))
      (smul_ne_zero ny (right_ne d))
    have bad := LinearIndependent.pair_iff.mp (D_ne_iff.mpr d) (r*x) (-y)
      (by rw [mul_smul,e,neg_smul,add_neg_cancel])
    exact ny (neg_eq_zero.mp bad.2)
  apply (norm_add_lt_of_not_sameRay diff).trans_le
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right ax (norm_nonneg p)]

/-- Round both coefficients. When the second remainder vanishes, use
minimality on the first line. Otherwise the remainder is still off that line. -/
theorem shortest_basis (a : Short Γ p) (b : Second Γ p q) :
    Generates (lattice Γ) p q := by
  have d := b.2.1
  have le := a.2.2 q b.1 (right_ne d)
  intro w
  refine ⟨fun mw => ?_, by rintro ⟨k,rfl⟩; exact lc_mem a.1 b.1 k⟩
  obtain ⟨x,y,h⟩ := write_pair d w
  let k := (round x,round y)
  let r := x - (round x : ℝ)
  let s := y - (round y : ℝ)
  have rem : w - lc p q k = r • p + s • q := by
    rw [← h,lc_apply]
    simp only [k,r,s,Complex.real_smul]
    push_cast
    ring
  have ma := sub_mem mw (lc_mem a.1 b.1 k)
  rw [rem] at ma
  have ax : |r| ≤ 1/2 := abs_sub_round x
  have ay : |s| ≤ 1/2 := abs_sub_round y
  refine ⟨k,Eq.symm (sub_eq_zero.mp (rem.trans ?_))⟩
  by_cases z : s = 0
  · rw [z,zero_smul,add_zero] at ma ⊢
    by_contra n
    have low := a.2.2 _ ma n
    rw [norm_smul,Real.norm_eq_abs] at low
    linarith [mul_le_mul_of_nonneg_right ax (norm_nonneg p), norm_pos_iff.mpr a.2.1]
  · have off : D p (r • p + s • q) ≠ 0 := by
      have e : D p (r • p + s • q) = s * D p q := by
        simp only [D,Complex.add_re,Complex.add_im,Complex.real_smul,Complex.re_ofReal_mul,
          Complex.im_ofReal_mul]
        ring
      rw [e]
      exact mul_ne_zero z d
    exact ((smaller d le ax ay z).not_ge (b.2.2 _ ma off)).elim

def brick : AddSubgroup ℂ := (lc 4 Complex.I).range
def stretch (z : ℂ) : ℂ := ((z.re / 4 : ℝ) : ℂ) + z.im * Complex.I

theorem stretch_grid : stretch '' (brick : Set ℂ) = L .square := by
  have act (k : ℤ × ℤ) : stretch (lc 4 Complex.I k) = lc (P .square) (Q .square) k := by
    apply Complex.ext <;> simp [stretch,lc_apply,P,Q]
  ext z
  constructor
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,(act k).symm⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,⟨k,rfl⟩,act k⟩

lemma square_min {w : ℂ} (m : w ∈ L .square) (ne : w ≠ 0) : 1 ≤ ‖w‖ := by
  by_contra! h
  have a := (Complex.abs_re_le_norm w).trans_lt h
  have b := (Complex.abs_im_le_norm w).trans_lt h
  obtain ⟨⟨k,l⟩,rfl⟩ := m
  simp [lc_apply,P,Q,abs_lt] at a b
  norm_cast at a b
  simp [lc_apply,show k = 0 by omega,show l = 0 by omega] at ne

lemma brick_min {w : ℂ} (m : w ∈ brick) (ne : w ≠ 0) (h : ‖w‖ ≤ 1) :
    w = Complex.I ∨ w = -Complex.I := by
  have a := (Complex.abs_re_le_norm w).trans h
  have b := (Complex.abs_im_le_norm w).trans h
  obtain ⟨⟨k,l⟩,rfl⟩ := m
  norm_num [lc_apply,abs_le] at a b
  norm_cast at a b
  have h0 : k = 0 := abs_eq_zero.mp (by have := abs_nonneg k; omega)
  have hl : l = 0 ∨ l = 1 ∨ l = -1 := by omega
  rcases hl with h1|h1|h1 <;> simp_all [lc_apply]

theorem obstruction (f : ℂ → ℂ) (h : Similarity f) :
    f '' (brick : Set ℂ) ≠ L .square := by
  intro im
  obtain ⟨r,hr,w⟩ := h
  have base : f 0 ∈ L .square := by
    change f 0 ∈ (L .square : Set ℂ)
    rw [← im]
    exact mem_image_of_mem f (zero_mem brick)
  have mi : Complex.I ∈ brick := ⟨(0,1),by simp [lc_apply]⟩
  have img : f Complex.I ∈ L .square := by
    change f Complex.I ∈ (L .square : Set ℂ)
    rw [← im]
    exact mem_image_of_mem f mi
  have eq : ‖f Complex.I - f 0‖ = r := by simpa [dist_eq_norm] using w Complex.I 0
  have lo : 1 ≤ r := eq ▸ square_min (sub_mem img base) (norm_pos_iff.mp (eq.symm ▸ hr))
  have pre (u : ℂ) (mu : u ∈ L .square) (nu : ‖u‖ = 1) :
      f 0 + u = f Complex.I ∨ f 0 + u = f (-Complex.I) := by
    have mem : f 0 + u ∈ f '' (brick : Set ℂ) := im.symm ▸ add_mem base mu
    obtain ⟨z,mz,e⟩ := mem
    have ht := w z 0
    rw [e,dist_eq_norm,add_sub_cancel_left,nu,dist_zero_right] at ht
    have nz : z ≠ 0 := by rintro rfl; simp at ht
    have le : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
    rw [← e]
    rcases brick_min mz nz le with eq|eq <;> simp [eq]
  have u : (1:ℂ) ∈ L .square := mem_P _
  have v : Complex.I ∈ L .square := mem_Q _
  have a := pre _ u (norm_one)
  have b := pre _ (neg_mem u) (by simp)
  have c' := pre _ v Complex.norm_I
  have x : (1:ℂ) ≠ -1 := by norm_num
  have y : (1:ℂ) ≠ Complex.I := by intro e; simpa using congrArg Complex.re e
  have z : (-1:ℂ) ≠ Complex.I := by intro e; simpa using congrArg Complex.re e
  have inj := (add_right_injective (f 0))
  rcases a with a|a <;> rcases b with b|b <;> rcases c' with c'|c' <;>
    first | exact x (inj (a.trans b.symm)) | exact y (inj (a.trans c'.symm))
          | exact z (inj (b.trans c'.symm))

theorem certificate (h : Net Γ) :
    (∃ p, Short Γ p ∧ ∃ q, Second Γ p q) ∧
    (∀ p q, Short Γ p → Second Γ p q → Generates (lattice Γ) p q) ∧
    (∀ A ∈ pointGroup Γ, A '' (lattice Γ : Set ℂ) = lattice Γ) ∧
    Finite (pointGroup Γ) ∧
    (∃ m, allowed m ∧ ∀ A, A ∈ pointGroup Γ ∧ dt A = 1 ↔ A ∈ C m) ∧
    stretch '' (brick : Set ℂ) = L .square ∧
    ∀ f, Similarity f → f '' (brick : Set ℂ) ≠ L .square := by
  obtain ⟨p,hp⟩ := h.first
  obtain ⟨n,hn,e⟩ := h.turns
  exact ⟨⟨p,hp,h.next hp.2.1⟩,fun _ _ => shortest_basis,fun _ => part_image,h.parts,
    ⟨n,hn,fun _ => by rw [← e,Point.rotation_half]⟩,stretch_grid,obstruction⟩

end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Nets
