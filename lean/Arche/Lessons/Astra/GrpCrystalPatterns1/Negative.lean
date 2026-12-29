import Arche.Lessons.Astra.GrpCrystalPatterns1.Positive

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Negative
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Point Lattices Arche.Lessons.Astra.GrpCrystalPatterns1.Positive

variable {b : Grid} {n : ℕ} {σ A : Orth} {x : ℂ} {g : Motion}

lemma conjugate (s : dt σ = -1) (a : dt A = 1) : σ * A * σ⁻¹ = A⁻¹ := by
  obtain ⟨u,hu⟩ := refl_form s
  obtain ⟨v,rfl⟩ : ∃ v, A = rotation v := by
    rcases rot_or_refl A with l|r
    · exact l.2
    · linarith [r.1]
  have uu : (u:ℂ)*conj (u:ℂ) = 1 := by rw [Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]
  rw [refl_inv s,← map_inv]
  ext1 z
  rw [mul_app,mul_app,hu,hu]
  change (u:ℂ)*conj ((v:ℂ)*((u:ℂ)*conj z)) = ((v⁻¹:Circle):ℂ)*z
  rw [map_mul,map_mul,starRingEnd_self_apply,Circle.coe_inv_eq_conj]
  linear_combination conj (v:ℂ) * z * uu

lemma normalizes (e : Admissible b n σ x) (p : g ∈ Base b n) :
    mirrorLift σ x * g * (mirrorLift σ x)⁻¹ ∈ Base b n := by
  obtain ⟨v,u⟩ := (base_iff e.fits).mp p
  let y := mirrorLift σ x
  have act : lin (y*g*y⁻¹) = (lin g)⁻¹ := by
    rw [map_mul,map_mul,map_inv,show lin y = σ from lin_mirror _ _]
    exact conjugate e.neg (pos_sign e.fits.pos v)
  apply (base_iff e.fits).mpr
  refine ⟨by rw [act]; exact inv_mem v,?_⟩
  have id : (y*g*y⁻¹) (y 0) = (y*g) 0 := by
    rw [← Count.mul_app',inv_mul_cancel_right]
  rw [apply_eq (y*g*y⁻¹),act,mul_zero' y,show lin y = σ from lin_mirror _ _,
    show y 0 = x from mirror_zero _ _] at id
  have eq : (y*g*y⁻¹) 0 = (x - (lin g)⁻¹ x) + σ (g 0) := by
    rw [show (y*g*y⁻¹) 0 = x+σ (g 0)-(lin g)⁻¹ x from eq_sub_of_add_eq' id]
    abel
  rw [eq]
  exact add_mem (peak e.fits (inv_mem v) e.peak) (e.stable _ u)

lemma square (e : Admissible b n σ x) :
    mirrorLift σ x * mirrorLift σ x ∈ Base b n := by
  rw [base_iff e.fits,map_mul,lin_mirror,refl_sq e.neg,mul_zero',lin_mirror,mirror_zero]
  exact ⟨one_mem _,e.square⟩

def twice {G : Type*} [Group G] (H : Subgroup G) (y : G)
    (norms : ∀ ⦃g⦄, g ∈ H → y*g*y⁻¹ ∈ H) (sq : y*y ∈ H) : Subgroup G where
  carrier := {g | g ∈ H ∨ ∃ h ∈ H, g = h*y}
  one_mem' := Or.inl (one_mem _)
  mul_mem' {g h} ug uh := by
    rcases ug with a | ⟨r,a,rfl⟩ <;> rcases uh with b | ⟨s,b,rfl⟩
    · exact Or.inl (mul_mem a b)
    · exact Or.inr ⟨_,mul_mem a b,by group⟩
    · exact Or.inr ⟨_,mul_mem a (norms b),by group⟩
    · exact Or.inl (by
        rw [show r*y*(s*y) = r*(y*s*y⁻¹)*(y*y) by group]
        exact mul_mem (mul_mem a (norms b)) sq)
  inv_mem' {g} ug := by
    rcases ug with a | ⟨r,a,rfl⟩
    · exact Or.inl (inv_mem a)
    · exact Or.inr ⟨_,mul_mem (inv_mem sq) (norms (inv_mem a)),by group⟩

lemma cases_full (e : Admissible b n σ x) :
    g ∈ Full b n σ x ↔ g ∈ Base b n ∨ ∃ h ∈ Base b n, g = h*mirrorLift σ x := by
  constructor
  · have sub : Full b n σ x ≤ twice (Base b n) (mirrorLift σ x) (fun {_} => normalizes e) (square e) := by
      rw [Full,Subgroup.closure_le]
      intro h t
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at t
      rcases t with rfl|rfl|rfl|rfl
      · exact Or.inl (tr_base (mem_P _) _)
      · exact Or.inl (tr_base (mem_Q _) _)
      · exact Or.inl (rot_base _ _)
      · exact Or.inr ⟨1,one_mem _,(one_mul _).symm⟩
    exact fun m => sub m
  · rintro (a|⟨h,a,rfl⟩)
    · exact base_le _ _ _ _ a
    · exact mul_mem (base_le _ _ _ _ a) (rev_mem _ _ _ _)

lemma half_full (e : Admissible b n σ x) : half (Full b n σ x) = Base b n := by
  ext g
  constructor
  · rintro ⟨a,(s : sgn g = 1)⟩
    rcases (cases_full e).mp a with h|⟨h,hh,rfl⟩
    · exact h
    · have r : sgn (mirrorLift σ x) = -1 := by change dt _ = _; rw [lin_mirror,e.neg]
      rw [map_mul,base_sign e.fits hh,r] at s
      norm_num at s
  · exact fun a => ⟨base_le _ _ _ _ a,base_sign e.fits a⟩

lemma full_lattice (e : Admissible b n σ x) : lattice (Full b n σ x) = L b := by
  rw [← lattice_half,half_full e,base_lattice e.fits]

lemma full_point (e : Admissible b n σ x) : PointData (Full b n σ x) n :=
  describe e.fits.pos ⟨_,rev_mem b n σ x,lin_mirror _ _⟩ e.neg
    (by rw [half_full e,base_point e.fits])

lemma full_crystal (e : Admissible b n σ x) : IsCrystallographic (Full b n σ x) := by
  obtain ⟨fin,R,h⟩ := base_crystal e.fits
  refine ⟨fun r => ?_,R,fun z => ?_⟩
  · let y := mirrorLift σ x
    have j := (fin r).union ((fin (r+‖x‖)).image (fun a => a*y))
    apply j.subset
    rintro g ⟨m,l⟩
    rcases (cases_full e).mp m with a|⟨p,hp,rfl⟩
    · exact Or.inl ⟨a,l⟩
    · refine Or.inr ⟨p,⟨hp,?_⟩,rfl⟩
      have b := dist_triangle (p 0) (p x) 0
      rw [AffineIsometryEquiv.dist_map,dist_zero_left,dist_zero_right,dist_zero_right] at b
      rw [Count.mul_app',mirror_zero] at l
      linarith
  · obtain ⟨g,u,v⟩ := h z
    exact ⟨g,base_le _ _ _ _ u,v⟩

/-- For each linear part the translation vector is in one coset.
In the reversing half this is x + L, since the rotation fixes x modulo L. -/
theorem full_iff (e : Admissible b n σ x) :
    g ∈ Full b n σ x ↔ (lin g ∈ C n ∧ g 0 ∈ L b) ∨ (lin g * σ ∈ C n ∧ Cong b (g 0) x) := by
  rw [cases_full e,base_iff e.fits]
  apply or_congr_right
  constructor
  · rintro ⟨a,u,rfl⟩
    obtain ⟨p,l⟩ := (base_iff e.fits).mp u
    rw [map_mul,lin_mirror,mul_assoc,refl_sq e.neg,mul_one,mul_zero',mirror_zero,
      Cong,add_sub_assoc]
    exact ⟨p,add_mem l (Cong.symm (peak e.fits p e.peak))⟩
  · rintro ⟨p,l⟩
    let y := mirrorLift σ x
    let a := g * y⁻¹
    have d : lin a ∈ C n := by
      unfold a y; rw [map_mul,map_inv,lin_mirror,refl_inv e.neg]; exact p
    have eq : a*y = g := inv_mul_cancel_right _ _
    refine ⟨a,(base_iff e.fits).mpr ⟨d,?_⟩,eq.symm⟩
    have w := mul_zero' a y
    rw [eq,show y 0 = x from mirror_zero _ _] at w
    rw [show a 0 = (g 0-x)+(x-lin a x) by rw [w]; abel]
    exact add_mem l (peak e.fits d e.peak)

end Arche.Lessons.Astra.GrpCrystalPatterns1.Negative
