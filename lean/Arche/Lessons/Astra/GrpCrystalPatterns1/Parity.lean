import Arche.Lessons.Astra.GrpCrystalPatterns1.Parallel

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Parity
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Bundles Point Rows Negative Flip Peaks Lattices Residues Catalogue Models Crossings
open Arche.Lessons.Astra.GrpCrystalPatterns1.Positive Arche.Lessons.Astra.GrpCrystalPatterns1.Parallel

abbrev G := Full .square 1 κ 0

def oddLine : Mirror G :=
  ⟨mirrorLift κ Complex.I,(full_iff (kappa_zero (.plain .square))).mpr
    (Or.inr (by rw [lin_mirror,refl_sq κ_sign,mirror_zero,Cong,sub_zero]
                exact ⟨one_mem _,sqI⟩)),
    by rw [lin_mirror,κ_sign],Complex.I/2,by
      rw [mirror_apply,κ_apply,map_div₀,Complex.conj_I,star_two]; ring⟩

lemma ht1 : oddLine.1 0 = Complex.I := mirror_zero _ _

def Lower (a : Mirror G) := ∃ i : ℤ, (a.1 0).im = 2*(i:ℝ)

lemma either (g : Motion) (t : g ∈ G) :
    (lin g = 1 ∨ lin g = κ) ∧ ∃ i : ℤ, (g 0).im = i := by
  rcases (full_iff (kappa_zero (.plain .square))).mp t with ⟨p,h⟩|⟨p,h⟩
  · obtain ⟨_,i,_,v⟩ := sq_coord h
    exact ⟨Or.inl (one_case p),i,v⟩
  · rw [Cong,sub_zero] at h
    obtain ⟨_,i,_,v⟩ := sq_coord h
    have d := (eq_inv_of_mul_eq_one_left (one_case p)).trans (refl_inv κ_sign)
    exact ⟨Or.inr d,i,v⟩

lemma step_parity (a b : Mirror G) (s : Step a b) : Lower a ↔ Lower b := by
  rcases s with ⟨z,f,q⟩|⟨g,t,h⟩
  · have d : a = b := Subtype.ext (Count.stab_inj f q ((Parallel.pure a).1.trans
      (Parallel.pure b).1.symm))
    rw [d]
  · have v := mul_inv_eq_iff_eq_mul.mp h
    have u := congrArg (fun r : Motion => (r 0).im) v
    change ((g*a.1) 0).im = ((b.1*g) 0).im at u
    rw [mul_zero',mul_zero',(Parallel.pure b).1,Complex.add_im,Complex.add_im,κ_apply,
      Complex.conj_im] at u
    obtain ⟨e|e,i,d⟩ := either g t
    · rw [e,LinearIsometryEquiv.coe_one,id,d] at u
      constructor
      · rintro ⟨j,l⟩; refine ⟨i+j,?_⟩; push_cast; linarith
      · rintro ⟨j,l⟩; refine ⟨j-i,?_⟩; push_cast; linarith
    · rw [e,κ_apply,Complex.conj_im,d] at u
      constructor
      · rintro ⟨j,l⟩; refine ⟨i-j,?_⟩; push_cast; linarith
      · rintro ⟨j,l⟩; refine ⟨i-j,?_⟩; push_cast; linarith

lemma separate : border (horizontal .square) ≠ border oddLine := by
  have preserve (a b : Mirror G) (w : Relation.EqvGen Step a b) : Lower a ↔ Lower b := by
    induction w with
    | rel _ _ h => exact step_parity _ _ h
    | refl => exact Iff.rfl
    | symm _ _ _ p => exact p.symm
    | trans _ _ _ _ _ p q => exact p.trans q
  intro t
  have z : Lower (horizontal .square) := ⟨0,by rw [ht0]; simp⟩
  obtain ⟨j,l⟩ := (preserve _ _ (border_eq.mp t)).mp z
  rw [ht1,Complex.I_im] at l
  exact half_nonint j (by linarith)

lemma reduce (a : Mirror G) :
    border a = border (horizontal .square) ∨ border a = border oddLine := by
  obtain ⟨m,u,w⟩ := Parallel.pure a
  obtain ⟨_,j,_,h⟩ := sq_coord w
  have d := imag_form u h
  obtain ⟨i,p|p⟩ := half_part j
  · have mem : (i:ℂ)*Complex.I ∈ lattice G := by
      rw [G,full_lattice (kappa_zero (.plain .square))]; exact mul_int sqI _
    left; symm
    apply shift _ _ (Parallel.pure _).1 m mem
    rw [ht0,d,p,κ_apply,map_mul,map_intCast,Complex.conj_I]
    push_cast; ring
  · have mem : (i:ℂ)*Complex.I ∈ lattice G := by
      rw [G,full_lattice (kappa_zero (.plain .square))]; exact mul_int sqI _
    right; symm
    apply shift _ _ (Parallel.pure _).1 m mem
    rw [ht1,d,p,κ_apply,map_mul,map_intCast,Complex.conj_I]
    push_cast; ring

theorem pm_border : Nat.card (Border pm) = 2 := by
  rw [pm_eq]
  have e : (Set.univ : Set (Border G)) = {border (horizontal .square),border oddLine} := by
    ext y
    simp only [Set.mem_univ,Set.mem_insert_iff,Set.mem_singleton_iff,true_iff]
    induction y using Quotient.inductionOn
    exact reduce _
  rw [← Set.ncard_univ,e,Set.ncard_pair separate]

end Arche.Lessons.Astra.GrpCrystalPatterns1.Parity
