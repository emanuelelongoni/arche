import Arche.Lessons.Astra.GrpCrystalPatterns1.Models

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Papers
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Point Rows Negative Lattices Residues Catalogue Models Arche.Lessons.Astra.GrpCrystalPatterns1.Positive

variable {Γ : Group2} {x y : ℂ} {g : Motion}

lemma proper (h : IsCrystallographic Γ) : ProperlyDiscontinuousSMul Γ ℂ := by
  constructor
  intro K L k t
  obtain ⟨a,u⟩ := k.exists_bound_of_continuousOn (f := fun z : ℂ => z) continuousOn_id
  obtain ⟨b,v⟩ := t.exists_bound_of_continuousOn (f := fun z : ℂ => z) continuousOn_id
  apply ((h.discrete (a+b)).preimage (f := (Subtype.val : Γ → Motion))
    Subtype.val_injective.injOn).subset
  rintro r ⟨_,⟨z,m,rfl⟩,s⟩
  refine ⟨r.2,?_⟩
  calc
    ‖(r:Motion) 0‖ = dist ((r:Motion) 0) 0 := (dist_zero_right _).symm
    _ ≤ dist ((r:Motion) 0) ((r:Motion) z) + dist ((r:Motion) z) 0 := dist_triangle _ _ _
    _ ≤ _ := by
      rw [(r:Motion).isometry.dist_eq,dist_zero_left,dist_zero_right]
      exact add_le_add (u _ m) (v _ s)

lemma separated (h : IsCrystallographic Γ) : T2Space (Paper Γ) := by
  have := proper h
  infer_instance

abbrev p1 := Base .square 1
def plane : Bool → Group2
  | false => p1
  | true => pg

lemma crystal_plane (t : Bool) : IsCrystallographic (plane t) := by
  cases t
  · exact base_crystal (.plain _)
  · exact facts_pg.1

lemma lat (t : Bool) : lattice (plane t) = L .square := by
  cases t
  · exact base_lattice (.plain _)
  · rw [plane,pg_eq,full_lattice glide]

lemma form {t : Bool} (m : g ∈ plane t) :
    (lin g = 1 ∧ g 0 ∈ L .square) ∨ (t = true ∧ lin g = κ ∧ g 0 - 1/2 ∈ L .square) := by
  cases t
  · obtain ⟨p,h⟩ := (base_iff (.plain .square)).mp m
    exact Or.inl ⟨one_case p,h⟩
  · rw [plane,pg_eq] at m
    rcases (full_iff glide).mp m with ⟨p,h⟩|⟨p,h⟩
    · exact Or.inl ⟨one_case p,h⟩
    · exact Or.inr ⟨rfl,(eq_inv_of_mul_eq_one_left (one_case p)).trans (refl_inv κ_sign),h⟩

lemma coords {t : Bool} (m : fold (plane t) x = fold (plane t) y) :
    (∃ i j : ℤ, y.re - x.re = i ∧ y.im - x.im = j) ∨
    (t = true ∧ ∃ i j : ℤ, y.re - x.re = 1/2+i ∧ y.im + x.im = j) := by
  obtain ⟨g,h,rfl⟩ := fold_eq.mp m
  rw [apply_eq g x]
  rcases form h with ⟨p,a⟩|⟨rfl,p,a⟩
  · obtain ⟨i,j,e,f⟩ := sq_coord a
    left; refine ⟨i,j,?_⟩; simp [p,e,f]
  · obtain ⟨i,j,e,f⟩ := sq_coord a
    right; refine ⟨rfl,i,j,?_⟩
    norm_num [p] at e f ⊢
    constructor <;> linarith

lemma shift (t : Bool) (x : ℂ) {v : ℂ} (h : v ∈ L .square) :
    fold (plane t) x = fold (plane t) (v+x) :=
  fold_eq.mpr ⟨tr v,show v ∈ lattice (plane t) by rw [lat]; exact h,tr_apply _ _⟩

lemma glide_move (x : ℂ) :
    fold (plane true) x = fold (plane true) (1/2+conj x) :=
  fold_eq.mpr ⟨mirrorLift κ (1/2),by rw [plane,pg_eq]; exact rev_mem _ _ _ _,rfl⟩

lemma short (i : ℤ) (e : |(i:ℝ)| < 1/2) : i = 0 := by
  have p := abs_lt.mp e
  have u : (-1:ℤ) < i := by exact_mod_cast (show (-1:ℝ) < i by linarith)
  have w : i < 1 := by exact_mod_cast (show (i:ℝ) < 1 by linarith)
  omega

/-- Uniform displacement bound, including the glides. -/
lemma moves {t : Bool} (m : g ∈ plane t) (h : g ≠ 1) (z : ℂ) : 1/2 ≤ dist (g z) z := by
  by_contra! p
  rw [dist_eq_norm] at p
  have r := (Complex.abs_re_le_norm _).trans_lt p
  have u := (Complex.abs_im_le_norm _).trans_lt p
  rw [apply_eq g z] at r u
  rcases form m with ⟨q,a⟩|⟨_,q,a⟩
  · obtain ⟨i,j,e,f⟩ := sq_coord a
    have d : i = 0 := short i (by simpa [q,e] using r)
    have l : j = 0 := short j (by simpa [q,f] using u)
    apply h
    apply motion_ext (q.trans (map_one _).symm)
    change g 0 = 0
    apply Complex.ext <;> simp [e,f,d,l]
  · obtain ⟨i,_,e,_⟩ := sq_coord a
    norm_num [q] at e r
    have s := abs_lt.mp r
    have b : (-1:ℤ) < i := by exact_mod_cast (show (-1:ℝ) < i by linarith)
    have d : i < 0 := by exact_mod_cast (show (i:ℝ) < 0 by linarith)
    omega

end Arche.Lessons.Astra.GrpCrystalPatterns1.Papers
