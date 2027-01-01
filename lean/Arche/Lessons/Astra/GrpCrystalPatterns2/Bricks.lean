import Arche.Lessons.Astra.GrpCrystalPatterns2.Frames
import Arche.Lessons.Astra.GrpCrystalPatterns4.Areas

/-! The square grid and its vertical stretch. A distance similarity would have to
send four nearest neighbours to nearest neighbours in a grid with only two. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Bricks

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared Catalogue Lattices Rows
open Arche.Lessons.Astra.GrpCrystalPatterns4 Stretch Areas
open Frames
open scoped Classical
noncomputable section

abbrev square := Base .square 1
abbrev brick := Stretched square
abbrev longGrid := GridLattice (stretch (P .square)) (stretch (Q .square))

lemma square_mem (g : Motion) : g ∈ square ↔ ∃ z ∈ L .square, g = tr z := by
  rw [Positive.base_iff (.plain .square)]
  constructor
  · exact fun h => ⟨_,h.2,eq_tr (one_case h.1)⟩
  · rintro ⟨z,m,rfl⟩
    simpa using m

lemma brick_mem (g : Motion) : g ∈ brick ↔ ∃ z ∈ longGrid, g = tr z := by
  constructor
  · rintro ⟨a,ma,w⟩
    obtain ⟨z,m,rfl⟩ := (square_mem a).mp ma
    refine ⟨stretch z,(image_lattice stretch _ _ z).mpr m,?_⟩
    ext1 x
    apply stretch.symm.injective
    change stretch.symm (g x) = stretch.symm (stretch z + x)
    rw [map_add,stretch.symm_apply_apply]
    exact (w x).symm
  · rintro ⟨z,m,rfl⟩
    obtain ⟨v,rfl⟩ := stretch.surjective z
    refine ⟨tr v,(square_mem _).mpr ⟨_,(image_lattice stretch _ _ v).mp m,rfl⟩,?_⟩
    intro x
    change v + stretch.symm x = stretch.symm (stretch v + x)
    rw [map_add,stretch.symm_apply_apply]

theorem grid_change :
    image stretch.toEquiv square = image (Equiv.refl ℂ) brick := by
  have act (z : ℂ) : view stretch.toEquiv (tr z) = view (Equiv.refl ℂ) (tr (stretch z)) := by
    funext x
    change stretch (z + stretch.symm x) = stretch z + x
    rw [map_add,stretch.apply_symm_apply]
  ext f
  constructor
  · rintro ⟨g,m,rfl⟩
    obtain ⟨z,h,rfl⟩ := (square_mem g).mp m
    exact ⟨_, (brick_mem _).mpr ⟨_,(image_lattice stretch _ _ z).mpr h,rfl⟩, (act z).symm⟩
  · rintro ⟨g,m,rfl⟩
    obtain ⟨z,h,rfl⟩ := (brick_mem g).mp m
    obtain ⟨v,rfl⟩ := stretch.surjective z
    exact ⟨_, (square_mem _).mpr ⟨_,(image_lattice stretch _ _ v).mp h,rfl⟩, act v⟩

lemma grid_orbits (e : ℂ ≃ ℂ) (h : image e square = image (Equiv.refl ℂ) brick) :
    (fun z => e z - e 0) '' (L .square : Set ℂ) = longGrid := by
  ext u
  have atZero (z v : ℂ) (p : view e (tr z) = view (Equiv.refl ℂ) (tr v)) :
      e z - e 0 = v := by
    have a := congrFun p (e 0)
    simpa [view,sub_eq_iff_eq_add] using a
  constructor
  · rintro ⟨z,m,rfl⟩
    have mem : view e (tr z) ∈ image (Equiv.refl ℂ) brick := by
      rw [← h]; exact ⟨_,(square_mem _).mpr ⟨_,m,rfl⟩,rfl⟩
    obtain ⟨g,mg,w⟩ := mem
    obtain ⟨v,hv,rfl⟩ := (brick_mem g).mp mg
    change e z - e 0 ∈ longGrid
    rw [atZero z v w.symm]
    exact hv
  · intro m
    have mem : view (Equiv.refl ℂ) (tr u) ∈ image e square := by
      rw [h]; exact ⟨_,(brick_mem _).mpr ⟨_,m,rfl⟩,rfl⟩
    obtain ⟨g,mg,w⟩ := mem
    obtain ⟨v,hv,rfl⟩ := (square_mem g).mp mg
    exact ⟨v,hv,atZero v u w⟩

theorem no_similarity (e : ℂ ≃ ℂ) (r : ℝ) (hr : 0 < r)
    (scale : ∀ x y, dist (e x) (e y) = r * dist x y) :
    image e square ≠ image (Equiv.refl ℂ) brick := by
  intro h
  have eq := grid_orbits e h
  let d (z : ℂ) := e z - e 0
  have ld (z : ℂ) : ‖d z‖ = r * ‖z‖ := by simpa [d,dist_eq_norm] using scale z 0
  have mem (z : ℂ) (m : z ∈ L .square) : d z ∈ longGrid := by
    change d z ∈ (longGrid : Set ℂ)
    rw [← eq]; exact ⟨z,m,rfl⟩
  have lr : 1 ≤ r := by
    have a : ‖d 1‖ = r := by rw [ld,norm_one,mul_one]
    rw [← a]
    exact (stretched_min .square (.inl rfl)).2 _ (mem _ sq1) (norm_pos_iff.mp (a.symm ▸ hr))
  have ur : r ≤ 1 := by
    have a : (1:ℂ) ∈ (longGrid : Set ℂ) :=
      ((stretched_square_shortest 1).mpr (.inl rfl)).1
    rw [← eq] at a
    obtain ⟨z,m,hz⟩ := a
    have e1 : d z = 1 := hz
    have ne : z ≠ 0 := by rintro rfl; simp [d] at e1
    have l := mul_le_mul_of_nonneg_left (square_min.2 _ m ne) hr.le
    rwa [mul_one, ← ld, e1, norm_one] at l
  have two (z : ℂ) (m : z ∈ L .square) (l : ‖z‖ = 1) : d z = 1 ∨ d z = -1 :=
    (stretched_square_shortest _).mp ⟨mem _ m, by rw [ld,l,mul_one,le_antisymm ur lr]⟩
  have inj : Function.Injective d := fun _ _ he => e.injective (sub_left_inj.mp he)
  have x : (1:ℂ) ≠ -1 := by norm_num
  have y : (1:ℂ) ≠ Complex.I := by intro a; simpa using congrArg Complex.re a
  have z : (-1:ℂ) ≠ Complex.I := by intro a; simpa using congrArg Complex.re a
  rcases two 1 sq1 norm_one with a|a <;>
    rcases two (-1) (neg_mem sq1) (by simp) with b|b <;>
    rcases two _ sqI Complex.norm_I with c|c <;>
    first | exact x (inj (a.trans b.symm)) | exact y (inj (a.trans c.symm))
          | exact z (inj (b.trans c.symm))

def Comparison : Prop :=
  IsCrystallographic square ∧ IsCrystallographic brick ∧
  (∀ g : Motion, g ∈ square ↔ ∃ i j : ℤ, g = tr (⟨i,j⟩ : ℂ)) ∧
  (∀ g : Motion, g ∈ brick ↔ ∃ i j : ℤ, g = tr (⟨i,4*j⟩ : ℂ)) ∧
  (∀ z, stretch z = (⟨z.re,4*z.im⟩ : ℂ)) ∧
  image stretch.toEquiv square = image (Equiv.refl ℂ) brick ∧ Iso square brick ∧
  (LeastLength (L .square) 1 ∧ (1:ℂ) ∈ L .square ∧ Complex.I ∈ L .square ∧
    ‖(1:ℂ)‖ = 1 ∧ ‖Complex.I‖ = 1 ∧ D 1 Complex.I ≠ 0) ∧
  (LeastLength longGrid 1 ∧ ∀ z, z ∈ longGrid ∧ ‖z‖ = 1 ↔ z = 1 ∨ z = -1) ∧
  ∀ (e : ℂ ≃ ℂ) (r : ℝ), 0 < r → (∀ x y, dist (e x) (e y) = r * dist x y) →
    image e square ≠ image (Equiv.refl ℂ) brick

theorem comparison : Comparison := by
  have cs : IsCrystallographic square := Positive.base_crystal (.plain _)
  have cb : IsCrystallographic brick := (stretch_model cs (by
    intro g m z
    obtain ⟨_,_,rfl⟩ := (square_mem g).mp m
    rw [lin_tr]; rfl)).1
  refine ⟨cs, cb, fun g => ?_, fun g => ?_, fun _ => rfl, grid_change, iso_of_image grid_change,
    ⟨square_min,sq1,sqI,norm_one,Complex.norm_I,D_one⟩,
    ⟨stretched_min .square (.inl rfl),stretched_square_shortest⟩,no_similarity⟩
  · have eval (i j : ℤ) : lc (P .square) (Q .square) (i,j) = ⟨i,j⟩ := by
      apply Complex.ext <;> simp [P,Q,lc_re,lc_im]
    rw [square_mem]
    constructor
    · rintro ⟨_,⟨⟨i,j⟩,rfl⟩,rfl⟩
      exact ⟨i,j,congrArg tr (eval i j)⟩
    · rintro ⟨i,j,rfl⟩
      exact ⟨_,⟨(i,j),eval i j⟩,rfl⟩
  · have eval (i j : ℤ) :
        lc (stretch (P .square)) (stretch (Q .square)) (i,j) = ⟨i,4*j⟩ := by
      apply Complex.ext <;> simp [P,Q,lc_re,lc_im,mul_comm]
    rw [brick_mem]
    constructor
    · rintro ⟨_,⟨⟨i,j⟩,rfl⟩,rfl⟩
      exact ⟨i,j,congrArg tr (eval i j)⟩
    · rintro ⟨i,j,rfl⟩
      exact ⟨_,⟨(i,j),eval i j⟩,rfl⟩

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Bricks
