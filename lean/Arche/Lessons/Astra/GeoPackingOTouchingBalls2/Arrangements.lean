import Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Corners
import Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Motion

open Set
open scoped RealInnerProductSpace
namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Arrangements
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Family := Fin 12 → V

def Good (x : Family) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 1/2

def Carries (x y : Family) : Prop :=
  ∃ A : V ≃ₗᵢ[ℝ] V, A '' range x = range y

noncomputable def products (x : Family) : Set ℝ :=
  range fun i : Fin 12 × Fin 12 => ⟪x i.1, x i.2⟫

lemma preserve {x y : Family} (h : Carries x y) (i j : Fin 12) :
    ⟪y i,y j⟫ ∈ products x := by
  obtain ⟨A,hA⟩ := h
  have lift (k : Fin 12) : ∃ l, A (x l) = y k := by
    have hh : y k ∈ A '' range x := hA.symm ▸ (mem_range_self k)
    obtain ⟨_,⟨l,rfl⟩,hl⟩ := hh
    exact ⟨l,hl⟩
  obtain ⟨a,ha⟩ := lift i
  obtain ⟨b,hb⟩ := lift j
  exact ⟨(a,b), by simp [← ha, ← hb]⟩

theorem certificate :
    (∃ x y, Good x ∧ Good y ∧ ¬ Carries x y) ∧
    ∀ L : Set Family, L.Finite → ∃ y, Good y ∧ ∀ x ∈ L, ¬ Carries x y := by
  obtain ⟨x,y,hx,sx,hy,sy,i,j,hij⟩ := Corners.certificate
  constructor
  · refine ⟨x,y,⟨hx,fun a b e => (sx a b e).le⟩,⟨hy,sy⟩,fun h => ?_⟩
    obtain ⟨⟨a,b⟩,hab⟩ := preserve h i j
    have he : ⟪x a,x b⟫ = 1/2 := hab.trans hij
    by_cases e : a = b
    · subst b
      rw [real_inner_self_eq_norm_sq,hx] at he
      norm_num at he
    exact (sx a b e).ne he
  intro L hL
  by_contra! h
  apply Motion.certificate x hx sx
  apply (hL.biUnion (t := products) (fun z _ => finite_range _)).subset
  rintro _ ⟨z,hz,sz,a,b,_,rfl⟩
  obtain ⟨w,hw,he⟩ := h z ⟨hz,fun i j e => (sz i j e).le⟩
  exact mem_biUnion hw (preserve he a b)

end Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Arrangements
