import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsArrowsFirst1.Paths

open SimpleGraph

/-- Vertices (i,j) with j < i+d give one path of each size d,d+1,... -/
abbrev Vert (d : ℕ) := {v : ℕ × ℕ // v.2 < v.1 + d}

def paths (d : ℕ) : SimpleGraph (Vert d) where
  Adj x y := x.val.1 = y.val.1 ∧ (x.val.2+1 = y.val.2 ∨ y.val.2+1 = x.val.2)
  symm := ⟨by rintro x y ⟨h,a⟩; exact ⟨h.symm,a.symm⟩⟩
  loopless := ⟨by intro x; simp⟩

/-- Add one to the length of every path, keeping its position in the list. -/
def longer : paths 1 →g paths 2 where
  toFun x := ⟨x.val, by have := x.property; omega⟩
  map_rel' h := h

/-- The path of length i+2 vertices occurs at index i+1 in the other list. -/
def includePath : paths 2 →g paths 1 where
  toFun x := ⟨(x.val.1+1,x.val.2), by have := x.property; dsimp; omega⟩
  map_rel' h := ⟨congrArg (· + 1) h.1,h.2⟩

theorem certificate :
    (∀ {V : Type*} (T : SimpleGraph V), Nonempty ((T →g paths 1) ≃ (T →g paths 2))) ∧
    ¬ Nonempty (paths 1 ≃g paths 2) := by
  constructor
  · intro V T
    have hi : Function.Injective longer := fun x y h => Subtype.ext (congrArg (fun z : Vert 2 => z.val) h)
    have hj : Function.Injective includePath := by
      intro x y h
      have e : (x.val.1+1,x.val.2) = (y.val.1+1,y.val.2) := congrArg Subtype.val h
      simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at e
      exact Subtype.ext (Prod.ext e.1 e.2)
    obtain ⟨a, ha⟩ := Function.Embedding.schroeder_bernstein
      (f := fun f : T →g paths 1 => longer.comp f)
      (g := fun g : T →g paths 2 => includePath.comp g)
      (fun f g h => DFunLike.ext _ _ fun x => hi (DFunLike.congr_fun h x))
      (fun f g h => DFunLike.ext _ _ fun x => hj (DFunLike.congr_fun h x))
    exact ⟨Equiv.ofBijective a ha⟩
  · rintro ⟨e⟩
    let x : Vert 1 := ⟨(0,0),by decide⟩
    have no (y : Vert 1) : ¬ (paths 1).Adj x y := by
      change ¬ (0 = y.val.1 ∧ (0+1 = y.val.2 ∨ y.val.2+1 = 0))
      have := y.property
      omega
    have yes (z : Vert 2) : ∃ w, (paths 2).Adj z w := by
      by_cases hz : z.val.2 = 0
      · exact ⟨⟨(z.val.1,1), by dsimp; omega⟩, rfl, Or.inl (by dsimp; omega)⟩
      · exact ⟨⟨(z.val.1,z.val.2-1), by have := z.property; dsimp; omega⟩,
          rfl, Or.inr (by dsimp; omega)⟩
    obtain ⟨w, hw⟩ := yes (e x)
    obtain ⟨y,rfl⟩ := e.surjective w
    exact no y (e.map_rel_iff.mp hw)

end Arche.Lessons.Astra.ClaimsArrowsFirst1.Paths

