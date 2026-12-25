import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.geo.affine.thales.without-a-ruler`, stated in the section
"Sunlight forgets one direction".

`R` is the subspace of the shifts along the rays and `G` that of the shifts along the ground.
-/

namespace Arche.Developments.WithoutARuler.Claim2

/-- `v ∼ w`: the two shifts differ only by a shift along the rays. -/
def Same {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (R : Submodule K V) (v w : V) :
    Prop := v - w ∈ R

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {R : Submodule K V} {u v w : V}

theorem Same.refl (v : V) : Same R v v := by
  rw [Same, sub_self]
  exact R.zero_mem

theorem Same.symm (h : Same R v w) : Same R w v := by
  rw [Same, ← neg_sub]
  exact R.neg_mem h

theorem Same.trans (h : Same R u v) (h' : Same R v w) : Same R u w := by
  rw [Same, ← sub_add_sub_cancel u v w]
  exact R.add_mem h h'

theorem Same.add {v' w' : V} (h : Same R v w) (h' : Same R v' w') :
    Same R (v + v') (w + w') := by
  rw [Same, add_sub_add_comm]
  exact R.add_mem h h'

theorem Same.smul (t : K) (h : Same R v w) : Same R (t • v) (t • w) := by
  rw [Same, ← smul_sub]
  exact R.smul_mem t h

/-- The proof of the reading: `s' ∼ u' = tu ∼ ts`, and `s' - ts` is along the ground, too. -/
theorem shadow {G : Submodule K V} (hRG : R ⊓ G = ⊥) {s u' s' : V} {t : K} (h : Same R s u)
    (h' : Same R s' u') (hs : s ∈ G) (hs' : s' ∈ G) (hu : u' = t • u) : s' = t • s := by
  have h1 : Same R s' (t • s) := h'.trans (hu ▸ (h.symm.smul t))
  have h2 : s' - t • s ∈ R ⊓ G := ⟨h1, G.sub_mem hs' (G.smul_mem t hs)⟩
  rw [hRG, Submodule.mem_bot] at h2
  exact sub_eq_zero.1 h2

end

/-- The claim `m2`. -/
theorem certificate (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (R G : Submodule K V)
    (hRG : R ⊓ G = ⊥) :
    -- being the same up to `R` is an equivalence relation
    Equivalence (Same R) ∧
    -- that respects sums and multiples
    (∀ v w v' w' : V, Same R v w → Same R v' w' → Same R (v + v') (w + w')) ∧
    (∀ (t : K) (v w : V), Same R v w → Same R (t • v) (t • w)) ∧
    -- the shadows of `u` and `tu` are `s` and `ts`
    (∀ (u s u' s' : V) (t : K), s - u ∈ R → s' - u' ∈ R → s ∈ G → s' ∈ G → u' = t • u →
      s' = t • s) :=
  ⟨⟨Same.refl, Same.symm, Same.trans⟩, fun _ _ _ _ h h' => h.add h', fun t _ _ h => h.smul t,
    fun _ _ _ _ _ h h' hs hs' hu => shadow hRG h h' hs hs' hu⟩

end Arche.Developments.WithoutARuler.Claim2
