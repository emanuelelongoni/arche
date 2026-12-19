import Arche.Lessons.Balance

namespace Arche.ChainHomotopy

open LinearMap (ker range)
open Submodule.Quotient (mk)

universe u v w

/-- mod.cone.homotopy. Integer degrees with differentials raising degree by one. -/
structure Cochain (R : Type u) [Ring R] where
  X : ℤ → Type v
  [add : ∀ i, AddCommGroup (X i)]
  [modR : ∀ i, Module R (X i)]
  d : ∀ i j, i + 1 = j → X i →ₗ[R] X j
  square : ∀ a i c (p : a + 1 = i) (q : i + 1 = c), (d i c q).comp (d a i p) = 0

attribute [instance] Cochain.add Cochain.modR

variable {R : Type u} [Ring R]

/-- mod.cone.homotopy. The commuting squares used in step 1. -/
structure Morphism (L : Cochain.{u,v} R) (M : Cochain.{u,w} R) where
  f : ∀ i, L.X i →ₗ[R] M.X i
  comm : ∀ i j (p : i + 1 = j), (M.d i j p).comp (f i) = (f j).comp (L.d i j p)

variable {L : Cochain.{u,v} R} {M : Cochain.{u,w} R}

/-- mod.cone.homotopy. The degree-lowering family and the equation used in step 2. -/
structure Homotopy (α β : Morphism L M) where
  h : ∀ i a, a + 1 = i → L.X i →ₗ[R] M.X a
  eqn : ∀ a i c (p : a + 1 = i) (q : i + 1 = c),
    β.f i - α.f i = (M.d a i p).comp (h i a p) + (h c i q).comp (L.d i c q)

/-- mod.cone.homotopy. Existence of a homotopy. -/
def Homotopic (α β : Morphism L M) := Nonempty (Homotopy α β)

section
variable (L : Cochain.{u,v} R) (i : ℤ)

abbrev incoming := L.d (i - 1) i (sub_add_cancel i 1)
abbrev outgoing := L.d i (i + 1) rfl
abbrev cycles := ker (outgoing L i)
abbrev B := Balance.boundaries (incoming L i) (outgoing L i)
  (L.square _ _ _ (sub_add_cancel i 1) rfl)

/-- mod.cone.homotopy. Take the incoming image inside the outgoing kernel. -/
abbrev H := cycles L i ⧸ B L i
end

variable (α : Morphism L M) (i : ℤ)

/-- mod.cone.homotopic-homology.proof, step 1. Use the outgoing square on a cycle. -/
theorem sendsCycles (x : cycles L i) : α.f i x ∈ cycles M i := by
  change outgoing M i (α.f i x) = 0
  calc
    _ = α.f (i + 1) (outgoing L i x) := LinearMap.congr_fun (α.comm i _ rfl) x
    _ = 0 := by rw [show outgoing L i x = 0 from x.property, map_zero]

def onCycles : cycles L i →ₗ[R] cycles M i :=
  ((α.f i).comp (cycles L i).subtype).codRestrict _ (sendsCycles α i)

/-- mod.cone.homotopic-homology.proof, step 1. The incoming square supplies α at k. -/
theorem sendsBoundaries (x : cycles L i) (hx : x ∈ B L i) : onCycles α i x ∈ B M i := by
  obtain ⟨k, hk⟩ := (Balance.memBoundaries _ _ _ x).mp hx
  apply (Balance.memBoundaries _ _ _ _).mpr
  refine ⟨α.f (i - 1) k, ?_⟩
  change incoming M i (α.f (i - 1) k) = α.f i x
  rw [← hk]
  exact LinearMap.congr_fun (α.comm _ _ (sub_add_cancel i 1)) k

/-- mod.cone.homotopic-homology.proof, step 1. Descend the restricted linear map. -/
def induced : H L i →ₗ[R] H M i :=
  (B L i).mapQ (B M i) (onCycles α i) fun x hx => sendsBoundaries α i x hx

def Rule (g : H L i →ₗ[R] H M i) :=
  ∀ x : cycles L i, g (mk x) = mk (onCycles α i x)

/-- mod.cone.homotopic-homology.proof, step 1. Compute on representatives. -/
theorem inducedRule : Rule α i (induced α i) := fun _ => rfl

/-- mod.cone.homotopic-homology.proof, step 1. Representatives determine the map. -/
theorem unique (g : H L i →ₗ[R] H M i) (hg : Rule α i g) : g = induced α i := by
  apply LinearMap.ext
  intro c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact (hg x).trans (inducedRule α i x).symm

variable {α β : Morphism L M}

/-- mod.cone.homotopic-homology.proof, step 2. Evaluate and kill the last term. -/
theorem evaluate (h : Homotopy α β) (x : L.X i) (hx : outgoing L i x = 0) :
    β.f i x - α.f i x = incoming M i (h.h i _ (sub_add_cancel i 1) x) +
      h.h (i + 1) i rfl (outgoing L i x) ∧ h.h (i + 1) i rfl (outgoing L i x) = 0 := by
  refine ⟨LinearMap.congr_fun (h.eqn _ _ _ (sub_add_cancel i 1) rfl) x, ?_⟩
  rw [hx, map_zero]

/-- mod.cone.homotopic-homology.proof, step 3. Exhibit the incoming preimage. -/
theorem boundary (h : Homotopy α β) (x : L.X i) (hx : outgoing L i x = 0) :
    β.f i x - α.f i x = incoming M i (h.h i _ (sub_add_cancel i 1) x) ∧
    β.f i x - α.f i x ∈ range (incoming M i) := by
  obtain ⟨e, last⟩ := evaluate i h x hx
  rw [last, add_zero] at e
  exact ⟨e, _, e.symm⟩

/-- mod.cone.homotopic-homology.proof, step 4. Compare the classes in β minus α order. -/
theorem classes (h : Homotopy α β) : induced α i = induced β i := by
  apply LinearMap.ext
  intro c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [inducedRule α i x, inducedRule β i x]
  symm
  exact (Balance.sameClass _ _ _ (onCycles β i x) (onCycles α i x)).mpr
    (boundary i h x x.property).2

/-- mod.cone.homotopic-homology, part 1 in witness form, with the induced map named. -/
def UniqueInduced (f : Morphism L M) (j : ℤ) :=
  Rule f j (induced f j) ∧ ∀ g, Rule f j g → g = induced f j

/-- mod.cone.homotopic-homology. Step 1 is unconditional, steps 2–3 use a given
homotopy, and step 4 needs only its existence. -/
theorem homotopicSame (α β : Morphism L M) (j : ℤ) :
    (UniqueInduced α j ∧ UniqueInduced β j) ∧
    (∀ (h : Homotopy α β) (x : L.X j), outgoing L j x = 0 →
      β.f j x - α.f j x = incoming M j (h.h j _ (sub_add_cancel j 1) x) ∧
      β.f j x - α.f j x ∈ range (incoming M j)) ∧
    (Homotopic α β → induced α j = induced β j) := by
  refine ⟨⟨⟨inducedRule α j, unique α j⟩, ⟨inducedRule β j, unique β j⟩⟩,
    boundary j, ?_⟩
  rintro ⟨h⟩
  exact classes j h

/-- mod.cone.homotopic-homology.proof, end remark. Step 3 has zero preimage. -/
theorem endAgree [Subsingleton (M.X (i - 1))] (hh : Homotopic α β)
    (x : L.X i) (hx : outgoing L i x = 0) : α.f i x = β.f i x := by
  obtain ⟨h⟩ := hh
  have zero : h.h i _ (sub_add_cancel i 1) x = 0 := Subsingleton.elim _ _
  have e := (boundary i h x hx).1
  rw [zero, map_zero] at e
  exact (sub_eq_zero.mp e).symm

/-- mod.cone.homotopy, relation to mod.cone.inverse. Only h¹ survives in the two squares. -/
theorem twoTerm [Subsingleton (M.X (-1))] [Subsingleton (L.X 2)] (h : Homotopy α β) :
    β.f 0 - α.f 0 = (h.h 1 0 rfl).comp (L.d 0 1 rfl) ∧
    β.f 1 - α.f 1 = (M.d 0 1 rfl).comp (h.h 1 0 rfl) := by
  constructor
  · rw [h.eqn (-1) 0 1 (by decide) rfl]
    apply LinearMap.ext
    intro x
    have e : h.h 0 (-1) (by decide) x = 0 := Subsingleton.elim _ _
    rw [LinearMap.add_apply, LinearMap.comp_apply, e, map_zero, zero_add]
  · rw [h.eqn 0 1 2 rfl rfl]
    apply LinearMap.ext
    intro x
    have e : L.d 1 2 rfl x = 0 := Subsingleton.elim _ _
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, e, map_zero, add_zero]

end Arche.ChainHomotopy
