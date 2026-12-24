import Mathlib
import Arche.Lessons.Graphs.Basic

open SimpleGraph Finset
namespace Arche.Lessons.Graphs.Mycielski
open scoped Classical
variable {V : Type} (G : SimpleGraph V)
abbrev New (V : Type) := Option (V ⊕ V)
def old (x : V) : New V := some (.inl x)
def copyV (x : V) : New V := some (.inr x)

def link : New V → New V → Prop
  | none, some (.inr _) | some (.inr _), none => True
  | some (.inl x), some (.inl y)
  | some (.inr x), some (.inl y)
  | some (.inl x), some (.inr y) => G.Adj x y
  | _, _ => False

def M : SimpleGraph (New V) where
  Adj := link G
  symm := by
    constructor
    rintro (_|(_|_)) (_|(_|_)) <;> simp [link,adj_comm]
  loopless := by
    constructor
    rintro (_|(_|_)) <;> simp [link]

def triangleFree := ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z

/-- comb.graphs.mycielski.proof (a), projecting a possible triangle. -/
theorem triangles (h : triangleFree G) : triangleFree (M G) := by
  rintro (_|(_|_)) (_|(_|_)) (_|(_|_)) <;> simp [M,link] <;> apply h

variable [Fintype V]
omit [Fintype V] in
lemma least {n : ℕ} (h : G.Colorable n) : G.chromaticNumber.toNat ≤ n := by
  simpa using ENat.toNat_le_toNat (chromaticNumber_le_iff_colorable.mpr h) (by simp)

lemma extendColour : (M G).chromaticNumber.toNat ≤ G.chromaticNumber.toNat + 1 := by
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  let f : New V → Option (Fin G.chromaticNumber.toNat)
    | none => none
    | some (.inl x) | some (.inr x) => some (c x)
  let d : (M G).Coloring _ := Coloring.mk f (by
    rintro (_|(_|_)) (_|(_|_)) <;> simp [M,link,f] <;> exact fun h => c.valid h)
  simpa using least _ d.colorable

omit [Fintype V] in
lemma saveColour {k : ℕ} (c : (M G).Coloring (Fin k)) :
    G.chromaticNumber.toNat ≤ k - 1 := by
  let w := c none
  let f (x : V) := if c (old x) = w then c (copyV x) else c (old x)
  have avoids (x) : f x ≠ w := by
    unfold f
    split
    · exact c.valid (show (M G).Adj (copyV x) none from trivial)
    · assumption
  let d : G.Coloring {i : Fin k // i ≠ w} := Coloring.mk (fun x => ⟨f x,avoids x⟩) (by
    intro x y a e
    have eq : f x = f y := congrArg Subtype.val e
    have oo := c.valid (show (M G).Adj (old x) (old y) from a)
    have co := c.valid (show (M G).Adj (copyV x) (old y) from a)
    have oc := c.valid (show (M G).Adj (old x) (copyV y) from a)
    unfold f at eq
    split at eq <;> split at eq <;> grind)
  have size : Fintype.card {i : Fin k // i ≠ w} = k - 1 := by
    rw [Fintype.card_subtype_compl (fun i => i = w)]
    simp
  exact (least _ d.colorable).trans_eq size

/-- comb.graphs.mycielski.proof (b), extension and recolouring. -/
theorem increase : (M G).chromaticNumber.toNat = G.chromaticNumber.toNat + 1 := by
  obtain ⟨c⟩ := (M G).colorable_chromaticNumber_of_fintype
  have pos := (c none).isLt
  have a := saveColour G c
  have b := extendColour G
  omega

/-- comb.graphs.mycielski.proof, iteration starting at a singleton. -/
theorem every (k : ℕ) (hk : 1 ≤ k) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      triangleFree H ∧ H.chromaticNumber.toNat = k := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨Unit,inferInstance,⊥,by simp [triangleFree],by simp [chromaticNumber_bot]⟩
  | succ k _ ih =>
    obtain ⟨W,i,H,t,e⟩ := ih
    exact ⟨New W,inferInstance,M H,triangles H t,by rw [increase,e]⟩

/-- comb.graphs.mycielski.proof, the construction and its iteration. -/
theorem construction :
    (triangleFree G → triangleFree (M G)) ∧
    (M G).chromaticNumber.toNat = G.chromaticNumber.toNat + 1 ∧
    ∀ k : ℕ, 1 ≤ k → ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      triangleFree H ∧ H.chromaticNumber.toNat = k :=
  ⟨triangles G,increase G,every⟩
end Arche.Lessons.Graphs.Mycielski
