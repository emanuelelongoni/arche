import Arche.Lessons.Astra.ClaimsDevGrpActionsOrbitCountingColourings1.Pairs

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsOrbitCountingColourings1.Beads

variable {n k : ℕ}

abbrev Colour (n k : ℕ) := ZMod n → Fin k

def turn (a : ZMod n) (x : Colour n k) : Colour n k := fun i => x (i + a)
def flipBeads (x : Colour n k) : Colour n k := fun i => x (-i)

def turns (x : Colour n k) := Set.range fun a => turn a x
abbrev Necklace (n k : ℕ) := Set.range (turns (n := n) (k := k))

def neck (x : Colour n k) : Necklace n k := ⟨turns x, x, rfl⟩

lemma same (x y : Colour n k) : neck x = neck y ↔ ∃ a, turn a x = y := by
  constructor
  · intro h
    change y ∈ turns x
    rw [show turns x = turns y from congrArg Subtype.val h]
    exact ⟨0, by ext i; simp [turn]⟩
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b - a, by ext i; simp [turn, add_assoc]⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b + a, by ext i; simp [turn, add_assoc]⟩

lemma reversed (x : Colour n k) : flipBeads '' turns x = turns (flipBeads x) := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨-a, by ext i; simp [turn, flipBeads, add_comm]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨turn (-a) x, ⟨_, rfl⟩, by ext i; simp [turn, flipBeads, add_comm]⟩

def mirror (X : Necklace n k) : Necklace n k :=
  ⟨flipBeads '' X.val, by
    obtain ⟨x, e⟩ := X.property
    exact ⟨flipBeads x, by rw [← e, reversed]⟩⟩

lemma mirror_neck (x : Colour n k) : mirror (neck x) = neck (flipBeads x) :=
  Subtype.ext (reversed x)

lemma twice : Function.Involutive (mirror (n := n) (k := k)) := by
  rintro ⟨_, x, rfl⟩
  change mirror (mirror (neck x)) = neck x
  rw [mirror_neck, mirror_neck]
  congr 1
  ext i
  simp [flipBeads]

def bracelet (X : Necklace n k) : Set (Necklace n k) := {X, mirror X}

lemma dihedral (x y : Colour n k) :
    bracelet (neck x) = bracelet (neck y) ↔
      (∃ a, turn a x = y) ∨ ∃ a, turn a (flipBeads x) = y := by
  rw [← same, ← same, ← mirror_neck]
  constructor
  · intro h
    have mem : neck y ∈ bracelet (neck x) := by rw [h]; exact Set.mem_insert _ _
    exact (Set.mem_insert_iff.mp mem).imp Eq.symm (fun e => (Set.mem_singleton_iff.mp e).symm)
  · rintro (e | e)
    · rw [e]
    · rw [← e]
      simp only [bracelet, twice _]
      exact Set.pair_comm _ _

theorem certificate (n k : ℕ) (hn : 3 ≤ n) (_hk : 1 ≤ k) :
    (∀ x y : Colour n k, bracelet (neck x) = bracelet (neck y) ↔
      (∃ a, turn a x = y) ∨ ∃ a, turn a (flipBeads x) = y) ∧
    Nat.card (Necklace n k) - Nat.card (Set.range (bracelet (n := n) (k := k))) =
      Nat.card (Set.range (fun X : {X : Necklace n k // mirror X ≠ X} => bracelet X.val)) ∧
    (Nat.card (Necklace n k) = Nat.card (Set.range (bracelet (n := n) (k := k))) ↔
      ∀ x : Colour n k, ∃ a, turn a x = flipBeads x) := by
  let : NeZero n := ⟨by omega⟩
  have : Finite (Necklace n k) := Set.finite_range _ |>.to_subtype
  obtain ⟨c, e⟩ := Pairs.count (mirror (n := n) (k := k)) twice
  refine ⟨dihedral, c, e.trans ?_⟩
  constructor
  · intro h x
    exact (same _ _).mp ((h (neck x)).symm.trans (mirror_neck x))
  · rintro h ⟨_, x, rfl⟩
    exact (mirror_neck x).trans ((same _ _).mpr (h x)).symm

end Arche.Lessons.Astra.ClaimsDevGrpActionsOrbitCountingColourings1.Beads
