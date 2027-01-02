import Mathlib

/-! Certificate of `grp.actions.false-equal-stabilisers-same-orbit.witness`. Written in Cursor, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.EqualStabilisers

open MulAction Multiplicative

/-- Trivial action of any group on a two-point set. -/
def trivialBool (G : Type*) [Group G] : MulAction G Bool where
  smul := fun _ x => x
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl

lemma stabilizer_of_fixed {G : Type*} [Group G] [MulAction G Bool]
    (h : ∀ (g : G) (x : Bool), g • x = x) (x : Bool) :
    stabilizer G x = ⊤ := by
  ext g
  simp [mem_stabilizer_iff, h]

lemma orbit_of_fixed {G : Type*} [Group G] [MulAction G Bool]
    (h : ∀ (g : G) (x : Bool), g • x = x) (x : Bool) :
    orbit G x = {x} := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    simp [h]
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact mem_orbit_self x

/-- Quarter-turn of the 3×3 grid, centre at `(1,1)`. -/
def rot : Fin 3 × Fin 3 → Fin 3 × Fin 3
  | (i, j) => (j, i.rev)

abbrev C4 : Type := Multiplicative (ZMod 4)
abbrev Grid : Type := Fin 3 × Fin 3

instance : MulAction C4 Grid where
  smul g p := rot^[ZMod.val (toAdd g)] p
  one_smul := by decide
  mul_smul := by decide

def centre : Grid := (1, 1)
def corner : Grid := (0, 0)
def side : Grid := (0, 1)

lemma stabilizer_centre : stabilizer C4 centre = ⊤ := by
  ext g
  simp [mem_stabilizer_iff]
  revert g; decide

lemma stabilizer_corner : stabilizer C4 corner = ⊥ := by
  ext g
  simp [mem_stabilizer_iff]
  revert g; decide

lemma stabilizer_side : stabilizer C4 side = ⊥ := by
  ext g
  simp [mem_stabilizer_iff]
  revert g; decide

lemma corner_not_orbit_side : corner ∉ orbit C4 side := by
  rintro ⟨g, hg⟩
  revert g hg; decide

lemma orbit_centre : orbit C4 centre = {centre} := by
  ext p
  constructor
  · rintro ⟨g, rfl⟩
    revert g; decide
  · intro hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨1, one_smul _ _⟩

def falseClaim : Prop :=
  ∀ (G : Type) [Group G] (X : Type) [MulAction G X] (x y : X),
    stabilizer G x = stabilizer G y → y ∈ orbit G x

theorem main :
    (∀ (G : Type) [Group G],
      ∃ _ : MulAction G Bool, ∀ (g : G) (x : Bool), g • x = x) ∧
    (∀ (G : Type) [Group G] [MulAction G Bool],
      (∀ (g : G) (x : Bool), g • x = x) →
        stabilizer G false = ⊤ ∧
        stabilizer G true = ⊤ ∧
        orbit G false = ({false} : Set Bool) ∧
        orbit G true = ({true} : Set Bool) ∧
        false ∉ orbit G true ∧
        true ∉ orbit G false) ∧
    stabilizer C4 centre = ⊤ ∧
    stabilizer C4 corner = ⊥ ∧
    stabilizer C4 side = ⊥ ∧
    corner ∉ orbit C4 side ∧
    orbit C4 centre = {centre} ∧
    ¬ falseClaim := by
  refine ⟨?ex, ?triv, stabilizer_centre, stabilizer_corner, stabilizer_side,
    corner_not_orbit_side, orbit_centre, ?neg⟩
  · intro G _
    exact ⟨trivialBool G, fun _ _ => rfl⟩
  · intro G _ _ h
    refine ⟨stabilizer_of_fixed h false, stabilizer_of_fixed h true,
      orbit_of_fixed h false, orbit_of_fixed h true, ?_, ?_⟩
    · rw [orbit_of_fixed h]; decide
    · rw [orbit_of_fixed h]; decide
  · intro hclaim
    have hstab : stabilizer C4 corner = stabilizer C4 side := by
      rw [stabilizer_corner, stabilizer_side]
    obtain ⟨g, hg⟩ := hclaim C4 Grid corner side hstab
    refine corner_not_orbit_side ⟨g⁻¹, ?_⟩
    change g⁻¹ • side = corner
    rw [← hg]
    exact inv_smul_smul g corner

end Arche.Lessons.EasyPieces.EqualStabilisers
