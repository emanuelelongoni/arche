import Arche.Lessons.Astra.LevelsAboveTreatises.Lengths
namespace Arche.Lessons.Astra.LevelsAboveTreatises.Exceptional6
open Arche.Lessons.Quivers Arche.Lessons.Quivers.Graphs Moves Lengths
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
abbrev arms : Fin 3 → ℕ := ![1,2,2]
def trace : List (Option (Arm arms) × ℤ) := [
  (none,-1),
  (some ⟨0,⟨0,by decide⟩⟩,-2),
  (some ⟨1,⟨0,by decide⟩⟩,-2),
  (none,-3),
  (some ⟨2,⟨0,by decide⟩⟩,-5),
  (some ⟨2,⟨1,by decide⟩⟩,-6),
  (some ⟨1,⟨1,by decide⟩⟩,-3),
  (some ⟨1,⟨0,by decide⟩⟩,-4),
  (none,-6),
  (some ⟨0,⟨0,by decide⟩⟩,-7),
  (some ⟨2,⟨0,by decide⟩⟩,-7),
  (none,-8),
  (some ⟨1,⟨0,by decide⟩⟩,-10),
  (some ⟨1,⟨1,by decide⟩⟩,-11),
  (none,-2),
  (some ⟨0,⟨0,by decide⟩⟩,-3),
  (some ⟨1,⟨0,by decide⟩⟩,-3),
  (none,-4),
  (some ⟨2,⟨0,by decide⟩⟩,-7),
  (some ⟨2,⟨1,by decide⟩⟩,-8),
  (none,-3),
  (some ⟨0,⟨0,by decide⟩⟩,-4),
  (some ⟨1,⟨0,by decide⟩⟩,-4),
  (none,-5),
  (some ⟨2,⟨0,by decide⟩⟩,-9),
  (none,-4),
  (some ⟨0,⟨0,by decide⟩⟩,-5),
  (some ⟨1,⟨0,by decide⟩⟩,-5),
  (none,-6),
  (some ⟨0,⟨0,by decide⟩⟩,-1),
  (some ⟨1,⟨0,by decide⟩⟩,-1),
  (some ⟨1,⟨1,by decide⟩⟩,-2),
  (some ⟨1,⟨0,by decide⟩⟩,-1),
  (some ⟨2,⟨0,by decide⟩⟩,-1),
  (some ⟨2,⟨1,by decide⟩⟩,-2),
  (some ⟨2,⟨0,by decide⟩⟩,-1)]

theorem listed : Dynkin.OnList (starG arms) := Or.inr (Or.inr (Or.inl (selfIso _)))

theorem verified : valid (starG arms) trace (fun _ => -1) = true := by decide +kernel

theorem certificate : positive (starG arms) = 36 ∧
    Nat.card {x : Option (Arm arms) → ℤ // form (starG arms) x = 1} = 72 := by
  have c : positive (starG arms) = 36 := exceptional arms listed trace verified
  exact ⟨c,by rw [double (good listed),c]⟩
end Arche.Lessons.Astra.LevelsAboveTreatises.Exceptional6

