import Arche.Lessons.Catalogue.Sylow.SharedS08Flags
import Arche.Lessons.CertFour.LinEuclidean.Monomial

noncomputable section
namespace Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat
open Matrix Module Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open scoped MatrixGroups
variable {F : Type*} [Field F] {n : ℕ}

abbrev P (F : Type*) [Field F] : Equiv.Perm (Fin n) →* GL (Fin n) F :=
  Arche.Lessons.CertFour.LinEuclidean.Monomial.P

lemma P_apply (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    (P F w).val i j = if i = w j then 1 else 0 := rfl
lemma P_mul (w v : Equiv.Perm (Fin n)) : P F (w * v) = P F w * P F v :=
  map_mul (P F) w v
lemma P_one : P F (1 : Equiv.Perm (Fin n)) = 1 := map_one (P F)
lemma P_inv (w : Equiv.Perm (Fin n)) : P F w⁻¹ = (P F w)⁻¹ := rfl

def cell (F : Type*) [Field F] (w : Equiv.Perm (Fin n)) : Set (GL (Fin n) F) :=
  {g | ∃ b ∈ B F n, ∃ c ∈ B F n, g = b * P F w * c}
end Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat
