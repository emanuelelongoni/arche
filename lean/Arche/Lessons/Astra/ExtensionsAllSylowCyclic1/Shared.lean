import Arche.Lessons.Astra.FreeWordsAndRelations1.Models
open Filter Topology
namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Shared
open Arche.Lessons.Astra.FreeWordsAndRelations1.Shared
open Subgroup
variable {G : Type*} [Group G] [Finite G]

structure Valid (m n : ℕ) (r : ℤ) : Prop where
  rel : r ^ n ≡ 1 [ZMOD (m : ℤ)]
  cop : Nat.Coprime m n
  free : Int.gcd m (r - 1) = 1

def Classified (G : Type*) [Group G] :=
  ∃ (m n : ℕ) (_ : NeZero m) (_ : NeZero n) (r : ℤ) (a b : G),
    Valid m n r ∧ Fits m n r a b ∧ commutator G = zpowers a ∧
    Nat.card (commutator G) = m ∧ (commutator G).index = n

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Shared
