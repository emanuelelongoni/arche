import Arche.Lessons.Astra.ClassificationOrder1.Branch
import Arche.Lessons.Astra.ClassificationOrder1.Centre


namespace Arche.Lessons.Astra.ClassificationOrder1.Central

open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ Subgroup
variable {G : Type*} [Group G]
theorem certificate (n : Nat.card G = 8) (nc : ¬ Comm G) : Shared.Nonabelian G :=
  Branch.conclude n (Centre.core n nc)

end Arche.Lessons.Astra.ClassificationOrder1.Central
