import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern2.Square

/-- Apply the four-neighbour equation in the drill. Boundary entries vanish. -/
def node (m : ℕ) (f u l r b t : ℝ) : Prop :=
  4*u - (l+r+b+t) = (1/(m:ℝ))^2*f

def system (a b c d : ℝ) :=
  node 3 36 a 0 b 0 c ∧ node 3 36 b a 0 0 d ∧
  node 3 36 c 0 d a 0 ∧ node 3 36 d c 0 b 0

theorem certificate :
    (∀ x, node 2 64 x 0 0 0 0 ↔ x = 4) ∧
    (∀ a b c d, system a b c d ↔ a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2) := by
  constructor
  · intro x
    norm_num [node]
    constructor <;> intro <;> linarith
  intro a b c d
  constructor
  · unfold system node
    rintro ⟨p,q,r,s⟩
    norm_num at p q r s
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  norm_num [system,node]

end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern2.Square
