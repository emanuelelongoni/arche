import Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Shared

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Moments
noncomputable section

open Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Shared

/-- Each row gives the numerator of a node and of its positive weight,
both with denominator Q. Only the finite check below is used to
justify this choice of nodes. -/
def nodes : List (Nat × Nat) :=
  [(99998659053337, 662808285978),
   (99987402444283, 707134211860),
   (99961605972672, 812559867008),
   (99912360679520, 1007395644043),
   (99820263983546, 1317547511052),
   (99647653315281, 1763393965748),
   (99325562016337, 2370628851928),
   (98730929922546, 3176522206570),
   (97648503383781, 4229240321357),
   (95711304251681, 5583528544934),
   (92316148097560, 7294315519781),
   (86523494841948, 9402618036994),
   (77000554836700, 11883790956349),
   (62202177751663, 14538313728709),
   (41102310048618, 16906488296361),
   (14457704912496, 18343714051328)]

def target : Nat → Nat
  | 0 => Q
  | m+1 => Nat.div (Nat.mul (target m) (Nat.add (Nat.mul 2 m) 1)) (Nat.add (Nat.mul 2 m) 2)

def power (r : Nat) : Nat → Nat
  | 0 => Q
  | m+1 => Nat.div (Nat.mul (power r m) (Nat.mul r r)) (Nat.mul Q Q)

local infixr:65 " +ₙ " => Nat.add

def weighted (m : Nat) :=
  Nat.mul 662808285978 (power 99998659053337 m) +ₙ
  Nat.mul 707134211860 (power 99987402444283 m) +ₙ
  Nat.mul 812559867008 (power 99961605972672 m) +ₙ
  Nat.mul 1007395644043 (power 99912360679520 m) +ₙ
  Nat.mul 1317547511052 (power 99820263983546 m) +ₙ
  Nat.mul 1763393965748 (power 99647653315281 m) +ₙ
  Nat.mul 2370628851928 (power 99325562016337 m) +ₙ
  Nat.mul 3176522206570 (power 98730929922546 m) +ₙ
  Nat.mul 4229240321357 (power 97648503383781 m) +ₙ
  Nat.mul 5583528544934 (power 95711304251681 m) +ₙ
  Nat.mul 7294315519781 (power 92316148097560 m) +ₙ
  Nat.mul 9402618036994 (power 86523494841948 m) +ₙ
  Nat.mul 11883790956349 (power 77000554836700 m) +ₙ
  Nat.mul 14538313728709 (power 62202177751663 m) +ₙ
  Nat.mul 16906488296361 (power 41102310048618 m) +ₙ
  Nat.mul 18343714051328 (power 14457704912496 m) +ₙ 0

def test (m : Nat) : Bool :=
  let v := weighted m
  let t := Q * target m
  v ≤ t + Q*3900000 && t ≤ v + Q*3900000

def check : Nat → Bool
  | 0 => test 0
  | m+1 => check m && test (m+1)

theorem same (m : Nat) : weighted m = (nodes.map (fun p => p.2 * power p.1 m)).sum := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem verified : check 10000 = true := by decide +kernel

end
end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Moments
