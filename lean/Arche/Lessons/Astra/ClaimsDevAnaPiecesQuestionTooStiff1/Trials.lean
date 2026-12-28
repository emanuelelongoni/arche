import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Shared
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Trials
open Set
noncomputable section
open Shared
def p : Poly := [(73606101/1000000000,0,0),
  (-61461714/1000000000,0,2),
  (-14063903/1000000000,0,4),
  (2028729/1000000000,0,6),
  (-109213/1000000000,0,8),
  (-61461714/1000000000,2,0),
  (54076414/1000000000,2,2),
  (30780884/1000000000,2,4),
  (-23504797/1000000000,2,6),
  (109213/1000000000,2,8),
  (-14063903/1000000000,4,0),
  (30780884/1000000000,4,2),
  (-38193049/1000000000,4,4),
  (21476068/1000000000,4,6),
  (2028729/1000000000,6,0),
  (-23504797/1000000000,6,2),
  (21476068/1000000000,6,4),
  (-109213/1000000000,8,0),
  (109213/1000000000,8,2)]

def q : Poly := [(125000000/1000000000,1,1),
  (41955784/1000000000,1,3),
  (10382826/1000000000,1,5),
  (-8816431/1000000000,1,7),
  (274751/1000000000,1,9),
  (-41955784/1000000000,3,1),
  (-8416297/1000000000,3,5),
  (14889884/1000000000,3,7),
  (-10382826/1000000000,5,1),
  (8416297/1000000000,5,3),
  (8816431/1000000000,7,1),
  (-14889884/1000000000,7,3),
  (-274751/1000000000,9,1)]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

lemma boundary : zeroTrace p := by
  rintro ⟨x,y⟩ h
  change x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1 at h
  rcases h with rfl|rfl|rfl|rfl <;> norm_num [ev,p] <;> ring

lemma lower : (35142/1000000:ℚ) ≤
    2 * dot p one - dot (dx p) (dx p) - dot (dy p) (dy p) := by decide +kernel

lemma upper : dot (base ++ dy q) (base ++ dy q) + dot (dx q) (dx q) < (35145/1000000:ℚ) := by
  decide +kernel
end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Trials
