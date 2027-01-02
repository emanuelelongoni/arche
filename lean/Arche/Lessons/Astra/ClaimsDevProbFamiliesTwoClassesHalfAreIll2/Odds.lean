import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesTwoClassesHalfAreIll2.Odds

def odds (p : ℝ) := p / (1 - p)
def chance (o : ℝ) := o / (1 + o)

theorem conversions :
    (∀ p : ℝ, 0 ≤ p → p < 1 → chance (odds p) = p) ∧
    (∀ o : ℝ, 0 ≤ o → odds (chance o) = o) ∧
    odds (4/5) = 4 ∧ chance (3/5) = 3/8 ∧
    odds (1/11) = 1/10 ∧ 5 * odds (1/11) = 1/2 ∧ chance (5 * odds (1/11)) = 1/3 := by
  refine ⟨?_,?_,by norm_num [odds,chance]⟩
  · intro p _ hp
    have h := sub_pos.mpr hp
    unfold odds chance
    rw [show 1 + p / (1-p) = 1 / (1-p) by field_simp; ring]
    field_simp
  · intro o ho
    unfold odds chance
    rw [show 1 - o / (1+o) = 1 / (1+o) by field_simp; ring]
    field_simp

def groupOdds (ill healthy : ℝ) := odds (ill / (ill + healthy))

/-- Multiplication of the ill and healthy columns by fixed positive
weights preserves the ratio, but can change each separate odds. -/
theorem quotient :
    groupOdds 20 40 = 1/2 ∧
    groupOdds (50-20) (200-40) = 3/16 ∧
    groupOdds 20 40 / groupOdds (50-20) (200-40) = 8/3 ∧
    (∀ a b c d s t : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < s → 0 < t →
      groupOdds (s*a) (t*b) / groupOdds (s*c) (t*d) =
        groupOdds a b / groupOdds c d) ∧
    groupOdds 20 80 ≠ groupOdds 20 40 ∧ groupOdds 30 320 ≠ groupOdds 30 160 := by
  have eq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : groupOdds a b = a/b := by
    unfold groupOdds odds
    rw [show 1 - a / (a+b) = b / (a+b) by field_simp; ring]
    field_simp
  refine ⟨by norm_num [groupOdds, odds],by norm_num [groupOdds, odds],
    by norm_num [groupOdds, odds],?_,by norm_num [groupOdds, odds]⟩
  intro a b c d s t ha hb hc hd hs ht
  rw [eq (s*a) (t*b) (by positivity) (by positivity), eq (s*c) (t*d) (by positivity) (by positivity),
    eq a b ha hb,eq c d hc hd]
  field_simp

end Arche.Lessons.Astra.ClaimsDevProbFamiliesTwoClassesHalfAreIll2.Odds

