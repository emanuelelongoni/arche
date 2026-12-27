import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Count
import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Endpoints
import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Rounding
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.First

open Set Real Mode Endpoints Continuity

lemma bracket {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 83)
    (s : (det a < 0 ∧ 0 < det b) ∨ (det b < 0 ∧ 0 < det a)) :
    ∃ x ∈ Ioo a b, eigen x := by
  have c := continuous_det.mono (Icc_subset_Icc ha.le hb.le)
  have h : 0 ∈ det '' Ioo a b := s.elim (fun q => intermediate_value_Ioo hab c q)
    (fun q => intermediate_value_Ioo' hab c q)
  obtain ⟨x,hx,h⟩ := h
  exact ⟨x,hx,hit (ha.trans hx.1) (hx.2.trans hb) h⟩

/-- The full spectrum below 83, in strictly increasing order. -/
def first (a b c d : ℝ) : Prop :=
  a < b ∧ b < c ∧ c < d ∧ d < 83 ∧
    ∀ x : ℝ, x < 83 → (eigen x ↔ x = a ∨ x = b ∨ x = c ∨ x = d)

theorem certificate :
    ∃ a b c d : ℝ, first a b c d ∧
    |a - 5.035| < 0.0005 ∧ |b - 20.519| < 0.0005 ∧
    |c - 46.346| < 0.0005 ∧ |d - 82.509| < 0.0005 ∧
    |√(a/a) - 1| < 0.0005 ∧ |√(b/a) - 2.019| < 0.0005 ∧
    |√(c/a) - 3.034| < 0.0005 ∧ |√(d/a) - 4.048| < 0.0005 := by
  obtain ⟨a,ha,ea⟩ := bracket (a := 5.034617) (b := 5.034619) (by norm_num) (by norm_num) (by norm_num) (.inr ⟨e2,e1⟩)
  obtain ⟨b,hb,eb⟩ := bracket (a := 20.518650) (b := 20.518652) (by norm_num) (by norm_num) (by norm_num) (.inl ⟨e3,e4⟩)
  obtain ⟨c,hc,ec⟩ := bracket (a := 46.346248) (b := 46.346250) (by norm_num) (by norm_num) (by norm_num) (.inr ⟨e6,e5⟩)
  obtain ⟨d,hd,ed⟩ := bracket (a := 82.508964) (b := 82.508966) (by norm_num) (by norm_num) (by norm_num) (.inl ⟨e7,e8⟩)
  have ab : a < b := by linarith [ha.2,hb.1]
  have bc : b < c := by linarith [hb.2,hc.1]
  have cd : c < d := by linarith [hc.2,hd.1]
  have top : d < 83 := by linarith [hd.2]
  refine ⟨a,b,c,d,⟨ab,bc,cd,top,?_⟩,Rounding.rounding ha hb hc hd⟩
  intro x hx
  constructor
  · intro ex
    rcases lt_trichotomy x a with l|rfl|r
    · exact (Count.noFive ex ea eb ec ed l ab bc cd top).elim
    · exact .inl rfl
    rcases lt_trichotomy x b with l|rfl|s
    · exact (Count.noFive ea ex eb ec ed r l bc cd top).elim
    · exact .inr (.inl rfl)
    rcases lt_trichotomy x c with l|rfl|t
    · exact (Count.noFive ea eb ex ec ed ab s l cd top).elim
    · exact .inr (.inr (.inl rfl))
    rcases lt_trichotomy x d with l|rfl|u
    · exact (Count.noFive ea eb ec ex ed ab bc t l top).elim
    · exact .inr (.inr (.inr rfl))
    · exact (Count.noFive ea eb ec ed ex ab bc cd u hx).elim
  · rintro (rfl|rfl|rfl|rfl) <;> assumption

end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.First
