import Mathlib
noncomputable section
namespace Arche.Lessons.Reflections.Platonic
def pairs (p q : ℤ) := (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨
  (p = 4 ∧ q = 3) ∨ (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3)

variable (p q : ℤ) (hp : 3 ≤ p) (hq : 3 ≤ q)
include hp hq

/-- grp.reflections.platonic.proof (a) -/
theorem five : 1 / (p : ℚ) + 1 / (q : ℚ) > 1/2 ↔ pairs p q := by
  have P : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have Q : 0 < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  have step : 1 / (p : ℚ) + 1 / (q : ℚ) > 1/2 ↔ (p-2)*(q-2) < 4 := by
    field_simp
    constructor <;> intro h
    · have : ((p : ℚ)-2)*(q-2) < 4 := by linarith
      exact_mod_cast this
    · have : ((p : ℚ)-2)*(q-2) < 4 := by exact_mod_cast h
      linarith
  rw [step]
  unfold pairs
  constructor
  · intro h
    have a : p ≤ 5 := by nlinarith
    have b : q ≤ 5 := by nlinarith
    interval_cases p <;> interval_cases q <;> norm_num at *
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

/-- grp.reflections.platonic.proof (b) -/
theorem counts (V E F : ℤ) (_hv : 1 ≤ V) (he : 1 ≤ E) (_hf : 1 ≤ F)
    (a : p*F = 2*E) (b : q*V = 2*E) (c : V-E+F = 2) :
    1/(p : ℚ)+1/(q : ℚ) > 1/2 ∧
    (E : ℚ) = 2*p*q/(2*p+2*q-p*q) ∧ (V : ℚ) = 2*E/q ∧ (F : ℚ) = 2*E/p := by
  have P : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have Q : 0 < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  have H : 0 < (E : ℚ) := by exact_mod_cast (show 0 < E by omega)
  have v : (V : ℚ) = 2*E/q := by
    apply (eq_div_iff Q.ne').2
    rw [mul_comm]; exact_mod_cast b
  have f : (F : ℚ) = 2*E/p := by
    apply (eq_div_iff P.ne').2
    rw [mul_comm]; exact_mod_cast a
  have e : (V : ℚ)-E+F = 2 := by exact_mod_cast c
  rw [v,f] at e
  have d : 1/(q : ℚ)-1/2+1/(p : ℚ) = 1/E := by
    field_simp at e ⊢
    linarith
  refine ⟨by linarith [one_div_pos.mpr H], ?_, v, f⟩
  have pos : 0 < 2*(p : ℚ)+2*q-p*q := by
    have t : 0 < 1/(q : ℚ)-1/2+1/(p : ℚ) := d.symm ▸ one_div_pos.mpr H
    field_simp at t
    linarith
  apply (eq_div_iff pos.ne').2
  field_simp at d
  linarith
/-- grp.reflections.platonic.proof, the five numerical triples in the remarks. -/
theorem triples (V E F : ℤ) (hv : 1 ≤ V) (he : 1 ≤ E) (hf : 1 ≤ F)
    (a : p*F = 2*E) (b : q*V = 2*E) (c : V-E+F = 2) :
    (p,q,V,E,F) ∈ ([(3,3,4,6,4),(3,4,6,12,8),(4,3,8,12,6),
      (3,5,12,30,20),(5,3,20,30,12)] : List (ℤ × ℤ × ℤ × ℤ × ℤ)) := by
  obtain ⟨cond,_,_,_⟩ := counts p q hp hq V E F hv he hf a b c
  rcases (five p q hp hq).mp cond with
    (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num <;> omega
end Arche.Lessons.Reflections.Platonic
