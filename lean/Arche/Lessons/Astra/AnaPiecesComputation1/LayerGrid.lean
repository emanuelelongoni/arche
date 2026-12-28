import Mathlib

namespace Arche.Lessons.Astra.AnaPiecesComputation1.LayerGrid
noncomputable section

def cell (ε h : ℝ) (U V : ℕ → ℝ) (i : ℕ) :=
  let d := (U (i+1)-U i)/h
  ε*d*((V (i+1)-V i)/h)*h + (d-1)*(h/2)*(V i+V (i+1))

def weak (ε h : ℝ) (m : ℕ) (U : ℕ → ℝ) : Prop :=
  U 0 = 0 ∧ U m = 0 ∧ ∀ V : ℕ → ℝ, V 0 = 0 → V m = 0 →
    ∑ i ∈ Finset.range m, cell ε h U V i = 0

def delta (h : ℝ) (U : ℕ → ℝ) (i : ℕ) := ((i+1:ℕ):ℝ)*h - U (i+1) - (i*h-U i)

def Claims (ε h : ℝ) (m : ℕ) (U : ℕ → ℝ) : Prop :=
  (∀ i : ℕ, i+1 < m →
    -(ε/h)*(U (i+2)-2*U (i+1)+U i) + (U (i+2)-U i)/2 = h) ∧
  (h = 2*ε → ∀ j < m, U j = j*h) ∧
  (h ≠ 2*ε →
    let q := (2*ε+h)/(2*ε-h)
    1 < |q| ∧ q^m ≠ 1 ∧
    (∀ j ≤ m, U j = j*h - (q^j-1)/(q^m-1)) ∧
    (∀ i < m, delta h U i = q^i * (q-1)/(q^m-1))) ∧
  (2*ε < h → ∀ i : ℕ, i+1 < m → delta h U i * delta h U (i+1) < 0) ∧
  (h < 2*ε → ∀ i < m, 0 < delta h U i)

private lemma recurrence {ε h : ℝ} {m : ℕ} {U : ℕ → ℝ} (hh : 0 < h)
    (hw : weak ε h m U) (i : ℕ) (hi : i+1 < m) :
    -(ε/h)*(U (i+2)-2*U (i+1)+U i) + (U (i+2)-U i)/2 = h := by
  let V (j : ℕ) : ℝ := if j = i+1 then 1 else 0
  have e := hw.2.2 V (by simp [V]) (by simp [V,hi.ne'])
  have e' : ∑ j ∈ ({i,i+1} : Finset ℕ), cell ε h U V j = 0 := by
    refine (Finset.sum_subset (s₂ := Finset.range m) ?_ ?_).trans e
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]
      omega
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [cell,V,hj.1,hj.2]
  simp [cell,V] at e'
  field_simp at e' ⊢
  linarith

private lemma solve {ε h : ℝ} {m : ℕ} {U : ℕ → ℝ}
    (he : 0 < ε) (hh : 0 < h) (hm : 2 ≤ m) (mh : m*h = 1)
    (hw : weak ε h m U) : Claims ε h m U := by
  let d (i : ℕ) := i*h - U i
  have d0 : d 0 = 0 := by simp [d, hw.1]
  have dm : d m = 1 := by simp [d, hw.2.1,mh]
  have recd (i : ℕ) (hi : i+1 < m) :
      (2*ε-h)*(d (i+2)-d (i+1)) = (2*ε+h)*(d (i+1)-d i) := by
    have a := recurrence hh hw i hi
    field_simp at a
    unfold d
    push_cast
    linarith
  refine ⟨recurrence hh hw, ?_, ?_⟩
  · intro eq
    have hd (i : ℕ) (hi : i < m) : d i = 0 := by
      induction i with
      | zero => exact d0
      | succ i ih =>
        have e := recd i hi
        rw [show 2*ε-h = 0 by linarith, zero_mul, ih (by omega)] at e
        exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (by positivity))
    intro i hi
    exact (sub_eq_zero.mp (hd i hi)).symm
  by_cases ht : h = 2*ε
  · exact ⟨fun h => (h ht).elim, fun h => (by linarith), fun h => (by linarith)⟩
  let q := (2*ε+h)/(2*ε-h)
  have hn : 2*ε-h ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have plus (hp : h < 2*ε) : 1 < q :=
    (lt_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  have minus (hp : 2*ε < h) : q < -1 :=
    (div_lt_iff_of_neg (sub_neg.mpr hp)).mpr (by linarith)
  have aq : 1 < |q| := by
    rcases lt_or_gt_of_ne ht with h|h
    · exact (plus h).trans_le (le_abs_self _)
    · linarith [minus h,neg_le_abs q]
  have q1 : q-1 ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e,abs_one] at aq; exact lt_irrefl _ aq)
  have q0 : q ≠ 0 := by intro e; rw [e,abs_zero] at aq; linarith
  have first (i : ℕ) (hi : i < m) : d (i+1) = q*d i + d 1 := by
    induction i with
    | zero => simp [d0]
    | succ i ih =>
      have e : d (i+2)-d (i+1) = q*(d (i+1)-d i) := by
        unfold q
        field_simp
        linarith only [recd i hi]
      linarith only [e,ih (by omega)]
  have expr (i : ℕ) (hi : i ≤ m) : (q-1)*d i = (q^i-1)*d 1 := by
    induction i with
    | zero => simp [d0]
    | succ i ih =>
      rw [first i (by omega), pow_succ]
      linear_combination q * ih (by omega)
  have endval := expr m le_rfl
  rw [dm, mul_one] at endval
  have qm : q^m-1 ≠ 0 := by
    intro e
    apply q1
    rw [endval,e,zero_mul]
  have val (i : ℕ) (hi : i ≤ m) : d i = (q^i-1)/(q^m-1) := by
    apply mul_left_cancel₀ q1
    rw [expr i hi, endval]
    field_simp
  have diff (i : ℕ) (hi : i < m) : delta h U i = q^i*(q-1)/(q^m-1) := by
    change d (i+1) - d i = _
    rw [val (i+1) hi, val i hi.le, pow_succ]
    ring
  refine ⟨fun _ => ⟨aq,sub_ne_zero.mp qm,?_,diff⟩,?_,?_⟩
  · intro i hi
    rw [← val i hi]
    unfold d
    ring
  · intro hp i hi
    have e : delta h U (i+1) = q * delta h U i := by
      rw [diff _ hi, diff i (by omega), pow_succ]; ring
    have z : delta h U i ≠ 0 := by
      rw [diff i (by omega)]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ q0) q1) qm
    rw [e,mul_left_comm,← sq]
    exact mul_neg_of_neg_of_pos (by linarith [minus hp]) (sq_pos_of_ne_zero z)
  · intro hp i hi
    rw [diff i hi]
    have hq := plus hp
    exact div_pos (mul_pos (pow_pos (by linarith) _) (sub_pos.mpr hq))
      (sub_pos.mpr (one_lt_pow₀ hq (by omega)))

theorem grid (ε : ℝ) (he : 0 < ε) (m : ℕ) (hm : 2 ≤ m) (U : ℕ → ℝ)
    (hw : weak ε (1/m) m U) : Claims ε (1/m) m U := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact solve he (by positivity) hm (by field_simp) hw

end
end Arche.Lessons.Astra.AnaPiecesComputation1.LayerGrid
