import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Dozen

open scoped RealInnerProductSpace
open Real
noncomputable section

abbrev Index := Fin 3 × Bool × Bool

def signBit (b : Bool) : ℝ := if b then -1 else 1

/-- The zero coordinate followed cyclically by the two signed coordinates. -/
def raw (t : ℝ) (i : Index) : EuclideanSpace ℝ (Fin 3) :=
  let a := signBit i.2.1
  let b := signBit i.2.2 * t
  ![!₂[0,a,b], !₂[b,0,a], !₂[a,b,0]] i.1

def vec (t : ℝ) (i : Index) := (√(1+t^2))⁻¹ • raw t i

def products (t : ℝ) : Set ℝ :=
  {x | ∃ i j : Index, i ≠ j ∧ ⟪vec t i, vec t j⟫ = x}

def A (t : ℝ) := t/(1+t^2)
def B (t : ℝ) := (t^2-1)/(1+t^2)
def phi := (1+√5)/2

/-- Six cases according to the zero coordinates and the signs. -/
def code (i j : Index) : Fin 6 :=
  if i.1 = j.1 then
    if i.2.1 = j.2.1 then (if i.2.2 = j.2.2 then 0 else 3)
    else (if i.2.2 = j.2.2 then 2 else 1)
  else if j.1 = i.1 + 1 then (if i.2.2 = j.2.1 then 4 else 5)
  else (if i.2.1 = j.2.2 then 4 else 5)

def value (t : ℝ) : Fin 6 → ℝ := ![1, -1, B t, -B t, A t, -A t]

private lemma sg (a b : Bool) : signBit a * signBit b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [signBit]

private lemma normDot (t : ℝ) (i j : Index) :
    ⟪vec t i, vec t j⟫ = ⟪raw t i, raw t j⟫ / (1+t^2) := by
  rw [vec,vec,real_inner_smul_left,real_inner_smul_right, ← mul_assoc, ← mul_inv,
      ← sq, Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_comm]

private lemma same (t : ℝ) (a b c d : Bool) :
    (signBit a * signBit c + signBit b * signBit d * t^2) / (1+t^2) =
    value t (if a = c then (if b = d then 0 else 3) else (if b = d then 2 else 1)) := by
  rw [sg, sg]
  split_ifs <;> simp [value,B] <;> try positivity
  all_goals field_simp; ring

private lemma cross (t : ℝ) (a b : Bool) :
    signBit a * signBit b * t / (1+t^2) = value t (if a = b then 4 else 5) := by
  rw [sg]
  split_ifs <;> simp [value,A,neg_div]

theorem dot (t : ℝ) (i j : Index) :
    ⟪vec t i, vec t j⟫ = value t (code i j) := by
  rw [normDot]
  obtain ⟨i,a,b⟩ := i
  obtain ⟨j,c,d⟩ := j
  fin_cases i <;> fin_cases j <;>
    norm_num [raw, PiLp.inner_apply, Fin.sum_univ_succ, code] <;>
    first | (rw [← same]; ring) | (rw [← cross]; ring)

theorem code_zero : ∀ i j : Index, code i j = 0 ↔ i = j := by decide

theorem unit (t : ℝ) (i : Index) : ‖vec t i‖ = 1 := by
  have e := dot t i i
  rw [real_inner_self_eq_norm_sq, (code_zero i i).mpr rfl] at e
  change ‖vec t i‖ ^ 2 = 1 at e
  nlinarith [norm_nonneg (vec t i)]

theorem counts : ∀ i : Index, ∀ k : Fin 6,
    (Finset.univ.filter fun j => code i j = k).card = if k < 4 then 1 else 4 := by
  decide

theorem witness (t : ℝ) : ∃ i j : Index, i ≠ j ∧ ⟪vec t i, vec t j⟫ = t/(1+t^2) := by
  refine ⟨(0,false,false),(1,false,false),by decide,?_⟩
  rw [dot]; rfl

theorem attained (t : ℝ) :
    products t = {-1, B t, -B t, A t, -A t} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,j,ne,rfl⟩
    rw [dot]
    have h := mt (code_zero i j).mp ne
    generalize code i j = k at *
    fin_cases k <;> simp [value] at *
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨(0,false,false),(0,true,true),by decide,by rw [dot]; rfl⟩
    · exact ⟨(0,false,false),(0,true,false),by decide,by rw [dot]; rfl⟩
    · exact ⟨(0,false,false),(0,false,true),by decide,by rw [dot]; rfl⟩
    · exact witness t
    · exact ⟨(0,false,false),(1,true,false),by decide,by rw [dot]; rfl⟩

theorem greatest {t : ℝ} (h : 1 ≤ t) : IsGreatest (products t) (max (A t) (B t)) := by
  have ha : 0 ≤ A t := by unfold A; positivity
  have hb : 0 ≤ B t := div_nonneg (by nlinarith) (by positivity)
  rw [attained]
  constructor
  · rcases max_choice (A t) (B t) with e|e <;> simp [e]
  · intro x hx
    have := le_max_left (A t) (B t)
    have := le_max_right (A t) (B t)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> linarith

theorem sep {t : ℝ} (h : 1 ≤ t) (k : t ≤ √3) (i j : Index) (ne : i ≠ j) :
    ⟪vec t i, vec t j⟫ ≤ 1/2 := by
  refine ((greatest h).2 ⟨i,j,ne,rfl⟩).trans (max_le ?_ ?_)
  · exact (div_le_iff₀ (by positivity : 0 < 1+t^2)).mpr (by nlinarith [sq_nonneg (t-1)])
  · apply (div_le_iff₀ (by positivity : 0 < 1+t^2)).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem strict {t : ℝ} (h : 1 < t) (k : t < √3) (i j : Index) (ne : i ≠ j) :
    ⟪vec t i, vec t j⟫ < 1/2 := by
  refine ((greatest h.le).2 ⟨i,j,ne,rfl⟩).trans_lt (max_lt ?_ ?_)
  · exact (div_lt_iff₀ (by positivity : 0 < 1+t^2)).mpr (by nlinarith [sq_pos_of_pos (sub_pos.mpr h)])
  · apply (div_lt_iff₀ (by positivity : 0 < 1+t^2)).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

def contacts (t : ℝ) (i : Index) := {j : Index | i ≠ j ∧ ⟪vec t i, vec t j⟫ = 1/2}

private lemma contact_count (t : ℝ) (k : Fin 6)
    (test : ∀ l, value t l = 1/2 ↔ l = k) (i : Index) :
    (contacts t i).ncard = if k < 4 then 1 else 4 := by
  have e : contacts t i = (↑(Finset.univ.filter fun j => code i j = k) : Set Index) := by
    ext j
    simp only [contacts, Set.mem_ofPred, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, dot, test]
    exact and_iff_right_of_imp fun h e => by
      have := (test _).mpr h
      rw [e, (code_zero j j).mpr rfl] at this
      norm_num [value] at this
  rw [e, Set.ncard_coe_finset, counts]

theorem four (i : Index) : (contacts 1 i).ncard = 4 := by
  apply contact_count 1 4 _ i
  intro l
  fin_cases l <;> norm_num [value,A,B]

theorem one (i : Index) : (contacts (√3) i).ncard = 1 := by
  apply contact_count (√3) 2 _ i
  intro l
  have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases l <;> norm_num [value,A,B,this] <;> nlinarith

theorem goldenAB : A phi = 1/√5 ∧ B phi = 1/√5 := by
  have e : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have f : phi^2 = phi+1 := by unfold phi; nlinarith
  have g : phi*√5 = 1+phi^2 := by rw [f]; unfold phi; nlinarith
  have a : A phi = 1/√5 := by unfold A; field_simp; linarith
  exact ⟨a, by unfold B; rw [show phi^2-1 = phi by linarith]; exact a⟩

theorem golden : products phi = {1/√5, -(1/√5), -1} := by
  rw [attained, goldenAB.1, goldenAB.2]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

theorem angle : 63 * π / 180 < arccos (1/√5) := by
  have hp := Real.pi_gt_d2
  have hs : 1/√5 < (45:ℝ)/100 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hc : 1/√5 < cos (63 * π / 180) := by
    rw [show 63 * π / 180 = π/2 - 3*π/20 by ring, Real.cos_pi_div_two_sub]
    refine hs.trans ((show (45:ℝ)/100 < 3*π/20 - (3*π/20)^3/6 from ?_).trans
      (Real.sin_gt_sub_cube (by positivity)))
    have hh : (3*π/20)^3 ≤ (48/100 : ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d2]) _
    linarith
  have ha := Real.arccos_lt_arccos (by linarith [show (0:ℝ) ≤ 1/√5 by positivity]) hc (Real.cos_le_one _)
  rwa [Real.arccos_cos (by positivity) (by linarith)] at ha

/-- m2, the entire motion of the dozen and its three special parameters. -/
theorem certificate :
    Fintype.card Index = 12 ∧
    (∀ t : ℝ, 1 ≤ t → t ≤ √3 →
      (∀ i, ‖vec t i‖ = 1) ∧ (∀ i j, i ≠ j → ⟪vec t i, vec t j⟫ ≤ 1/2) ∧
      IsGreatest (products t) (max (A t) (B t))) ∧
    (∀ t : ℝ, 1 < t → t < √3 → ∀ i j, i ≠ j → ⟪vec t i, vec t j⟫ < 1/2) ∧
    (∀ i, (contacts 1 i).ncard = 4) ∧ (∀ i, (contacts (√3) i).ncard = 1) ∧
    1 < phi ∧ phi < √3 ∧ IsGreatest (products phi) (1/√5) ∧
    63 * π / 180 < arccos (1/√5) := by
  have hp : 1 < phi := by
    unfold phi
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  refine ⟨by decide, fun t h k => ⟨unit t, sep h k, greatest h⟩,
    fun _ => strict, four, one, hp, ?_, ?_, angle⟩
  · have e : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have f : phi^2 = phi+1 := by unfold phi; nlinarith
    have g : phi < 2 := by unfold phi; nlinarith
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  · simpa only [goldenAB.1, goldenAB.2, max_self] using greatest hp.le

end
end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Dozen
