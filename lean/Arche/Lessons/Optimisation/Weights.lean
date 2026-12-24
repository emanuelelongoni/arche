import Mathlib
namespace Arche.Lessons.Optimisation.Weights
noncomputable section
open Finset Real
-- Use the set representation for extrema on a compact subset of the function space.
set_option linter.deprecated false
lemma quadratic {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1-x+x^2/2 := by
  let f := fun t : ℝ => 1-t+t^2/2-exp (-t)
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => -1+t+exp (-t))
      (convex_Ici _) (by unfold f; fun_prop)
    · intro t _
      have h := hasDerivAt_id' t
      have u := ((h.const_sub 1).add ((h.pow 2).div_const 2)).sub h.neg.exp
      apply HasDerivAt.hasDerivWithinAt
      convert u using 1
      simp
    · intro t _
      linarith [one_sub_le_exp_neg t]
  have h := mono (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) (show x ∈ Set.Ici 0 from hx) hx
  simp [f] at h
  linarith

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def w (η : ℝ) (c : I → ℝ) (i : I) := exp (-η*c i)
def W (η : ℝ) (c : I → ℝ) := ∑ i, w η c i
def prob (η : ℝ) (c : I → ℝ) (i : I) := w η c i / W η c
def mix (p v : I → ℝ) := ∑ i, p i * v i
def cost (l : ℕ → I → ℝ) (t : ℕ) (i : I) := ∑ k ∈ range t, l k i
def own (η : ℝ) (l : ℕ → I → ℝ) (t : ℕ) := mix (prob η (cost l t)) (l t)

lemma positive (η : ℝ) (c : I → ℝ) : 0 < W η c :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty
lemma mass (η : ℝ) (c : I → ℝ) : ∑ i, prob η c i = 1 := by
  unfold prob
  rw [← sum_div]
  exact div_self (positive η c).ne'

lemma roundBound {η : ℝ} (he : 0 < η) (l : ℕ → I → ℝ) (t : ℕ)
    (hl : ∀ i, l t i ∈ Set.Icc (0 : ℝ) 1) :
    W η (cost l (t+1)) ≤ W η (cost l t) * exp (-η*own η l t+η^2/2) := by
  let c := cost l t
  let p := prob η c
  have pos := positive η c
  have ratio : W η (cost l (t+1)) / W η c = ∑ i, p i * exp (-(η*l t i)) := by
    unfold W
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    change exp (-η*cost l (t+1) i) / W η c = w η c i / W η c * _
    rw [show cost l (t+1) i = c i + l t i from sum_range_succ _ _,mul_add,exp_add]
    unfold w
    ring
  rw [mul_comm,← div_le_iff₀ pos,ratio]
  calc
    _ ≤ ∑ i, p i * (1-η*l t i+η^2/2) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (exp_pos _).le pos.le)
      apply (quadratic (mul_nonneg he.le (hl i).1)).trans
      have h := pow_le_pow_left₀ (hl i).1 (hl i).2 2
      rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg η)]
    _ = -η*own η l t+η^2/2+1 := by
      have u : ∑ i, p i = 1 := mass η c
      change _ = -η*(∑ i, p i*l t i)+η^2/2+1
      calc
        _ = ∑ i, (-η*(p i*l t i)+(η^2/2+1)*p i) := sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,u]; ring
    _ ≤ _ := add_one_le_exp _

/-- ana.optimisation.weights.proof, comparison with every expert. -/
theorem regret {η : ℝ} (he : 0 < η) (l : ℕ → I → ℝ)
    (hl : ∀ t i, l t i ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) (i : I) :
    ∑ t ∈ range T, own η l t ≤ cost l T i + log (Fintype.card I)/η + η*T/2 := by
  have total (k : ℕ) : W η (cost l k) ≤ (Fintype.card I : ℝ) *
      exp (-η*(∑ t ∈ range k, own η l t)+η^2*k/2) := by
    induction k with
    | zero => simp [W,w,cost]
    | succ k ih =>
      apply (roundBound he l k (hl k)).trans
      apply (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans
      rw [mul_assoc,← exp_add,sum_range_succ,Nat.cast_succ]
      exact le_of_eq (by congr 2; ring_nf)
  have lo : exp (-η*cost l T i) ≤ W η (cost l T) :=
    single_le_sum (f := w η (cost l T)) (fun _ _ => (exp_pos _).le) (mem_univ i)
  have u := log_le_log (exp_pos _) (lo.trans (total T))
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_exp] at u
  field_simp
  linarith

/-- ana.optimisation.weights.proof, optimal learning rate. -/
theorem tuned (hn : 2 ≤ Fintype.card I) (l : ℕ → I → ℝ)
    (hl : ∀ t i, l t i ∈ Set.Icc (0 : ℝ) 1) {T : ℕ} (ht : 0 < T) (i : I) :
    let η := √(2*log (Fintype.card I)/T)
    ∑ t ∈ range T, own η l t ≤ cost l T i + √(2*T*log (Fintype.card I)) := by
  let a := log (Fintype.card I)
  have ha : 0 < a := log_pos (by exact_mod_cast (show 1 < Fintype.card I by omega))
  let η := √(2*a/T)
  have he : 0 < η := by unfold η; positivity
  have sq : η^2 = 2*a/T := sq_sqrt (by positivity)
  have eq : a/η = η*T/2 := by field_simp; nlinarith [(eq_div_iff (by positivity)).mp sq]
  have rt : √(2*T*a) = η*T := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity),mul_pow,sq]
    field_simp
  apply (regret he l hl T i).trans
  change cost l T i + a/η + η*T/2 ≤ cost l T i + √(2*T*a)
  rw [eq,rt]; linarith

def upper (M : I → J → ℝ) (p : I → ℝ) :=
  univ.sup' univ_nonempty fun j => mix p (fun i => M i j)
def lower (M : I → J → ℝ) (q : J → ℝ) :=
  univ.inf' univ_nonempty fun i => mix q (M i)

lemma weak (M : I → J → ℝ) {p : I → ℝ} {q : J → ℝ}
    (hp : p ∈ stdSimplex ℝ I) (hq : q ∈ stdSimplex ℝ J) :
    lower M q ≤ upper M p := by
  calc
    _ = ∑ i, p i * lower M q := by rw [← sum_mul,hp.2,one_mul]
    _ ≤ ∑ i, p i * mix q (M i) := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (inf'_le _ hi) (hp.1 i)
    _ = ∑ j, q j * mix p (fun i => M i j) := by
      simp only [mix,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j, q j * upper M p := sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (le_sup' (fun b => mix p (fun i => M i b)) hj) (hq.1 j)
    _ = _ := by rw [← sum_mul,hq.2,one_mul]

omit [Nonempty I] in
lemma strategy (M : I → J → ℝ) (η : ℝ) :
    ∃ j : ℕ → J, ∀ t, let l := fun k i => M i (j k)
                      upper M (prob η (cost l t)) = own η l t := by
  have pick (c : I → ℝ) : ∃ j, upper M (prob η c) = mix (prob η c) (fun i => M i j) := by
    obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty
      (fun j => mix (prob η c) (fun i => M i j))
    exact ⟨j,hj⟩
  choose best hb using pick
  let C : ℕ → I → ℝ := Nat.rec (fun _ => 0) (fun _ c i => c i + M i (best c))
  let j := fun t => best (C t)
  let l := fun k i => M i (j k)
  have eq (t : ℕ) : cost l t = C t := by
    induction t with
    | zero => ext i; simp [cost,C]
    | succ t ih =>
      ext i
      change cost l (t+1) i = C t i + l t i
      rw [← ih]; exact sum_range_succ _ _
  refine ⟨j,fun t => ?_⟩
  change upper M (prob η (cost l t)) = mix (prob η (cost l t)) (l t)
  rw [eq]
  exact hb _

set_option maxHeartbeats 600000 in
/-- ana.optimisation.weights.proof, attained minimax via best replies and empirical play. -/
theorem minimax (M : I → J → ℝ) (hn : 2 ≤ Fintype.card I)
    (hM : ∀ i j, M i j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p ∈ stdSimplex ℝ I, ∃ q ∈ stdSimplex ℝ J,
      IsMinOn (upper M) (stdSimplex ℝ I) p ∧ IsMaxOn (lower M) (stdSimplex ℝ J) q ∧
      upper M p = lower M q := by
  classical
  have ne (A : Type) [Fintype A] [Nonempty A] : (stdSimplex ℝ A).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have cu : Continuous (upper M) := by
    unfold upper
    apply Continuous.finset_sup'_apply
    intro j _
    unfold mix; fun_prop
  have cl : Continuous (lower M) := by
    unfold lower
    apply Continuous.finset_inf'_apply
    intro i _
    unfold mix; fun_prop
  obtain ⟨p,hp,hmin⟩ := (isCompact_stdSimplex ℝ I).exists_isMinOn (ne I) cu.continuousOn
  obtain ⟨q,hq,hmax⟩ := (isCompact_stdSimplex ℝ J).exists_isMaxOn (ne J) cl.continuousOn
  refine ⟨p,hp,q,hq,hmin,hmax,le_antisymm ?_ (weak M hp hq)⟩
  by_contra! h
  let d := upper M p - lower M q
  have hd : 0 < d := sub_pos.mpr h
  obtain ⟨T,ht⟩ := exists_nat_gt (2*log (Fintype.card I)/d^2)
  have ha : 0 < log (Fintype.card I) := log_pos (by exact_mod_cast (show 1 < Fintype.card I by omega))
  have tp : 0 < (T : ℝ) := lt_trans (by positivity) ht
  let η := √(2*log (Fintype.card I)/T)
  obtain ⟨j,hj⟩ := strategy M η
  let l := fun k i => M i (j k)
  have ownBound : T * upper M p ≤ ∑ t ∈ range T, own η l t := by
    rw [← nsmul_eq_mul,← card_range T,← sum_const,card_range]
    apply sum_le_sum
    intro t _
    rw [← hj t]
    exact hmin (show prob η (cost l t) ∈ stdSimplex ℝ I from
      ⟨fun _ => div_nonneg (exp_pos _).le (positive _ _).le,mass _ _⟩)
  let r := fun b => (∑ t ∈ range T, if b = j t then (1 : ℝ) else 0) / T
  have hr : r ∈ stdSimplex ℝ J := by
    constructor
    · intro b; unfold r; positivity
    · unfold r
      rw [← sum_div,sum_comm]
      simp [tp.ne']
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => mix r (M i))
  have pay : mix r (M i) ≤ lower M q := by rw [← hi]; exact hmax hr
  have eq : mix r (M i) = cost l T i / T := by
    unfold mix r cost
    simp only [div_mul_eq_mul_div,sum_mul,← sum_div]
    rw [sum_comm]
    simp [l,ite_mul]
  rw [eq] at pay
  have reg : ∑ t ∈ range T, own η l t ≤ cost l T i + √(2*T*log (Fintype.card I)) :=
    tuned hn l (fun _ _ => hM _ _) (by exact_mod_cast tp) i
  have small : √(2*T*log (Fintype.card I)) < T*d := by
    apply (sqrt_lt (by positivity) (by positivity)).mpr
    nlinarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp ht) tp]
  unfold d at small
  linarith [(div_le_iff₀ tp).mp pay]
