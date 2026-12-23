import Mathlib
namespace Arche.Lessons.Dynamics.RotationNumber
open Set Filter Topology Function
noncomputable section
variable (F : CircleDeg1Lift)

lemma bound (n : ℕ) (x : ℝ) : |(F ^ n) x - x - (F ^ n) 0| ≤ 1 := by
  let G := F ^ n
  have a := G.monotone (Int.floor_le x)
  have b := G.monotone (Int.lt_floor_add_one x).le
  rw [G.map_int_of_map_zero] at a
  rw [G.map_add_one,G.map_int_of_map_zero] at b
  change |G x - x - G 0| ≤ 1
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x],by linarith [Int.floor_le x]⟩

lemma product (n m : ℕ) : |(F ^ (n*m)) 0 - m*(F ^ n) 0| ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm, pow_add]
    change |(F ^ n) ((F ^ (n*m)) 0) - _| ≤ _
    push_cast
    obtain ⟨a,b⟩ := abs_le.mp (bound F n ((F ^ (n*m)) 0))
    obtain ⟨c,d⟩ := abs_le.mp ih
    apply abs_le.mpr
    constructor <;> linarith

def avg (n : ℕ) := (F ^ n) 0 / n
lemma compareAvg (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    dist (avg F (n*m)) (avg F n) ≤ 1/(n:ℝ) := by
  rw [Real.dist_eq]
  unfold avg
  push_cast
  rw [show (F^(n*m)) 0 / ((n:ℝ)*m) - (F^n) 0 / n =
    ((F^(n*m)) 0 - m*(F^n) 0) / (n*m:ℝ) by field_simp, abs_div, abs_of_pos (by positivity : 0 < (n*m:ℝ))]
  exact (div_le_div_of_nonneg_right (product F n m) (by positivity : 0 ≤ (n*m:ℝ))).trans_eq
    (by field_simp)

lemma origin : ∃ r : ℝ, Tendsto (avg F) atTop (𝓝 r) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (half_pos hε))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  refine ⟨N, fun n hn m hm => ?_⟩
  obtain ⟨a,b⟩ := hN n hn
  obtain ⟨c,d⟩ := hN m hm
  have e := compareAvg F n m b d
  rw [dist_comm] at e
  have g := compareAvg F m n d b
  rw [Nat.mul_comm m n] at g
  exact (dist_triangle _ (avg F (n*m)) _).trans_lt
    (by change 1/(n:ℝ) < ε/2 at a; change 1/(m:ℝ) < ε/2 at c; linarith)

def drift (G : ℝ → ℝ) (x : ℝ) (n : ℕ) := (G^[n] x - x) / n
lemma everywhere {r : ℝ} (h : Tendsto (avg F) atTop (𝓝 r)) (x : ℝ) :
    Tendsto (drift F x) atTop (𝓝 r) := by
  apply h.congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro n
  rw [dist_comm,Real.dist_eq]
  unfold avg drift
  rw [← F.coe_pow, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (bound F n x) (by positivity)


def twist (q : ℕ) (m : ℤ) (x : ℝ) := (F ^ q) x + m
lemma formula (q : ℕ) (m : ℤ) (x : ℝ) (n : ℕ) :
    (twist F q m)^[n] x = (F ^ (n*q)) x + n*(m:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, Nat.succ_mul, Nat.add_comm, pow_add]
    unfold twist
    rw [← Int.cast_natCast n (R := ℝ), ← Int.cast_mul, CircleDeg1Lift.map_add_int]
    change _ = (F ^ q) ((F ^ (n*q)) x) + _
    push_cast
    ring

lemma limitTwist {r : ℝ} (h : Tendsto (avg F) atTop (𝓝 r)) (q : ℕ) (hq : 0 < q)
    (m : ℤ) (x : ℝ) : Tendsto (drift (twist F q m) x) atTop (𝓝 (q*r+m)) := by
  have H := (everywhere F h x).comp (show Tendsto (fun n => n*q) atTop atTop from tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hq) tendsto_id)
  apply ((H.const_mul (q:ℝ)).add_const (m:ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (q:ℝ)*drift F x (n*q) + m = _
  unfold drift
  rw [formula, ← F.coe_pow]
  push_cast
  field_simp
  ring

lemma zeroFix (G : ℝ → ℝ) (hc : Continuous G) (hp : ∀ x (k : ℤ), G (x+k) = G x + k)
    (h : Tendsto (drift G 0) atTop (𝓝 0)) : ∃ x, G x = x := by
  by_contra! no
  let d := fun x => G x - x
  have cd : Continuous d := hc.sub continuous_id
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    cd.abs.continuousOn
  have pos : 0 < |d z| := abs_pos.mpr (sub_ne_zero.mpr (no z))
  have gap (x : ℝ) : |d z| ≤ |d x| := by
    have e : d (Int.fract x) = d x := by
      unfold d
      rw [Int.fract, sub_eq_add_neg x, ← Int.cast_neg, hp]
      ring
    rw [← e]
    exact hz ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
  have sign : (∀ x, |d z| ≤ d x) ∨ ∀ x, d x ≤ -|d z| := by
    by_contra! bad
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := bad
    have A := gap a
    have B := gap b
    rw [le_abs] at A B
    obtain ⟨x,_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
      cd.continuousOn (show (0:ℝ) ∈ Icc (d a) (d b) from ⟨by rcases A with A|A <;> linarith,
        by rcases B with B|B <;> linarith⟩)
    exact no x (sub_eq_zero.mp e)
  have grows (n : ℕ) : n*|d z| ≤ |G^[n] 0| := by
    rcases sign with l|r
    · apply le_trans _ (le_abs_self _)
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply',Nat.cast_succ]
        have := l (G^[n] 0)
        unfold d at *
        linarith
    · apply le_trans _ (neg_le_abs _)
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply',Nat.cast_succ]
        have := r (G^[n] 0)
        unfold d at *
        linarith
  apply pos.not_ge
  rw [← abs_zero (α := ℝ)] -- limit
  apply ge_of_tendsto h.abs
  filter_upwards [eventually_gt_atTop 0] with n hn
  change _ ≤ |drift G 0 n|
  rw [drift, sub_zero,abs_div,Nat.abs_cast,le_div_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm]
  exact grows n

/-- top.dynamics.rotation-number.proof. Circle equality and rationality are written
as integer displacement and a quotient with positive denominator. -/
theorem rotation (hc : Continuous F) :
    ∃ r : ℝ, (∀ x, Tendsto (drift F x) atTop (𝓝 r)) ∧
    (∀ m : ℤ, ∀ x, Tendsto (drift (fun y => F y + m) x) atTop (𝓝 (r+m))) ∧
    (∀ G : ℝ → ℝ, Continuous G → (∀ x, ∃ k : ℤ, G x - F x = k) →
      ∃ k : ℤ, ∀ x, Tendsto (drift G x) atTop (𝓝 (r+k))) ∧
    ((∃ (q : ℕ) (p : ℤ), 0 < q ∧ r = p / (q:ℝ)) ↔
      ∃ (q : ℕ) (p : ℤ) (x : ℝ), 0 < q ∧ F^[q] x = x+p) := by
  obtain ⟨r,h⟩ := origin F
  have shift (m : ℤ) (x : ℝ) :
      Tendsto (drift (fun y => F y + m) x) atTop (𝓝 (r+m)) := by
    simpa [show twist F 1 m = fun y => F y + m by funext y; simp [twist]] using limitTwist F h 1 one_pos m x
  refine ⟨r,everywhere F h,shift,?_,?_⟩
  · intro G cg same
    have disc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
      isDiscrete_iff_discreteTopology.mpr Real.isClosedEmbedding_intCast.toIsEmbedding.toHomeomorph.discreteTopology
    obtain ⟨k,hk⟩ := same 0
    have eq : G = fun x => F x + k := by
      funext x
      have e := isPreconnected_univ.constant_of_mapsTo disc (cg.sub hc).continuousOn
        (fun y _ => let ⟨i,hi⟩ := same y; ⟨i,hi.symm⟩) (mem_univ x) (mem_univ 0)
      change G x - F x = G 0 - F 0 at e
      linarith
    rw [eq]
    exact ⟨k,shift k⟩
  constructor
  · rintro ⟨q,p,hq,hr⟩
    have lim := limitTwist F h q hq (-p) 0
    rw [hr, Int.cast_neg, mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0), add_neg_cancel] at lim
    have c : Continuous (twist F q (-p)) := by
      unfold twist
      rw [F.coe_pow]
      exact (hc.iterate q).add continuous_const
    have per (x : ℝ) (i : ℤ) : twist F q (-p) (x+i) = twist F q (-p) x + i := by
      unfold twist
      rw [CircleDeg1Lift.map_add_int]
      ring
    obtain ⟨x,e⟩ := zeroFix _ c per lim
    unfold twist at e
    rw [F.coe_pow, Int.cast_neg] at e
    exact ⟨q,p,x,hq,by linarith⟩
  · rintro ⟨q,p,x,hq,he⟩
    have ret (n : ℕ) : F^[n*q] x = x + n*(p:ℝ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul,Nat.add_comm,iterate_add_apply,ih,← F.coe_pow,
          ← Int.cast_natCast n (R := ℝ),← Int.cast_mul,CircleDeg1Lift.map_add_int,F.coe_pow,he]
        push_cast
        ring
    have subseq : Tendsto (fun n => n*q) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hq) tendsto_id
    refine ⟨q,p,hq,tendsto_nhds_unique ((everywhere F h x).comp subseq) ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change _ = drift F x (n*q)
    rw [drift,ret]
    push_cast
    field_simp
    ring
