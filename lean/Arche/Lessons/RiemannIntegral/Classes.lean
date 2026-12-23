import Mathlib
import Arche.Lessons.RiemannIntegral.Rules

noncomputable section
namespace Arche.Lessons.RiemannIntegral.Classes
open Set Defs Rules
variable {a b d : ℝ} {f g : ℝ → ℝ}

lemma mesh (e : a < b) (δ : ℝ) (D : 0 < δ) :
    ∃ n : ℕ, 0 < (n : ℝ) ∧ (b-a)/n < δ := by
  obtain ⟨n,N⟩ := exists_nat_gt ((b-a)/δ)
  have hn := (div_pos (sub_pos.mpr e) D).trans N
  exact ⟨n,hn,(div_lt_iff₀ hn).mpr (by rw [mul_comm]; exact (div_lt_iff₀ D).mp N)⟩

/-- Add cell bounds along n equal pieces, telescoping the potential. -/
lemma grid {n : ℕ} (hn : 0 < (n : ℝ)) (e : a < b) (V : ℝ → ℝ)
    (H : ∀ x y, a ≤ x → y ≤ b → x < y → y-x = (b-a)/n →
      (hi f x y - lo f x y)*(y-x) ≤ V y - V x) :
    ∃ p : Defs.Partition a b, upper f p - lower f p ≤ V b - V a := by
  let w := (b-a)/n
  have W : 0 < w := div_pos (sub_pos.mpr e) hn
  have aux (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : a ≤ x) (E : b-x = m*w) :
      ∃ p : Defs.Partition x b, upper f p - lower f p ≤ V b - V x := by
    induction m generalizing x with
    | zero => omega
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at E
      by_cases z : m = 0
      · subst m
        simp at E
        have r : x < b := by linarith
        exact ⟨.one r,by simpa only [upper,lower,Defs.Partition.total,sub_mul] using H x b hx le_rfl r E⟩
      have P : 0 < (m : ℝ)*w := by positivity
      have r : x < x+w := by linarith
      obtain ⟨p,hp⟩ := ih (by omega) (x+w) (by linarith) (by linarith)
      refine ⟨(Defs.Partition.one r).join p,?_⟩
      change hi f x (x+w)*(x+w-x) + upper f p - (lo f x (x+w)*(x+w-x) + lower f p) ≤ _
      linarith [H x (x+w) hx (by linarith) r (by dsimp [w]; ring)]
  exact aux n (by exact_mod_cast hn) a le_rfl (by dsimp [w]; field_simp)

lemma cb (h : ContinuousOn f (Icc a b)) (e : a < b) : Bounded f a b := by
  obtain ⟨x,_,H⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr e.le) h.abs
  exact ⟨_,fun _ ht => H ht⟩

/-- ana.integral.continuous.proof (a), by uniform continuity. -/
theorem continuous (e : a < b) (h : ContinuousOn f (Icc a b)) : Integrable f a b := by
  refine ⟨cb h e,fun ε E => ?_⟩
  let c := ε/2/(b-a)
  obtain ⟨δ,D,H⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h) c (div_pos (half_pos E) (sub_pos.mpr e))
  obtain ⟨n,N,M⟩ := mesh e δ D
  have A : c*(b-a) = ε/2 := div_mul_cancel₀ _ (sub_ne_zero.mpr e.ne')
  suffices ∃ p : Defs.Partition a b, upper f p - lower f p ≤ c*b-c*a by
    obtain ⟨p,P⟩ := this
    exact ⟨p,by linarith⟩
  apply grid N e (fun x => c*x)
  intro x y l r t w
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr t.le)
  apply oscillation t
  intro u hu v hv
  have T := H u (Icc_subset_Icc l r hu) v (Icc_subset_Icc l r hv)
    (by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩)
  rw [Real.dist_eq] at T
  exact (le_abs_self _).trans T.le

/-- ana.integral.continuous.proof (b), endpoint extrema on equal pieces. -/
theorem increasing (e : a < b) (h : MonotoneOn f (Icc a b)) : Integrable f a b := by
  have A := left_mem_Icc.mpr e.le
  have B := right_mem_Icc.mpr e.le
  refine ⟨⟨|f a|+|f b|,fun t ht => abs_le.mpr ⟨?_,?_⟩⟩,fun ε E => ?_⟩
  · linarith [h A ht ht.1,neg_abs_le (f a),abs_nonneg (f b)]
  · linarith [h ht B ht.2,le_abs_self (f b),abs_nonneg (f a)]
  have P : 0 < f b - f a + 1 := by linarith [h A B e.le]
  obtain ⟨n,N,M⟩ := mesh e _ (div_pos E P)
  let w := (b-a)/n
  have W : 0 < w := div_pos (sub_pos.mpr e) N
  suffices ∃ p : Defs.Partition a b, upper f p - lower f p ≤ f b*w-f a*w by
    obtain ⟨p,Q⟩ := this
    have T : w*(f b-f a+1) < ε := (lt_div_iff₀ P).mp M
    exact ⟨p,by linarith⟩
  apply grid N e (fun x => f x*w)
  intro x y l r t z
  have S := Icc_subset_Icc l r
  have L := le_lo (f := f) t.le (fun _ ht => h (S (left_mem_Icc.mpr t.le)) (S ht) ht.1)
  have U := hi_le (f := f) t.le (fun _ ht => h (S ht) (S (right_mem_Icc.mpr t.le)) ht.2)
  rw [← sub_mul,z]
  exact mul_le_mul_of_nonneg_right (sub_le_sub U L) W.le


/-- Continuous Darboux integrals agree with interval integrals by enclosure on every cell. -/
theorem bridge (e : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    integral f a b = ∫ t in a..b, f t := by
  rcases e.eq_or_lt with rfl|lt
  · simp
  apply (continuous lt h).unique
  intro p
  clear e lt
  induction p with
  | @one x y e =>
    have i := h.intervalIntegrable_of_Icc e.le (μ := MeasureTheory.volume)
    have H := cb h e
    have L := intervalIntegral.integral_mono_on e.le
      (intervalIntegrable_const (c := lo f x y)) i (fun _ ht => (H.bounds ht).1)
    have U := intervalIntegral.integral_mono_on e.le i
      (intervalIntegrable_const (c := hi f x y)) (fun _ ht => (H.bounds ht).2)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at L U
    exact ⟨L,U⟩
  | join p q l r =>
    have A := h.mono (Icc_subset_Icc le_rfl q.lt.le)
    have B := h.mono (Icc_subset_Icc p.lt.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (A.intervalIntegrable_of_Icc p.lt.le) (B.intervalIntegrable_of_Icc q.lt.le)]
    exact ⟨add_le_add (l A).1 (r B).1,add_le_add (l A).2 (r B).2⟩

open Classical in
def dirichlet (x : ℝ) : ℝ := if Irrational x then 0 else 1

lemma zeroLower (p : Defs.Partition a b) (H : ∀ t, 0 ≤ f t)
    (Z : ∀ t, Irrational t → f t = 0) : lower f p = 0 := by
  induction p with
  | @one x y e =>
    obtain ⟨t,T,l,r⟩ := exists_irrational_btwn e
    have L : lo f x y = 0 := le_antisymm
      ((csInf_le (show BddBelow (f '' Icc x y) from
        ⟨0,by rintro _ ⟨u,_,rfl⟩; exact H u⟩)
        (mem_image_of_mem f (show t ∈ Icc x y from ⟨l.le,r.le⟩))).trans (Z t T).le)
      (le_lo e.le (fun _ _ => H _))
    change lo f x y * _ = _
    rw [L,zero_mul]
  | join p q l r => change lower f p + lower f q = 0; rw [l,r,add_zero]

/-- ana.integral.false-bounded.witness, density forces the full gap. -/
theorem witness : Bounded dirichlet 0 1 ∧
    (∀ p : Defs.Partition 0 1, lower dirichlet p = 0 ∧ upper dirichlet p = 1) ∧
    ¬ Integrable dirichlet 0 1 := by
  classical
  have B (x y : ℝ) : Bounded dirichlet x y :=
    ⟨1,fun t _ => by unfold dirichlet; split <;> norm_num⟩
  have U {x y : ℝ} (p : Defs.Partition x y) : upper dirichlet p = y-x := by
    induction p with
    | @one u v e =>
      obtain ⟨q,l,r⟩ := exists_rat_btwn e
      have A := ((B u v).bounds (show (q : ℝ) ∈ Icc u v from ⟨l.le,r.le⟩)).2
      have N : ¬ Irrational (q : ℝ) := fun h => h.ne_rat q rfl
      have E : hi dirichlet u v = 1 := le_antisymm
        (hi_le e.le (fun _ _ => by unfold dirichlet; split <;> norm_num))
        (by simpa [dirichlet,N] using A)
      change hi dirichlet u v * _ = _
      rw [E,one_mul]
    | join p q l r => change upper dirichlet p + upper dirichlet q = _; linarith
  have H (p : Defs.Partition 0 1) : lower dirichlet p = 0 ∧ upper dirichlet p = 1 :=
    ⟨zeroLower p (fun _ => by unfold dirichlet; split <;> norm_num)
      (fun _ ht => by simp [dirichlet,ht]),by simpa using U p⟩
  refine ⟨B _ _,H,fun k => ?_⟩
  obtain ⟨p,P⟩ := k.2 1 one_pos
  rw [(H p).1,(H p).2] at P
  linarith


open Classical in
def popcorn (x : ℝ) : ℝ :=
  if h : ∃ q : ℚ, (q : ℝ) = x then 1 / (h.choose.den : ℝ) else 0

lemma ratValue (q : ℚ) : popcorn q = 1 / (q.den : ℝ) := by
  have H : ∃ r : ℚ, (r : ℝ) = q := ⟨q,rfl⟩
  rw [popcorn,dite_eq_left H,show H.choose = q from Rat.cast_injective H.choose_spec]

lemma irrValue (x : ℝ) (h : Irrational x) : popcorn x = 0 := by
  exact dite_eq_right (fun ⟨q,e⟩ => h.ne_rat q e.symm)

lemma limits (x : ℝ) : 0 ≤ popcorn x ∧ popcorn x ≤ 1 := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q,rfl⟩ := h
    rw [ratValue]
    have D : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    exact ⟨by positivity,div_le_one_of_le₀ D (by positivity)⟩
  · rw [popcorn,dite_eq_right h]; norm_num

lemma exceptions {c : ℝ} (C : 0 < c) :
    ∃ S : Finset ℝ, ∀ x ∈ Icc (0 : ℝ) 1, c ≤ popcorn x → x ∈ S := by
  classical
  obtain ⟨n,N⟩ := exists_nat_gt (1/c)
  let T := Finset.Icc (0 : ℤ) (n : ℤ)
  refine ⟨(T ×ˢ T).image (fun p => (p.1 : ℝ)/p.2),fun x hx H => ?_⟩
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q,rfl⟩ := h
    rw [ratValue] at H
    have D : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have A : (q.den : ℝ) < n := lt_of_le_of_lt
      ((le_div_iff₀ C).mpr (by rw [mul_comm]; exact (le_div_iff₀ D).mp H)) N
    rw [mem_Icc,Rat.cast_def] at hx
    have B := (le_div_iff₀ D).mp hx.1
    have E := (div_le_iff₀ D).mp hx.2
    refine Finset.mem_image.mpr ⟨(q.num,(q.den : ℤ)),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) ≤ q.num by linarith),
        by exact_mod_cast (show (q.num : ℝ) ≤ n by linarith)⟩
    · exact Finset.mem_Icc.mpr ⟨by positivity,by change (q.den : ℤ) ≤ n; exact_mod_cast A.le⟩
    · simp [Rat.cast_def]
  · rw [popcorn,dite_eq_right h] at H; linarith

/-- Each exceptional point pays once on arrival and once on departure. -/
def charge (z x : ℝ) : ℝ := if x < z then 0 else if x = z then 1 else 2

lemma chargeBound (S : Finset ℝ) {c : ℝ} (C : 0 < c)
    (H : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ popcorn t → t ∈ S)
    {x y : ℝ} (l : 0 ≤ x) (r : y ≤ 1) (e : x < y) :
    hi popcorn x y ≤ c + ((∑ z ∈ S, charge z y) - ∑ z ∈ S, charge z x) := by
  rw [← Finset.sum_sub_distrib]
  have A (z : ℝ) (_ : z ∈ S) : 0 ≤ charge z y - charge z x := by
    unfold charge; split_ifs <;> linarith
  apply hi_le e.le
  intro t ht
  rcases le_total c (popcorn t) with h|h
  · have B := Finset.single_le_sum A (H t (Icc_subset_Icc l r ht) h)
    have D : 1 ≤ charge t y - charge t x := by
      rcases ht.1.eq_or_lt with X|X <;> rcases ht.2.eq_or_lt with Y|Y <;> unfold charge <;> split_ifs <;> linarith
    linarith [(limits t).2]
  · exact h.trans (le_add_of_nonneg_right (Finset.sum_nonneg A))


lemma nearby {x δ : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (D : 0 < δ) :
    ∃ l r, l < r ∧ ∀ t : ℝ, l < t → t < r → t ∈ Icc (0 : ℝ) 1 ∧ dist t x < δ := by
  refine ⟨max 0 (x-δ),min 1 (x+δ),max_lt (lt_min zero_lt_one (by linarith [hx.1]))
    (lt_min (by linarith [hx.2]) (by linarith)),fun t L R => ?_⟩
  obtain ⟨A,B⟩ := max_lt_iff.mp L
  obtain ⟨C,E⟩ := lt_min_iff.mp R
  exact ⟨⟨A.le,C.le⟩,by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith,by linarith⟩⟩

/-- ana.integral.false-bounded.witness, discontinuity even at the endpoints. -/
theorem nowhere (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ¬ ContinuousWithinAt dirichlet (Icc 0 1) x := by
  intro h
  obtain ⟨δ,D,H⟩ := Metric.continuousWithinAt_iff.mp h (1/2) (by norm_num)
  obtain ⟨l,r,E,A⟩ := nearby hx D
  obtain ⟨q,L,R⟩ := exists_rat_btwn E
  obtain ⟨u,U,B,C⟩ := exists_irrational_btwn E
  have P := H (A q L R).1 (A q L R).2
  have Q := H (A u B C).1 (A u B C).2
  have N : ¬ Irrational (q : ℝ) := fun k => k.ne_rat q rfl
  have T := dist_triangle_right (dirichlet q) (dirichlet u) (dirichlet x)
  have V : dist (dirichlet q) (dirichlet u) = 1 := by simp [dirichlet,N,U]
  linarith

/-- ana.integral.eg-popcorn, rational discontinuities and zero integral. -/
theorem examplePopcorn :
    (∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) 1 → ¬ ContinuousWithinAt popcorn (Icc 0 1) q) ∧
    (∀ p : Defs.Partition 0 1, lower popcorn p = 0) ∧
    Integrable popcorn 0 1 ∧ integral popcorn 0 1 = 0 := by
  classical
  constructor
  · intro q hq h
    have P : 0 < popcorn q := by rw [ratValue]; have := q.den_pos; positivity
    obtain ⟨δ,D,H⟩ := Metric.continuousWithinAt_iff.mp h _ P
    obtain ⟨l,r,E,A⟩ := nearby hq D
    obtain ⟨u,U,B,C⟩ := exists_irrational_btwn E
    have T := H (A u B C).1 (A u B C).2
    rw [irrValue u U,Real.dist_eq,zero_sub,abs_neg,abs_of_pos P] at T
    exact lt_irrefl _ T
  have Z (p : Defs.Partition 0 1) := zeroLower p (fun x => (limits x).1) irrValue
  refine ⟨Z,?_⟩
  have K : Bounded popcorn 0 1 := ⟨1,fun t _ => by
    rw [abs_of_nonneg (limits t).1]; exact (limits t).2⟩
  apply squeeze K
  intro ε E
  let c := ε/2
  have C : 0 < c := half_pos E
  obtain ⟨T,H⟩ := exceptions C
  let S := T.filter (fun t => t ∈ Icc (0 : ℝ) 1 ∧ c ≤ popcorn t)
  have A (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (h : c ≤ popcorn t) : t ∈ S :=
    Finset.mem_filter.mpr ⟨H t ht h,ht,h⟩
  let V := fun x => ∑ z ∈ S, charge z x
  have B : V 1 - V 0 ≤ 2*S.card := by
    unfold V
    rw [← Finset.sum_sub_distrib,mul_comm]
    simpa using (Finset.sum_le_sum (s := S) (f := fun z => charge z 1 - charge z 0)
      (g := fun _ => (2 : ℝ)) (by intro z _; unfold charge; split_ifs <;> norm_num))
  obtain ⟨n,N,M⟩ := mesh (a := 0) (b := 1) zero_lt_one _ (div_pos C
    (show (0 : ℝ) < 2*S.card+1 by positivity))
  let w : ℝ := (1-0)/n
  have W : 0 < w := by unfold w; positivity
  have J : w*(2*S.card+1) < c := (lt_div_iff₀ (by positivity)).mp M
  have G : ∃ p : Defs.Partition 0 1, upper popcorn p - lower popcorn p ≤
      c*1+V 1*w-(c*0+V 0*w) := by
    apply grid N zero_lt_one (fun x => c*x+V x*w)
    intro x y l r t z
    have L := le_lo (f := popcorn) t.le (fun u _ => (limits u).1)
    have U : hi popcorn x y ≤ c + (V y-V x) := chargeBound S C A l r t
    change y-x = w at z
    have F := mul_le_mul_of_nonneg_right (sub_le_self _ L |>.trans U) W.le
    rw [z]
    linarith [congrArg (fun u => c*u) z]
  obtain ⟨p,P⟩ := G
  have R := (cellBounds K p).2.1
  rw [Z p] at P R
  refine ⟨p,0,upper popcorn p,(Z p).ge,le_rfl,le_rfl,R,?_⟩
  have Q := mul_le_mul_of_nonneg_right B W.le
  change w*(2*S.card+1) < ε/2 at J
  unfold c at P
  linarith


/-- ana.integral.continuous.proof, the two sufficient conditions. -/
theorem classes (e : a < b) :
    (ContinuousOn f (Icc a b) → Integrable f a b) ∧
    (MonotoneOn f (Icc a b) → Integrable f a b) :=
  ⟨continuous e,increasing e⟩

/-- ana.integral.false-bounded.witness, including everywhere discontinuity. -/
theorem counterexample : Bounded dirichlet 0 1 ∧
    (∀ p : Defs.Partition 0 1, lower dirichlet p = 0 ∧ upper dirichlet p = 1) ∧
    ¬ Integrable dirichlet 0 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, ¬ ContinuousWithinAt dirichlet (Icc 0 1) x :=
  ⟨witness.1,witness.2.1,witness.2.2,nowhere⟩

end Arche.Lessons.RiemannIntegral.Classes
