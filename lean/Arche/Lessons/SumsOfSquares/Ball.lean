import Mathlib

namespace Arche.Lessons.SumsOfSquares.Ball

set_option maxHeartbeats 600000
open MeasureTheory MeasureTheory.Measure Module Matrix Set
open scoped Pointwise

private lemma minkowski {n : ℕ} (_hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hm : M.det ≠ 0) (C : Set (Fin n → ℝ)) (_hc : MeasurableSet C)
    (sym : ∀ x ∈ C, -x ∈ C) (cv : Convex ℝ C)
    (big : ENNReal.ofReal |M.det| * 2^n < volume C) :
    ∃ k : Fin n → ℤ, M *ᵥ (fun i => (k i : ℝ)) ≠ 0 ∧
      M *ᵥ (fun i => (k i : ℝ)) ∈ C := by
  let e := M.toLinearEquiv' (M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hm))
  let b := (Pi.basisFun ℝ (Fin n)).map e
  have cols (i : Fin n) : b i = M.col i := by
    rw [show b i = e ((Pi.basisFun ℝ (Fin n)) i) from rfl, Pi.basisFun_apply]
    exact M.mulVec_single_one i
  have mt : Matrix.of b = Mᵀ := by ext i j; exact congrFun (cols i) j
  let : Countable ↥(Submodule.span ℤ (range b)).toAddSubgroup := by
    change Countable ↥(Submodule.span ℤ (range b))
    infer_instance
  have cell := ZSpan.isAddFundamentalDomain' b volume
  have vol := ZSpan.volume_fundamentalDomain b
  rw [mt, det_transpose] at vol
  have big' : volume (ZSpan.fundamentalDomain b) * 2^finrank ℝ (Fin n → ℝ) < volume C := by
    simpa [vol] using big
  obtain ⟨w,hw,mid⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    cell sym cv big'
  have hl := w.property
  have hn : (w : Fin n → ℝ) ≠ 0 := fun h => hw (Subtype.ext h)
  obtain ⟨k,hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ (v := b)).mp hl
  have eq : M *ᵥ (fun i => (k i : ℝ)) = (w : Fin n → ℝ) := by
    rw [← hk]
    ext i
    simp [mulVec, dotProduct, Finset.sum_apply, cols, Matrix.col, mul_comm]
  exact ⟨k,eq.symm ▸ hn,eq.symm ▸ mid⟩

private lemma roundPoint {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hm : M.det ≠ 0) (k : ℕ)
    (large : ENNReal.ofReal |M.det| * 2^n <
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (2*k)))) :
    ∃ z : Fin n → ℤ, let x := M *ᵥ (fun i => (z i : ℝ))
                     0 < ∑ i, (x i)^2 ∧ ∑ i, (x i)^2 < 2*(k:ℝ) := by
  let T := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let D := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (2*k))
  have meas := PiLp.volume_preserving_toLp (Fin n)
  have he : volume (T ⁻¹' D) = volume D :=
    meas.measure_preimage measurableSet_ball.nullMeasurableSet
  have neg : ∀ x ∈ T ⁻¹' D, -x ∈ T ⁻¹' D := by
    intro x hx
    simpa [mem_preimage, D, Metric.mem_ball, dist_zero_right] using hx
  obtain ⟨z,hz,hD⟩ := minkowski hn M hm (T ⁻¹' D)
    (meas.measurable measurableSet_ball) neg
    ((convex_ball _ _).linear_preimage T.toLinearMap) (he.symm ▸ large)
  let x := M *ᵥ (fun i => (z i : ℝ))
  have pos : 0 < ‖T x‖ := norm_pos_iff.mpr (T.map_ne_zero_iff.mpr hz)
  have lt : ‖T x‖ < Real.sqrt (2*k) := by
    simpa [mem_preimage,D,Metric.mem_ball,dist_zero_right] using hD
  have eq : ‖T x‖^2 = ∑ i, (x i)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs,T]
  refine ⟨z, ?_⟩
  change 0 < ∑ i, (x i)^2 ∧ ∑ i, (x i)^2 < 2*(k:ℝ)
  rw [← eq]
  exact ⟨sq_pos_of_pos pos, (Real.lt_sqrt pos.le).mp lt⟩

def Four (n : ℕ) := ∃ x y z w : ℤ, (n:ℤ) = x^2+y^2+z^2+w^2

private lemma reduce (h : ∀ k : ℕ, 0 < k → Squarefree k → Four k) (n : ℕ) : Four n := by
  by_cases hn : n = 0
  · exact ⟨0,0,0,0,by simp [hn]⟩
  obtain ⟨m,k,eq,sf⟩ := exists_sq_mul_squarefree n
  have kp : 0 < k := Nat.pos_of_ne_zero (fun e => hn (by simp [← eq,e]))
  obtain ⟨x,y,z,w,hk⟩ := h k kp sf
  exact ⟨m*x,m*y,m*z,m*w,by rw [← eq,Nat.cast_mul,Nat.cast_pow,hk]; ring⟩

private lemma crt (k : ℕ) (sf : Squarefree k) :
    ∃ a b : ℕ, (a : ZMod k)^2+b^2+1 = 0 := by
  classical
  by_cases hk : k = 1
  · subst k; exact ⟨0,0,Subsingleton.elim _ _⟩
  have prime (p : ℕ) (h : p ∈ k.primeFactors) := (Nat.mem_primeFactors.mp h).1
  have localSol (p : ℕ) : ∃ a b : ℕ, p.Prime → (a : ZMod p)^2+b^2 = -1 := by
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨a,b,e⟩ := ZMod.sq_add_sq p (-1)
      exact ⟨a.val,b.val,fun _ => by simpa using e⟩
    exact ⟨0,0,fun h => (hp h).elim⟩
  choose x y h using localSol
  have combine (f : ℕ → ℕ) : ∃ a : ℕ, ∀ p ∈ k.primeFactors, (a : ZMod p) = f p := by
    obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset f id k.primeFactors
      (fun p hp => (prime p hp).ne_zero)
      (fun p hp q hq pq => (Nat.coprime_primes (prime p hp) (prime q hq)).mpr pq)
    exact ⟨a,fun p hp => (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha p hp)⟩
  obtain ⟨a,ha⟩ := combine x
  obtain ⟨b,hb⟩ := combine y
  have div : k ∣ a^2+b^2+1 := by
    rw [← Nat.prod_primeFactors_of_squarefree sf, Nat.prod_primeFactors_dvd_iff (by positivity)]
    intro p hp
    refine Nat.mem_primeFactors.mpr ⟨prime p hp,?_,by positivity⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ha p hp,hb p hp,h p (prime p hp),neg_add_cancel]
  exact ⟨a,b,by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr div⟩

private lemma volumeBound (k : ℕ) (hk : 0 < k) :
    ENNReal.ofReal |(k:ℝ)^2| * 2^4 <
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (Real.sqrt (2*k))) := by
  have g : Real.Gamma 3 = 2 := by
    convert Real.Gamma_nat_eq_factorial 2 using 1 <;> norm_num [Nat.factorial]
  have fourth (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^4 = x^2 := by
    rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt hx]
  rw [EuclideanSpace.volume_ball,Fintype.card_fin,abs_of_nonneg (sq_nonneg _),
    ← ENNReal.ofReal_pow (by positivity),fourth _ (by positivity),fourth _ Real.pi_pos.le,
    show ((4:ℕ):ℝ)/2+1 = 3 by norm_num,g,
    ← ENNReal.ofReal_mul (by positivity),show (2:ENNReal)^4 = ENNReal.ofReal 16 by norm_num,
    ← ENNReal.ofReal_mul (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  have pi : 8 < Real.pi^2 := by nlinarith [Real.pi_gt_three]
  nlinarith [mul_lt_mul_of_pos_right pi (by positivity : 0 < (k:ℝ)^2)]

/-- nt.squares.four-squares.proof-lattice-in-a-ball -/
theorem ball (n : ℕ) : Four n := by
  apply reduce _ n
  intro k hk sf
  obtain ⟨a,b,ab⟩ := crt k sf
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1,0,0,0; 0,1,0,0; a,b,k,0; b,-(a:ℝ),0,k]
  have det : M.det = (k:ℝ)^2 := by
    have tri : M.IsLowerTriangular := by
      intro i j h
      change i < j at h
      fin_cases i <;> fin_cases j <;> first | exact rfl | contradiction
    rw [det_of_isLowerTriangular M tri]
    simp [Fin.prod_univ_succ,M,sq]
  have div (x y u v : ℤ) :
      (k:ℤ) ∣ x^2+y^2+(a*x+b*y+k*u)^2+(b*x+ -(a:ℤ)*y+k*v)^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_self,zero_mul,add_zero]
    have brahmagupta (A B X Y : ZMod k) :
        (A*X+B*Y)^2+(B*X+ -A*Y)^2 = (A^2+B^2)*(X^2+Y^2) := by ring
    rw [add_assoc ((x:ZMod k)^2+y^2),brahmagupta]
    linear_combination ((x:ZMod k)^2+y^2)*ab
  have vol := volumeBound k hk
  rw [← det] at vol
  obtain ⟨t,ht⟩ := roundPoint (by decide) M (by rw [det]; positivity) k vol
  let x := t 0
  let y := t 1
  let z := a*x+b*y+k*t 2
  let w := b*x+ -(a:ℤ)*y+k*t 3
  let s := x^2+y^2+z^2+w^2
  have bounds : 0 < s ∧ s < 2*(k:ℤ) := by
    simp [Fin.sum_univ_succ,M,mulVec,dotProduct,← add_assoc] at ht
    simp only [s,z,w,x,y,neg_mul]
    exact_mod_cast ht
  obtain ⟨q,hq⟩ := div x y (t 2) (t 3)
  change s = (k:ℤ)*q at hq
  rw [hq] at bounds
  have kp : (0:ℤ) < k := by omega
  have one : q = 1 := by
    have : 0 < q := pos_of_mul_pos_right bounds.1 kp.le
    have : q < 2 := lt_of_mul_lt_mul_left (by linarith [bounds.2] : (k:ℤ)*q < k*2) kp.le
    omega
  exact ⟨x,y,z,w,by change (k:ℤ) = s; rw [hq,one,mul_one]⟩

end Arche.Lessons.SumsOfSquares.Ball
