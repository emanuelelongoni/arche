import Mathlib

namespace Arche.Lessons.SumsOfSquares.Minkowski

set_option maxHeartbeats 600000
open MeasureTheory MeasureTheory.Measure Module Matrix Set
open scoped Pointwise

private lemma stack {n : ℕ} {L : AddSubgroup (Fin n → ℝ)} [Countable L]
    {F B : Set (Fin n → ℝ)} (cell : IsAddFundamentalDomain L F volume)
    (hb : NullMeasurableSet B volume) (big : volume F < volume B) :
    ∃ b ∈ B, ∃ c ∈ B, b - c ∈ L ∧ b - c ≠ 0 := by
  let piece := fun g : L => (g +ᵥ B) ∩ F
  have overlap : ¬ Pairwise (fun i j => Disjoint (piece i) (piece j)) := by
    intro hd
    have hu : volume (⋃ g, piece g) = ∑' g, volume (piece g) :=
      measure_iUnion₀ (fun _ _ h => (hd h).aedisjoint)
        (fun g => (hb.vadd g).inter cell.nullMeasurableSet)
    apply big.not_ge
    rw [cell.measure_eq_tsum B, ← hu]
    exact measure_mono (iUnion_subset fun _ => inter_subset_right)
  unfold Pairwise at overlap
  push Not at overlap
  obtain ⟨i,j,hij,h⟩ := overlap
  obtain ⟨_,⟨⟨b,hb',rfl⟩,_⟩,⟨c,hc,e⟩,_⟩ := not_disjoint_iff.mp h
  change (j : Fin n → ℝ) + c = (i : Fin n → ℝ) + b at e
  have eq : b - c = ((j - i : L) : Fin n → ℝ) := by
    rw [AddSubgroup.coe_sub]; linear_combination (norm := abel) -e
  refine ⟨b,hb',c,hc,eq.symm ▸ (j-i).property,?_⟩
  rw [eq]
  exact fun h0 => hij (sub_eq_zero.mp (Subtype.ext h0)).symm

/-- nt.squares.minkowski.proof -/
theorem minkowski {n : ℕ} (_hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hm : M.det ≠ 0) (C : Set (Fin n → ℝ)) (hc : MeasurableSet C)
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
  have half : volume (ZSpan.fundamentalDomain b) < volume ((2⁻¹ : ℝ) • C) := by
    rw [addHaar_smul_of_nonneg volume (by norm_num : 0 ≤ (2 : ℝ)⁻¹) C,
      ← ENNReal.mul_lt_mul_iff_left (pow_ne_zero (finrank ℝ (Fin n → ℝ)) (two_ne_zero' _))
        (by finiteness), mul_right_comm, ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos zero_lt_two]
    simpa [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] using big'
  obtain ⟨u,hu,v,hv,hl,hn⟩ := stack cell ((hc.const_smul_of_ne_zero (by norm_num : (2⁻¹ : ℝ) ≠ 0)).nullMeasurableSet) half
  rw [mem_inv_smul_set_iff₀ (two_ne_zero' ℝ)] at hu hv
  have mid : u - v ∈ C := by
    rw [← inv_smul_smul₀ (two_ne_zero' ℝ) (u-v), smul_sub, sub_eq_add_neg, smul_add]
    exact cv hu (sym _ hv) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ (v := b)).mp hl
  have eq : M *ᵥ (fun i => (k i : ℝ)) = u - v := by
    rw [← hk]
    ext i
    simp [mulVec, dotProduct, Finset.sum_apply, cols, Matrix.col, mul_comm]
  exact ⟨k,eq.symm ▸ hn,eq.symm ▸ mid⟩

/-- Sharpness example accompanying nt.squares.minkowski.proof. -/
theorem openCube (n : ℕ) :
    let Q := Set.pi (univ : Set (Fin n)) (fun _ => Ioo (-1:ℝ) 1)
    volume Q = 2^n ∧ (∀ z : Fin n → ℤ, (fun i => (z i : ℝ)) ∈ Q ↔ z = 0) := by
  dsimp only
  constructor
  · rw [Real.volume_pi_Ioo (a := fun _ => -1) (b := fun _ => 1)]
    norm_num
  · intro z
    constructor
    · intro hz
      ext i
      have h : (-1:ℝ) < z i ∧ (z i : ℝ) < 1 := hz i (mem_univ i)
      have hi : (-1:ℤ) < z i ∧ z i < 1 := by exact_mod_cast h
      change z i = 0
      omega
    · rintro rfl
      intro i _
      norm_num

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

private lemma sqMod (x : ℤ) : x^2%4 = 0 ∨ x^2%4 = 1 := by
  have e : x = 2*(x/2)+x%2 := by omega
  conv => lhs; lhs; lhs; rw [e]
  rcases Int.emod_two_eq_zero_or_one x with h|h
  · left; rw [h]; ring_nf; omega
  · right
    rw [show x^2 = 4*((x/2)^2+x/2)+1 by
      conv => lhs; rw [e,h]
      ring]
    omega

/-- ring.gauss.fermat.proof-lattice-in-a-disc -/
theorem disc (p : ℕ) (hp : p.Prime) (odd : p%2 = 1) :
    (∃ x y : ℤ, (p:ℤ) = x^2+y^2) ↔ p%4 = 1 := by
  constructor
  · rintro ⟨x,y,h⟩
    have := sqMod x
    have := sqMod y
    omega
  intro h
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  let a : ℤ := u.val
  have ha : (a : ZMod p)^2 = -1 := by simp [a, hu, sq]
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![p,a;0,1]
  have det : M.det = p := by simp [M,det_fin_two]
  have div (t y : ℤ) : (p:ℤ) ∣ (p*t+a*y)^2+y^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [mul_pow,ha]
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have area : ENNReal.ofReal |M.det| * 2^2 <
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2*p))) := by
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, det, abs_of_pos pp,
      ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
    have area' : ENNReal.ofReal ((p:ℝ)*4) < ENNReal.ofReal (2*p*Real.pi) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
    simpa [ENNReal.ofReal_mul,pp.le] using area'
  obtain ⟨z,hz⟩ := roundPoint (by decide) M (by rw [det]; positivity) p area
  let x := (p:ℤ)*z 0+a*z 1
  have bound : 0 < x^2+(z 1)^2 ∧ x^2+(z 1)^2 < 2*(p:ℤ) := by
    simp [M,Fin.sum_univ_two,mulVec,dotProduct] at hz
    unfold x
    exact_mod_cast hz
  obtain ⟨q,hq⟩ := div (z 0) (z 1)
  change x^2+(z 1)^2 = (p:ℤ)*q at hq
  rw [hq] at bound
  have qp : (0:ℤ) < p := by omega
  have one : q = 1 := by
    have : 0 < q := pos_of_mul_pos_right bound.1 qp.le
    have : q < 2 := lt_of_mul_lt_mul_left (by linarith [bound.2] : (p:ℤ)*q < p*2) qp.le
    omega
  exact ⟨x,z 1,by rw [hq,one,mul_one]⟩


end Arche.Lessons.SumsOfSquares.Minkowski
