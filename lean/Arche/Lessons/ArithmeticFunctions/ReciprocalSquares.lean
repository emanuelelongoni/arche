import Mathlib

namespace Arche.Lessons.ArithmeticFunctions.ReciprocalSquares
open Finset Filter ArithmeticFunction
open scoped Topology
noncomputable section

def mu (d : ℕ) : ℝ := moebius d
def z (d : ℕ) : ℝ := 1 / (d:ℝ)^2
def w (d : ℕ) := mu d * z d
def P (f : ℕ → ℝ) (N : ℕ) := ∑ d ∈ Icc 1 N, f d
def Z := ∑' d, z d

lemma mu_le (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast (abs_moebius_le_one (n := d))

lemma cancel (k : ℕ) : ∑ d ∈ k.divisors, mu d = if k = 1 then 1 else 0 := by
  have e := congrArg (fun f : ArithmeticFunction ℝ => f k) coe_moebius_mul_coe_zeta
  simpa only [coe_mul_zeta_apply, ArithmeticFunction.one_apply,intCoe_apply, mu] using e

lemma zp (d : ℕ) : 0 ≤ z d := by unfold z; positivity
lemma wp (d : ℕ) : |w d| ≤ z d := by
  rw [w, abs_mul, abs_of_nonneg (zp d)]
  exact mul_le_of_le_one_left (zp d) (mu_le d)

lemma telescope {N M : ℕ} (h : 1 ≤ N) (hm : N ≤ M) :
    P z M - P z N ≤ 1/(N:ℝ) - 1/(M:ℝ) := by
  induction M, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have p : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have step : z (k+1) ≤ 1/(k:ℝ) - 1/((k:ℝ)+1) := by
      unfold z
      push_cast
      field_simp
      nlinarith
    unfold P at *
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
    linarith

lemma pBound (N : ℕ) : P z N ≤ 2 := by
  by_cases hn : 1 ≤ N
  · have e : P z 1 = 1 := by simp [P,z]
    have t := telescope le_rfl hn
    linarith [show (0:ℝ) ≤ 1/N by positivity, show (↑(1:ℕ):ℝ) = 1 by simp,
      show 1/(↑(1:ℕ):ℝ) = 1 by simp]
  · simp [show N = 0 by omega, P]

lemma ranges {f : ℕ → ℝ} (hf : f 0 = 0) (N : ℕ) :
    ∑ d ∈ range (N+1), f d = P f N := by
  have e : range (N+1) = insert 0 (Icc 1 N) := by
    ext d
    simp
    omega
  rw [e, sum_insert (by simp), hf, zero_add]
  rfl

lemma zs : Summable z := by
  apply summable_of_sum_range_le zp (c := 2)
  rintro (_|n)
  · simp
  · rw [ranges (by simp [z])]
    exact pBound n

lemma ws : Summable w := Summable.of_norm_bounded zs (by simpa using wp)

lemma limP {f : ℕ → ℝ} (hs : Summable f) (hf : f 0 = 0) :
    Tendsto (P f) atTop (𝓝 (∑' i, f i)) := by
  simpa only [Function.comp_def, ranges hf] using
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

lemma limZ : Tendsto (P z) atTop (𝓝 Z) := limP zs (by simp [z])
lemma limW : Tendsto (P w) atTop (𝓝 (∑' i, w i)) := limP ws (by simp [w,z])

lemma bounds : 1 < Z ∧ Z ≤ 2 := by
  have lo : P z 2 ≤ Z := zs.sum_le_tsum _ (fun i _ => zp i)
  have e : P z 2 = 1 + 1/4 := by
    unfold P
    rw [sum_Icc_succ_top (by decide : 1 ≤ 1+1)]
    norm_num [z]
  exact ⟨by linarith, le_of_tendsto limZ (Eventually.of_forall pBound)⟩

lemma tail {N : ℕ} (hn : 1 ≤ N) : Z - P z N ≤ 1/(N:ℝ) := by
  apply le_of_tendsto (limZ.sub_const _)
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (telescope hn hm).trans (sub_le_self _ (by positivity))

lemma muTail {N : ℕ} (hn : 1 ≤ N) :
    |(∑' i, w i) - P w N| ≤ 1/(N:ℝ) := by
  refine le_trans ?_ (tail hn)
  apply le_of_tendsto_of_tendsto (limW.sub_const _).abs (limZ.sub_const _)
  filter_upwards [eventually_ge_atTop N] with m hm
  change |P w m - P w N| ≤ P z m - P z N
  unfold P
  have sub : Icc 1 N ⊆ Icc 1 m := Icc_subset_Icc le_rfl hm
  rw [← sum_sdiff sub, ← sum_sdiff sub, add_sub_cancel_right, add_sub_cancel_right]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => wp i)

def box (M : ℕ) := Icc 1 M ×ˢ Icc 1 M
def term (p : ℕ × ℕ) := w p.1 * z p.2

lemma inside {M : ℕ} (hm : 1 ≤ M) :
    ∑ p ∈ box M with p.1*p.2 ≤ M, term p = 1 := by
  let s := (box M).filter fun p => p.1*p.2 ≤ M
  have maps : ∀ p ∈ s, p.1*p.2 ∈ Icc 1 M := by
    intro p hp
    simp only [s,mem_filter,box,mem_product,mem_Icc] at hp
    exact mem_Icc.mpr ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1,hp.2⟩
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1*p.2) maps]
  calc
    _ = ∑ k ∈ Icc 1 M, (if k = 1 then 1 else 0 : ℝ) := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨h,kM⟩ := mem_Icc.mp hk
      have e : s.filter (fun p => p.1*p.2 = k) = k.divisorsAntidiagonal := by
        ext ⟨i,j⟩
        simp only [s,mem_filter,box,mem_product,mem_Icc,Nat.mem_divisorsAntidiagonal]
        constructor
        · exact fun t => ⟨t.2,by omega⟩
        · rintro ⟨rfl,_⟩
          have hi := Nat.pos_of_mul_pos_right h
          have hj := Nat.pos_of_mul_pos_left h
          exact ⟨⟨⟨⟨hi,(Nat.le_mul_of_pos_right _ hj).trans kM⟩,
            ⟨hj,(Nat.le_mul_of_pos_left _ hi).trans kM⟩⟩,kM⟩,rfl⟩
      rw [e]
      calc
        _ = ∑ p ∈ k.divisorsAntidiagonal, mu p.1 * z k := by
          apply sum_congr rfl
          intro p hp
          rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1]
          simp [term,w,z,mul_pow,mul_assoc,mul_comm,mul_left_comm]
        _ = _ := by
          rw [← sum_mul, Nat.sum_divisorsAntidiagonal (fun i _ => mu i), cancel]
          split <;> simp_all [z]
    _ = _ := by simp [hm]

def rest (N i : ℕ) := if i ≤ N then 0 else z i

lemma restBound {N M : ℕ} (hn : 1 ≤ N) (hm : N ≤ M) : P (rest N) M ≤ 1/(N:ℝ) := by
  have e : P (rest N) M + P z N = P z M := by
    have eq : (Icc 1 M).filter (· ≤ N) = Icc 1 N := by
      ext i
      simp
      omega
    unfold P
    rw [← eq, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold rest
    split <;> simp
  linarith [telescope hn hm, show (0:ℝ) ≤ 1/M by positivity]

lemma productBound {N : ℕ} (hn : 1 ≤ N) :
    |P w (N^2) * P z (N^2) - 1| ≤ 4/(N:ℝ) := by
  let M := N^2
  have nm : N ≤ M := Nat.le_self_pow (by decide) _
  have full : P w M * P z M = ∑ p ∈ box M, term p := by
    rw [box,sum_product]
    unfold P; rw [sum_mul]; simp only [term,mul_sum]
  have e : P w M * P z M - 1 =
      ∑ p ∈ box M, (term p - if p.1*p.2 ≤ M then term p else 0) := by
    rw [full,sum_sub_distrib,← sum_filter, inside (hn.trans nm)]
  rw [e]
  calc
    _ ≤ ∑ p ∈ box M, (rest N p.1 * z p.2 + z p.1 * rest N p.2) := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
      rintro ⟨i,j⟩ _
      have u : |term (i,j)| ≤ z i * z j := by
        simp only [term,abs_mul,abs_of_nonneg (zp j)]
        exact mul_le_mul_of_nonneg_right (wp _) (zp _)
      have v := mul_nonneg (zp i) (zp j)
      dsimp only [rest]
      have cut : i ≤ N → j ≤ N → i*j ≤ M := fun hi hj => (Nat.mul_le_mul hi hj).trans (pow_two N).symm.le
      split_ifs <;> simp only [sub_self,abs_zero,sub_zero,zero_mul,mul_zero] <;> first | linarith | grind
    _ = P (rest N) M * P z M + P z M * P (rest N) M := by
      rw [box,sum_product]
      unfold P; rw [sum_mul,sum_mul]; simp only [sum_add_distrib,mul_sum]
    _ ≤ _ := by
      have q := mul_le_mul (restBound hn nm) (pBound M)
        (show 0 ≤ P z M from sum_nonneg fun i _ => zp i) (by positivity)
      rw [mul_comm (P z M)]
      convert add_le_add q q using 1; ring

lemma evaluation : (∑' i, w i) = 1/Z := by
  have sqLim : Tendsto (fun n : ℕ => n^2) atTop atTop := tendsto_pow_atTop (by decide)
  have L := (((limW.comp sqLim).mul (limZ.comp sqLim)).sub_const 1).abs
  have zero : Tendsto (fun n : ℕ => |P w (n^2) * P z (n^2) - 1|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      _ (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) (a := 4))
    filter_upwards [eventually_ge_atTop 1] with n hn using productBound hn
  exact (eq_div_iff (by linarith [bounds.1] : Z ≠ 0)).2
    (sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique L zero)))

/-- nt.functions.reciprocal-squares.proof. Both summands vanish at index zero. -/
theorem reciprocal :
    HasSum z Z ∧ 1 < Z ∧ Z ≤ 2 ∧ (∀ N : ℕ, 1 ≤ N → Z - P z N ≤ 1/(N:ℝ)) ∧
    Summable (fun i => |w i|) ∧ HasSum w (1/Z) :=
  ⟨zs.hasSum,bounds.1,bounds.2,fun _ => tail,ws.abs,evaluation ▸ ws.hasSum⟩

end
end Arche.Lessons.ArithmeticFunctions.ReciprocalSquares
