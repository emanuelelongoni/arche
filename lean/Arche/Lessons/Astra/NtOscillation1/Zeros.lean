import Arche.Lessons.ExplicitFormula.FormulaShift

/-! The partial fraction expansion of the logarithmic derivative of the Riemann zeta function. -/

open Set Filter Complex MeasureTheory
open scoped Topology Real
open Arche.Lessons.ExplicitFormula
open Arche.Lessons.ExplicitFormula.Zeros
open Arche.Lessons.ExplicitFormula.Symmetry
open Arche.Lessons.ExplicitFormula.FormulaShift

noncomputable section
namespace Arche.Lessons.Astra.NtOscillation1.Zeros
local notation "ζ" => riemannZeta

def weight (z : ℂ) : ℝ := (ord z : ℝ) / ‖z‖^2
def term (s z : ℂ) : ℂ := (ord z : ℂ) * (s / (z * (s-z)))
def evenTerm (s : ℂ) (k : ℕ) : ℂ := s / (2 * ((k:ℂ)+1) * (2*((k:ℂ)+1)+s))

private def band (n : ℕ) := (box ((n:ℝ)+1)).filter (fun z => (n:ℝ) ≤ |z.im|)

private lemma totals : Summable (fun n => ∑ z ∈ band n, weight z) := by
  classical
  obtain ⟨C,hC,h,-⟩ := zerosControl
  have bound (n : ℕ) (hn : 2 ≤ (n:ℝ)) :
      (∑ z ∈ band n, (ord z : ℝ)) ≤ 8 * C * (n:ℝ) ^ (1/2:ℝ) := by
    have sub : band n ⊆ near n ∪ near (-n) := by
      intro z hz
      obtain ⟨hb,hl⟩ := Finset.mem_filter.mp hz
      obtain ⟨hs,hu⟩ := memBox.mp hb
      rw [Finset.mem_union,memNear,memNear]
      rcases le_total 0 z.im with ha|ha
      · rw [abs_of_nonneg ha] at hl hu
        exact .inl ⟨hs,abs_le.mpr ⟨by linarith,by linarith⟩⟩
      · rw [abs_of_nonpos ha] at hl hu
        exact .inr ⟨hs,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    have hlog : Real.log ((n:ℝ)+2) ≤ 4 * (n:ℝ) ^ (1/2:ℝ) := by
      calc _ ≤ Real.log ((n:ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith)
           _ ≤ _ := by rw [Real.log_pow]; norm_num; linarith [Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) n)
                           (by norm_num : (0:ℝ) < 1/2)]
    have pos : ∀ z : ℂ, 0 ≤ (ord z : ℝ) := fun _ => by positivity
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => pos z)).trans ?_
    have hu := Finset.sum_union_inter (s₁ := near n) (s₂ := near (-n)) (f := fun z => (ord z : ℝ))
    have hn₁ := h n
    have hn₂ := h (-(n:ℝ))
    rw [abs_neg] at hn₂
    rw [abs_of_nonneg (Nat.cast_nonneg n)] at hn₁ hn₂
    have hn₃ : (0:ℝ) ≤ ∑ z ∈ near n ∩ near (-n), (ord z : ℝ) :=
      Finset.sum_nonneg fun z _ => pos z
    linarith [mul_le_mul_of_nonneg_left hlog hC.le]
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left (8*C)) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun z _ => show 0 ≤ weight z by
    unfold weight; positivity))]
  calc
    _ ≤ ∑ z ∈ band n, (ord z : ℝ) / (n:ℝ)^2 := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hz' := (Finset.mem_filter.mp hz).2.trans (abs_im_le_norm z)
      unfold weight
      gcongr
    _ ≤ 8*C * (n:ℝ)^(1/2:ℝ) / (n:ℝ)^2 := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (bound n hn') (by positivity)
    _ = _ := by
      have e : (n:ℝ)^2 = (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(3/2:ℝ) := by
        rw [← Real.rpow_add np]; norm_num
      rw [e]
      have h := Real.rpow_pos_of_pos np (1/2)
      field_simp

theorem reciprocal : Summable (fun z : strip => weight z) := by
  classical
  have pos : ∀ z, 0 ≤ weight z := by intro; unfold weight; positivity
  apply summable_of_sum_le (c := ∑' n, ∑ z ∈ band n, weight z) (fun z : strip => pos z)
  intro S
  let j (z : strip) := ⌊|z.val.im|⌋₊
  rw [← Finset.sum_fiberwise_of_maps_to (fun z (_ : z ∈ S) => Finset.mem_image_of_mem j
    (show z ∈ S by assumption))]
  refine le_trans ?_ (totals.sum_le_tsum (S.image j) (fun _ _ => Finset.sum_nonneg fun z _ => pos z))
  refine Finset.sum_le_sum fun n _ => ?_
  let Q := S.filter (fun z => j z = n)
  have sub : Q.image Subtype.val ⊆ band n := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    rw [← (Finset.mem_filter.mp hu).2]
    exact Finset.mem_filter.mpr ⟨memBox.mpr ⟨u.property,(Nat.lt_floor_add_one _).le⟩,
      Nat.floor_le (abs_nonneg _)⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f := weight) sub (fun z _ _ => pos z)
  rwa [Finset.sum_image (Subtype.val_injective.injOn)] at le

theorem mainSummable (s : ℂ) : Summable (fun z : strip => term s z) := by
  classical
  refine Summable.of_norm_bounded_eventually (reciprocal.mul_left (2 * ‖s‖)) ?_
  have hfin : {z : strip | ‖z.val‖ < 2 * ‖s‖}.Finite := by
    refine ((boxFinite (2*‖s‖)).preimage Subtype.val_injective.injOn).subset ?_
    exact fun z hz => ⟨z.property, (abs_im_le_norm _).trans (le_of_lt hz)⟩
  filter_upwards [hfin.compl_mem_cofinite] with z hz
  have z0 : z.val ≠ 0 := by
    intro e
    have hh := z.property.2.1
    rw [e] at hh
    exact (lt_irrefl 0) hh
  have zp : 0 < ‖z.val‖ := norm_pos_iff.mpr z0
  have h : 2 * ‖s‖ ≤ ‖z.val‖ := not_lt.mp hz
  have h' : ‖z.val‖ / 2 ≤ ‖s-z.val‖ := by
    rw [norm_sub_rev]; linarith [norm_sub_norm_le z.val s]
  rw [term,norm_mul,Complex.norm_natCast,norm_div,norm_mul]
  calc _ ≤ (ord z.val : ℝ) * (‖s‖ / (‖z.val‖ * (‖z.val‖ / 2))) := by gcongr
       _ = _ := by unfold weight; field_simp

theorem evenSummable (s : ℂ) : Summable (evenTerm s) := by
  have H : Summable (fun k : ℕ => ‖s‖ * (1 / ((k:ℝ) + 1)^2)) := by
    simpa using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left ‖s‖
  refine Summable.of_norm_bounded_eventually_nat H ?_
  filter_upwards [eventually_ge_atTop ⌈‖s‖⌉₊] with k hk
  have hs : ‖s‖ ≤ (k:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  let a : ℂ := 2 * ((k:ℂ)+1)
  have ha : ‖a‖ = 2 * ((k:ℝ)+1) := by
    have hk' : ‖(k:ℂ)+1‖ = (k:ℝ)+1 := by exact_mod_cast Complex.norm_natCast (k+1)
    rw [show a = 2 * ((k:ℂ)+1) from rfl,norm_mul,hk',Complex.norm_ofNat]
  have he : (k:ℝ) + 1 ≤ ‖a+s‖ := by
    have := norm_sub_norm_le a (-s)
    rw [norm_neg,sub_neg_eq_add,ha] at this
    linarith
  change ‖s / (a * (a+s))‖ ≤ _
  rw [norm_div,norm_mul,ha,mul_one_div,sq]
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) k]

private def kernel (s z : ℂ) := g 1 z * (s / (s-z))
private def value (s p : ℂ) :=
  if p = s then deriv ζ s / ζ s else res 1 p * (s / (s-p))

private lemma residues' {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hz : ζ s ≠ 0) (p : ℂ) :
    Tendsto (fun z => (z-p) * kernel s z) (𝓝[≠] p) (𝓝 (value s p)) := by
  by_cases h : p = s
  · subst p
    have E : value s s = g 1 s * (-s) := by
      simp [value,g,Perron.f]
      field_simp
    rw [E]
    refine (((gDiff one_pos h0 h1 hz).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).mul_const (-s)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz'
    have := sub_ne_zero.mpr (Ne.symm (show z ≠ s from hz'))
    rw [kernel, ← neg_sub s z]
    field_simp
  · rw [value, ite_eq_right h]
    have ht : ContinuousAt (fun z : ℂ => s / (s-z)) p :=
      by have hn : s-p ≠ 0 := sub_ne_zero.mpr h.symm; fun_prop
    exact ((residues one_pos p).mul (ht.tendsto.mono_left nhdsWithin_le_nhds)).congr
      fun z => by simp only [kernel,mul_assoc]

private lemma sumVal {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hz : ζ s ≠ 0) (H : ℝ) (m : ℕ) :
    ∑ p ∈ insert s (insert 1 (insert 0 (box H ∪ triv m))), value s p =
      deriv ζ s / ζ s + s/(s-1) - Real.log (2*π) -
        (∑ p ∈ box H, term s p) + ∑ k ∈ Finset.range (m+1), evenTerm s k := by
  have b1 {p : ℂ} (h : p ∈ box H) : 0 < p.re ∧ p.re < 1 := (memBox.mp h).1.2
  have t1 {p : ℂ} (h : p ∈ triv m) : p.re < 0 := by
    obtain ⟨n, -, rfl⟩ := memTriv.mp h
    simp; positivity
  have n0 : (0 : ℂ) ∉ box H ∪ triv m := fun h => by
    rcases Finset.mem_union.mp h with h | h
    · simpa using (b1 h).1
    · simpa using t1 h
  have n1 : (1 : ℂ) ∉ insert 0 (box H ∪ triv m) := fun h => by
    rcases Finset.mem_insert.mp h with h | h
    · exact one_ne_zero h
    rcases Finset.mem_union.mp h with h | h
    · simpa using (b1 h).2
    · have := t1 h; simp at this; linarith
  have dj : Disjoint (box H) (triv m) := Finset.disjoint_left.mpr fun p h k => by
    linarith [(b1 h).1, t1 k]
  have ns : s ∉ insert 1 (insert 0 (box H ∪ triv m)) := by
    simp only [Finset.mem_insert, Finset.mem_union, not_or]
    refine ⟨h1,h0,fun h => hz (memBox.mp h).1.1,fun h => hz ?_⟩
    apply (leftZeros (t1 h).le h0).mpr
    obtain ⟨n,_,hn⟩ := memTriv.mp h
    exact ⟨n,hn⟩
  have r1 : value s 1 = s/(s-1) := by simp [value,h1.symm,res]
  have r0 : value s 0 = -Real.log (2 * π) := by simp [value,h0.symm,res,h0]
  have B : ∑ p ∈ box H, value s p = -∑ p ∈ box H, term s p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : p ≠ 1 := by rintro rfl; simpa using (b1 hp).2
    have hp0 : p ≠ 0 := by rintro rfl; simpa using (b1 hp).1
    have hps : p ≠ s := by rintro rfl; exact hz (memBox.mp hp).1.1
    simp [value,hps,res,hp1,hp0,term,div_eq_mul_inv]; ring
  have E : ∑ p ∈ triv m, value s p = ∑ k ∈ Finset.range (m+1), evenTerm s k := by
    rw [triv, Finset.sum_image (fun a _ b _ h => by
      have : (a : ℂ) = b := by linear_combination (-1/2) * h
      exact_mod_cast this)]
    refine Finset.sum_congr rfl fun n hn => ?_
    have n2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have o : ord (-(2 * ((n : ℂ) + 1))) = 1 := by
      rw [ord, analyticOrderNatAt, trivialSimple]; rfl
    have hp1 : -(2 * ((n : ℂ) + 1)) ≠ 1 := fun h => by
      have := congrArg re h; simp at this; linarith [n.cast_nonneg (α := ℝ)]
    have hp0 : -(2 * ((n : ℂ) + 1)) ≠ 0 := by simpa using n2
    have hps : -(2 * ((n : ℂ) + 1)) ≠ s := fun eq =>
      ns (by simp only [Finset.mem_insert, Finset.mem_union]
             exact .inr (.inr (.inr (memTriv.mpr ⟨n,by simpa using hn,eq.symm⟩))))
    simp [value,hps,res,hp1,hp0,evenTerm,o,div_eq_mul_inv,add_comm s]; ring
  rw [Finset.sum_insert ns,Finset.sum_insert n1,Finset.sum_insert n0,Finset.sum_union dj,r1,r0,B,E]
  simp only [value,ite_true]
  ring

private def U (n : ℕ) : ℝ := 2 * (n:ℝ) + 3

private lemma bounds : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 10 ≤ (n:ℝ) →
    ∃ T ∈ Icc (n:ℝ) (n+1),
      (∀ z : ℂ, |z.im| = T → -1 ≤ z.re → z.re ≤ 3 → ζ z ≠ 0) ∧
      ∀ z : ℂ, |z.re| ≤ U n → |z.im| ≤ T → (|z.re| = U n ∨ |z.im| = T) →
        ‖deriv ζ z / ζ z‖ ≤ B * Real.log n ^ 2 := by
  obtain ⟨C,hC,-,-,leftB⟩ := zerosControl
  obtain ⟨K,hK,hh⟩ := heights
  let A := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2
  refine ⟨2*C+K+|A|,by positivity,fun n hn => ?_⟩
  obtain ⟨T,⟨hT,hT'⟩,good⟩ := hh n hn
  refine ⟨T,⟨hT,hT'⟩,fun z zi zl zr => (good z zi zl zr).1, fun z zr zi edge => ?_⟩
  have L1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have L2 : 1 ≤ Real.log n ^ 2 := by nlinarith
  by_cases hr : 2 ≤ z.re
  · refine (rightBound hr).trans ((le_abs_self A).trans ?_)
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ 2*C+K)).trans
      (le_mul_of_one_le_right (by positivity) L2)
  by_cases hl : z.re ≤ -1
  · have hd (k : ℕ) : 1/4 ≤ ‖z - (-(2 * ((k : ℂ) + 1)))‖ := by
      rcases edge with e|e
      · rw [abs_of_nonpos (by linarith : z.re ≤ 0)] at e
        have := abs_re_le_norm (z - (-(2 * ((k : ℂ) + 1))))
        have ee : (z - (-(2 * ((k : ℂ) + 1)))).re = ((2 * ((k : ℤ) - n) - 1 : ℤ) : ℝ) := by
          unfold U at e; simp; linarith
        rw [ee, ← Int.cast_abs] at this
        have : (1 : ℤ) ≤ |2 * ((k : ℤ) - n) - 1| := Int.one_le_abs (by omega)
        have : (1 : ℝ) ≤ ((|2 * ((k : ℤ) - n) - 1| : ℤ) : ℝ) := by exact_mod_cast this
        linarith
      · have := abs_im_le_norm (z - (-(2 * ((k : ℂ) + 1))))
        rw [show (z - (-(2 * ((k : ℂ) + 1)))).im = z.im by simp,e] at this
        linarith
    have zl := (abs_re_le_norm z)
    have hl' : 0 < ‖z‖ := by linarith [neg_le_abs z.re]
    have L : Real.log (2 * ‖z‖) ≤ 2 * Real.log n ^ 2 := by
      calc _ ≤ Real.log ((n:ℝ)^2) := Real.log_le_log (by positivity) (by
              unfold U at zr; nlinarith [norm_le_abs_re_add_abs_im z])
           _ ≤ _ := by rw [Real.log_pow]; norm_num; nlinarith
    refine (leftB z hl hd).trans ((mul_le_mul_of_nonneg_left L hC.le).trans ?_)
    rw [← mul_assoc,mul_comm C]
    gcongr; linarith [abs_nonneg A]
  have e : |z.im| = T := edge.resolve_left (by
    unfold U; exact ne_of_lt (abs_lt.mpr ⟨by linarith, by linarith⟩))
  refine (good z e (by linarith) (by linarith)).2.trans ?_
  gcongr; linarith [abs_nonneg A]

private lemma rectangle {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hz : ζ s ≠ 0)
    {m : ℕ} {T' : ℝ} (hm : 10 ≤ (m:ℝ)) (hs : 2 * ‖s‖ ≤ m) (ht : (m:ℝ) ≤ T')
    (hK : ∀ z : ℂ, |z.im| = T' → -1 ≤ z.re → z.re ≤ 3 → ζ z ≠ 0) :
    Shared.rect (kernel s) (-(U m)) (U m) (-T') T' = 2 * π * I *
      (deriv ζ s / ζ s + s/(s-1) - Real.log (2*π) -
        (∑ p ∈ box T', term s p) + ∑ k ∈ Finset.range (m+1), evenTerm s k) := by
  rw [← sumVal h0 h1 hz]
  unfold U
  refine Shared.residue (by linarith) (by linarith) _ _ ?_ ?_ (fun p _ => residues' h0 h1 hz p)
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_union] at hp
    rcases hp with rfl | rfl | rfl | h | h
    · obtain ⟨u,v⟩ := abs_le.mp (abs_re_le_norm s)
      obtain ⟨w,t⟩ := abs_le.mp (abs_im_le_norm s)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
    · obtain ⟨h1, h2⟩ := memBox.mp h
      have ne : |p.im| ≠ T' := fun k => (hK p k (by linarith [h1.2.1]) (by linarith [h1.2.2])) h1.1
      obtain ⟨a, b⟩ := abs_lt.mp (lt_of_le_of_ne h2 ne)
      exact ⟨⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩, a, b⟩
    · obtain ⟨n, hn, rfl⟩ := memTriv.mp h
      have : (n : ℝ) ≤ m := by exact_mod_cast hn
      have := n.cast_nonneg (α := ℝ)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  ·
    rintro z ⟨⟨z1, z2⟩, z3, z4⟩ hz
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
    obtain ⟨hne, h1, h0, hb, ht⟩ := hz
    refine DifferentiableAt.mul (gDiff one_pos h0 h1 ?_) ((differentiableAt_const _).div
      ((differentiableAt_const _).sub differentiableAt_id) (sub_ne_zero.mpr hne.symm))
    intro h
    rcases zeros h1 h with ⟨n, hn⟩ | hn
    · refine ht (memTriv.mpr ⟨n, ?_, hn⟩)
      rw [hn] at z1; simp at z1
      have : (n : ℝ) < m + 1 := by linarith
      have : n < m + 1 := by exact_mod_cast this
      omega
    · exact hb (memBox.mpr ⟨⟨h, hn⟩, abs_le.mpr ⟨z3, z4⟩⟩)
#check @Finset.sum_union_inter
#check Finset.sum_subtype_of_mem
#check harmonic_succ
#check log_le_harmonic_floor
#check hasSum_telescoping_of_tendsto
#check intervalIntegral.norm_integral_le_of_norm_le_const
