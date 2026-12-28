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
      by have hn : s-p ≠ 0 := sub_ne_zero.mpr (Ne.symm h); fun_prop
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
    · obtain ⟨u,v⟩ := abs_le.mp (abs_re_le_norm p)
      obtain ⟨w,t⟩ := abs_le.mp (abs_im_le_norm p)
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
    have hv : DifferentiableAt ℂ (fun w : ℂ => s / (s-w)) z := by
      have hn : s-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne); fun_prop
    refine (gDiff one_pos h0 h1 ?_).mul hv
    intro h
    rcases zeros h1 h with ⟨n, hn⟩ | hn
    · refine ht (memTriv.mpr ⟨n, ?_, hn⟩)
      rw [hn] at z1; simp at z1
      have : (n : ℝ) < m + 1 := by linarith
      have : n < m + 1 := by exact_mod_cast this
      omega
    · exact hb (memBox.mpr ⟨⟨h, hn⟩, abs_le.mpr ⟨z3, z4⟩⟩)

private lemma rectBound (s : ℂ) {m : ℕ} {T : ℝ} (hm : 10 ≤ (m:ℝ)) (hs : 2 * ‖s‖ ≤ m)
    (ht : (m:ℝ) ≤ T) (ht' : T ≤ (m:ℝ)+1) {B : ℝ} (hB : 0 < B)
    (hb : ∀ z : ℂ, |z.re| ≤ U m → |z.im| ≤ T → (|z.re| = U m ∨ |z.im| = T) →
        ‖deriv ζ z / ζ z‖ ≤ B * Real.log m ^ 2) :
    ‖Shared.rect (kernel s) (-(U m)) (U m) (-T) T‖ ≤
      48 * B * ‖s‖ * (Real.log m ^ 2 / m) := by
  let D := B * Real.log m ^ 2 / (m : ℝ) * (‖s‖ / ((m:ℝ)/2))
  have hD : 0 ≤ D := by unfold D; positivity
  have mp : 0 < (m:ℝ) := by linarith
  have up : 0 < U m := by unfold U; positivity
  have tp : 0 < T := by linarith
  have edge (z : ℂ) (r : |z.re| ≤ U m) (i : |z.im| ≤ T) (e : |z.re| = U m ∨ |z.im| = T) :
      ‖kernel s z‖ ≤ D := by
    have zl : (m:ℝ) ≤ ‖z‖ := by
      rcases e with h|h
      · unfold U at h; linarith [abs_re_le_norm z]
      · linarith [abs_im_le_norm z]
    have sl : (m:ℝ)/2 ≤ ‖s-z‖ := by rw [norm_sub_rev]; linarith [norm_sub_norm_le z s]
    simp only [kernel,g,Perron.f,ofReal_one,one_cpow,norm_mul,norm_neg,one_div,
      norm_inv,norm_div]
    rw [← div_eq_mul_inv,← norm_div]
    unfold D
    gcongr
    exact hb z r i e
  have seg {a : ℝ} (ha : 0 < a) (ha' : a ≤ 3*(m:ℝ)) (f : ℝ → ℂ)
      (hf : ∀ x, |x| ≤ a → ‖f x‖ ≤ D) : ‖∫ x in (-a)..a, f x‖ ≤ D * (6*(m:ℝ)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D) (fun x hx => hf x ?_)).trans ?_
    · rw [uIoc_of_le (by linarith)] at hx
      exact abs_le.mpr ⟨hx.1.le,hx.2⟩
    rw [abs_of_pos (by linarith)]
    gcongr; linarith
  have h (y : ℝ) (hy : |y| = T) :
      ‖∫ x in (-(U m))..(U m), kernel s (x + y * I)‖ ≤ D * (6*(m:ℝ)) := by
    refine seg up (by unfold U; linarith) _ fun x hx => ?_
    exact edge _ (by simpa using hx) (by simp [hy]) (.inr (by simp [hy]))
  have v (x : ℝ) (hx : |x| = U m) :
      ‖I * ∫ y in (-T)..T, kernel s (x + y * I)‖ ≤ D * (6*(m:ℝ)) := by
    rw [norm_mul,norm_I,one_mul]
    refine seg tp (by linarith) _ fun y hy => ?_
    exact edge _ (by simp [hx]) (by simpa using hy) (.inl (by simp [hx]))
  unfold Shared.rect
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (h (-T) (by simp [tp.le]))
    (h T (abs_of_pos tp)))) (v _ (abs_of_pos up)))) (v (-(U m)) (by simp [up.le]))).trans ?_)
  unfold D
  exact le_of_eq (by field_simp; ring)


private lemma boxLim (s : ℂ) : Tendsto (fun T => ∑ z ∈ box T, term s z) atTop
    (𝓝 (∑' z : strip, term s z)) := by
  classical
  have ht : Tendsto (fun T => (box T).subtype (· ∈ strip)) atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro x y h z hz
      obtain ⟨a,b⟩ := memBox.mp (Finset.mem_subtype.mp hz)
      exact Finset.mem_subtype.mpr (memBox.mpr ⟨a,b.trans h⟩)
    · intro z
      exact ⟨|z.val.im|, Finset.mem_subtype.mpr (memBox.mpr ⟨z.property,le_rfl⟩)⟩
  exact ((mainSummable s).hasSum.comp ht).congr fun T =>
    Finset.sum_subtype_of_mem (term s) (p := (· ∈ strip)) (fun z hz => (memBox.mp hz).1)

theorem formula {s : ℂ} (h1 : s ≠ 1) (hz : ζ s ≠ 0) :
    deriv ζ s / ζ s = Real.log (2*π) - s/(s-1) + (∑' z : strip, term s z) -
      ∑' k, evenTerm s k := by
  by_cases h0 : s = 0
  · subst s
    simp [term,evenTerm,Continuation.logValue]
  obtain ⟨B,hB,good⟩ := bounds
  choose! T ht hk hb using good
  have hn : ∀ᶠ n : ℕ in atTop, 10 ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop 10)
  have hs : ∀ᶠ n : ℕ in atTop, 2 * ‖s‖ ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hT : Tendsto T atTop atTop :=
    tendsto_atTop_mono' _ (hn.mono fun n h => (ht n h).1) tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n ^ 2 / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have vanish : Tendsto (fun m => Shared.rect (kernel s) (-(U m)) (U m) (-T m) (T m))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => 48 * B * ‖s‖ * (Real.log n ^ 2 / n)) ?_ ?_
    · filter_upwards [hn,hs] with n h h'
      exact rectBound s h h' (ht n h).1 (ht n h).2 hB (hb n h)
    · simpa using hlog.const_mul (48 * B * ‖s‖)
  have calcLim := ((tendsto_const_nhds (x := deriv ζ s / ζ s + s/(s-1) -
    (Real.log (2*π) : ℂ))).sub ((boxLim s).comp hT)).add
      ((evenSummable s).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have hZ := tendsto_nhds_unique ((calcLim.const_mul (2 * π * I)).congr' (f₂ :=
      fun m => Shared.rect (kernel s) (-(U m)) (U m) (-T m) (T m)) (by
        filter_upwards [hn,hs] with n h h'
        exact (rectangle h0 h1 hz h h' (ht n h).1 (hk n h)).symm)) vanish
  have nz : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast (by positivity : (2:ℝ)*π ≠ 0)) I_ne_zero
  have he := (mul_eq_zero.mp hZ).resolve_left nz
  linear_combination he


private def diff (y : ℝ) (k : ℕ) := 1 / ((k:ℝ)+1) - 1 / ((k:ℝ)+1+y)

private lemma asReal {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    evenTerm (↑(2*y)) k = ↑(diff y k / 2) := by
  have hp : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hq : (k:ℂ) + 1 + (y:ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (k:ℝ)+1+y ≠ 0)
  unfold evenTerm diff
  push_cast
  rw [← mul_add]
  field_simp
  ring

private lemma diffSum {y : ℝ} (hy : 0 ≤ y) : Summable (diff y) := by
  rw [← Complex.summable_ofReal]
  refine ((evenSummable (↑(2*y))).mul_right 2).congr fun k => ?_
  rw [asReal hy]; push_cast; ring

private lemma natural (n : ℕ) : HasSum (diff n) (harmonic n : ℝ) := by
  induction n with
  | zero => simp [show diff 0 = fun _ => 0 by funext; simp [diff]]
  | succ n ih =>
    let f (k : ℕ) : ℝ := 1 / ((k:ℝ)+1+n)
    have hf : Tendsto f atTop (𝓝 0) := by
      simp only [f,one_div]
      exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ (n:ℝ) (tendsto_atTop_add_const_right _ 1
          tendsto_natCast_atTop_atTop))
    rw [(diffSum (Nat.cast_nonneg _)).hasSum_iff_tendsto_nat]
    have L := (ih.tendsto_sum_nat.add (tendsto_const_nhds (x := f 0))).sub hf
    rw [harmonic_succ]
    push_cast
    have hf0 : f 0 = ((n:ℝ)+1)⁻¹ := by simp [f,add_comm]
    rw [hf0,sub_zero] at L
    refine L.congr fun m => ?_
    rw [← hf0,add_sub_assoc,← Finset.sum_range_sub' f m,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [diff,f,Nat.cast_add,Nat.cast_one]
    ring


private lemma approx (x : ℝ) (hx : 2 ≤ x) :
    ‖(∑' k, evenTerm (x:ℂ) k) - (Real.log x : ℂ)/2‖ ≤ 1 := by
  let y := x/2
  have hy : 1 ≤ y := by unfold y; linarith
  have yp : 0 ≤ y := by linarith
  have mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      (∑' k, diff a k) ≤ ∑' k, diff b k := by
    apply (diffSum ha).tsum_le_tsum _ (diffSum (ha.trans hab))
    intro k
    unfold diff
    gcongr
  have hl : Real.log y ≤ ∑' k, diff y k := by
    refine (log_le_harmonic_floor y yp).trans ?_
    rw [← (natural ⌊y⌋₊).tsum_eq]
    exact mono (Nat.cast_nonneg _) (Nat.floor_le yp)
  have hu : (∑' k, diff y k) ≤ 1 + Real.log x := by
    apply (mono yp (Nat.lt_floor_add_one y).le).trans
    rw [← Nat.cast_succ,(natural (⌊y⌋₊+1)).tsum_eq]
    refine (harmonic_le_one_add_log _).trans ?_
    rw [Nat.cast_succ]
    gcongr
    unfold y at *
    linarith [Nat.floor_le yp]
  have he : (∑' k, evenTerm (x:ℂ) k) = ↑((∑' k, diff y k)/2) := by
    rw [← tsum_div_const,ofReal_tsum]
    refine tsum_congr fun k => ?_
    have := asReal yp k
    rwa [show 2*y=x by unfold y; ring] at this
  rw [he,← ofReal_ofNat (n := 2),← ofReal_div,← ofReal_sub,norm_real,Real.norm_eq_abs]
  unfold y at hl
  rw [Real.log_div (by linarith) (by norm_num)] at hl
  exact abs_le.mpr ⟨by linarith [Real.log_two_lt_d9],by linarith⟩

theorem growth : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ‖(∑' z : strip, term (x:ℂ) z) - (Real.log x : ℂ)/2‖ ≤ C := by
  let A := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2
  refine ⟨A + ‖(Real.log (2*π) : ℂ)‖ + 2 + 1, fun x hx => ?_⟩
  have hp : 1 < (x:ℂ).re := by simp; linarith
  have h1 : (x:ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt (show 1 < x by linarith))
  have hf := formula h1 (riemannZeta_ne_zero_of_one_lt_re hp)
  have hr : ‖(x:ℂ)/(x-1)‖ ≤ 2 := by
    rw [norm_div,← ofReal_one,← ofReal_sub,norm_real,norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos (by linarith),abs_of_pos (by linarith)]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have e : (∑' z : strip, term (x:ℂ) z) - (Real.log x : ℂ)/2 =
      deriv ζ x / ζ x - Real.log (2*π) + (x:ℂ)/(x-1) +
      ((∑' k, evenTerm (x:ℂ) k) - (Real.log x : ℂ)/2) := by rw [hf]; ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (rightBound (by simpa using hx)) le_rfl)) hr))
      (approx x hx))

theorem certificate : Summable (fun z : strip => (ord z : ℝ) / ‖z.val‖^2) ∧
    (∀ s : ℂ, s ≠ 1 → ζ s ≠ 0 →
      Summable (fun z : strip => term s z) ∧ Summable (evenTerm s) ∧
      deriv ζ s / ζ s = Real.log (2*π) - s/(s-1) + (∑' z : strip, term s z) -
        ∑' k, evenTerm s k) ∧
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ‖(∑' z : strip, term (x:ℂ) z) - (Real.log x : ℂ)/2‖ ≤ C :=
  ⟨reciprocal,fun s h1 hz => ⟨mainSummable s,evenSummable s,formula h1 hz⟩,growth⟩

end Arche.Lessons.Astra.NtOscillation1.Zeros
