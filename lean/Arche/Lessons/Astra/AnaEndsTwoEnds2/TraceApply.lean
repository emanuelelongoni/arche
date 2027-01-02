import Arche.Lessons.Astra.AnaEndsTwoEnds2.Trace
import Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisData

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.TraceApply
open Set Filter Real Topology Shared OneEnd Sturm Green BasisData
noncomputable section

def Parseval (P : Coeff) (w : ℝ → ℝ) (U : ℕ → ℝ → ℝ) : Prop :=
  ∀ f g : ℝ → ℝ, ContinuousOn f P.I → ContinuousOn g P.I →
    HasSum (fun i => (∫ s in P.a..P.b, f s * w s * U i s) * (∫ s in P.a..P.b, g s * w s * U i s))
      (∫ s in P.a..P.b, f s * w s * g s)

def Result (P : Coeff) (w : ℝ → ℝ) (Λ : ℕ → ℝ) (U : ℕ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ P.I, ∀ s ∈ P.I, HasSum (fun i => U i x * U i s / Λ i) (G x s) ∧
    Summable (fun i => |U i x * U i s / Λ i|)) ∧
  HasSum (fun i => 1 / Λ i) (∫ x in P.a..P.b, G x x * w x)

variable {P : Coeff} {q w u v y z : ℝ → ℝ} {l r : BC} {Λ : ℕ → ℝ} {U V : ℕ → ℝ → ℝ}

theorem trace (d : Data P q w l r Λ U V) (reg : Regular P q l r)
    (hl : Fits P q l P.a u v) (hr : Fits P q r P.b y z) (parseval : Parseval P w U) :
    Result P w Λ U (kernel P u v y z) := by
  let G := kernel P u v y z
  have ne (i : ℕ) : Λ i ≠ 0 := by
    intro h
    have e := (d.eig i).1
    simp only [h, Complex.ofReal_zero, zero_mul] at e
    exact (d.eig i).2 (reg _ _ e)
  have c (i : ℕ) : ContinuousOn (fun s => (Λ i : ℂ) * cx w s * cx (U i) s) P.I :=
    (continuousOn_const.mul (cc d.cw)).mul (cc (d.cu i))
  refine Trace.kernel P.lt d.cw d.pw d.cu (Green.continuous hl hr) d.lim d.orth parseval ?_ ?_
  · intro x hx i
    obtain ⟨_,a⟩ := solve d.cq reg hl hr (c i)
    have e := Green.unique reg a (d.eig i).1 hx
    apply (eq_div_iff (ne i)).mpr
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_mul_const]
    refine Eq.trans ?_ e
    congr 1
    funext s
    simp only [cx, Complex.ofReal_mul]
    ring
  · intro f cf i
    let H x := ∫ s in P.a..P.b, G x s * w s * f s
    have cf' : ContinuousOn (cx (fun s => w s * f s)) P.I := cc (d.cw.mul cf)
    obtain ⟨Z,a⟩ := solve d.cq reg hl hr cf'
    have ek : (fun x => ∫ s in P.a..P.b, (G x s : ℂ) * cx (fun t => w t * f t) s) =
        cx H := by
      funext x
      simp only [H,cx,← intervalIntegral.integral_ofReal,Complex.ofReal_mul,mul_assoc]
    unfold G at ek
    rw [ek] at a
    have e := Identity.exchange (d.eig i).1 a (c i) cf'
    apply (eq_div_iff (ne i)).mpr
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_mul_const]
    refine Eq.trans ?_ (e.trans ?_)
    · change (∫ s in P.a..P.b, ((H s * w s * U i s : ℝ) : ℂ) * (Λ i : ℂ)) = _
      congr 1
      funext s
      simp only [cx, Complex.ofReal_mul]
      ring
    · congr 1
      funext s
      simp only [cx, Complex.ofReal_mul]
      ring

def freq (n : ℕ) : ℝ := ((n:ℝ)+1)^2 * π^2
def wave (n : ℕ) (x : ℝ) := √2 * sin (((n:ℝ)+1)*π*x)
def flux (n : ℕ) (x : ℝ) := √2 * (((n:ℝ)+1)*π * cos (((n:ℝ)+1)*π*x))

lemma wave_norm (n : ℕ) : (∫ x : ℝ in 0..1, wave n x ^ 2) = 1 := by
  let a := ((n:ℝ)+1)*π
  have a0 : a ≠ 0 := by unfold a; positivity
  have sa : sin a = 0 := by unfold a; exact_mod_cast sin_nat_mul_pi (n + 1)
  have e x : wave n x ^ 2 = 2 * sin (a*x)^2 := by
    unfold wave a
    rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun y => sin y ^ 2) a0, integral_sin_sq]
  simp only [mul_zero, mul_one, sin_zero, sa, zero_mul, smul_eq_mul]
  norm_num
  field_simp

lemma wave_eigen (n : ℕ) : Eigen unitRope 0 1 held held (freq n) (cx (wave n)) (cx (flux n)) := by
  let a := ((n:ℝ)+1)*π
  have sa : sin a = 0 := by unfold a; exact_mod_cast sin_nat_mul_pi (n + 1)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    have d1 : HasDerivAt (wave n) (flux n x) x := by
      convert (((hasDerivAt_id' x).const_mul a).sin.const_mul √2) using 1
      · rfl
      unfold flux a
      ring
    have d2 : HasDerivAt (flux n) (-(freq n) * wave n x) x := by
      convert ((((hasDerivAt_id' x).const_mul a).cos.const_mul a).const_mul √2) using 1
      · rfl
      unfold freq wave a
      ring
    simp only [Coeff.r,unitRope,cx, Pi.zero_apply, Pi.one_apply, Complex.ofReal_zero,
      Complex.ofReal_one, inv_one, one_mul, mul_one, zero_mul, zero_sub]
    exact ⟨d1.ofReal_comp.hasDerivWithinAt, by
      simpa only [Complex.ofReal_mul,Complex.ofReal_neg,neg_mul] using!
        d2.ofReal_comp.hasDerivWithinAt (s := Icc 0 1)⟩
  · simp [BC.holds,held,unitRope,cx,wave]
  · have e : wave n 1 = 0 := by unfold wave; rw [mul_one,sa,mul_zero]
    simp [BC.holds,held,unitRope,cx,e]
  · intro he
    have e : (∫ x : ℝ in 0..1, wave n x ^ 2) = ∫ _x : ℝ in 0..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro x hx
      have hx' : wave n x = 0 := Complex.ofReal_eq_zero.mp (he hx)
      simp [hx']
    rw [wave_norm] at e
    simp at e

lemma wave_count (n : ℕ) : {x ∈ Ioo (0:ℝ) 1 | wave n x = 0}.ncard = n := by
  let a := (n:ℝ)+1
  have ap : 0 < a := by unfold a; positivity
  let j (k : ℤ) := (k:ℝ)/a
  have mono : StrictMono j := fun i k h =>
    (div_lt_div_iff_of_pos_right ap).mpr (Int.cast_lt.mpr h)
  have eq : {x ∈ Ioo (0:ℝ) 1 | wave n x = 0} = j '' Ioc 0 (n:ℤ) := by
    ext x
    constructor
    · rintro ⟨hx,hz⟩
      have s : sin (a * π * x) = 0 := (mul_eq_zero.mp hz).resolve_left (by positivity)
      obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp s
      rw [mul_right_comm a π x] at hk
      have e := (mul_left_inj' pi_ne_zero).mp hk
      refine ⟨k, ⟨?_,?_⟩, (div_eq_iff ap.ne').mpr (e.trans (mul_comm _ _))⟩
      · exact_mod_cast (show (0:ℝ) < k by rw [e]; exact mul_pos ap hx.1)
      · have h : (k:ℝ) < (n:ℝ)+1 := by rw [e]; exact mul_lt_of_lt_one_right ap hx.2
        have h' : k < (n:ℤ)+1 := by exact_mod_cast h
        omega
    · rintro ⟨k,hk,rfl⟩
      have kp : (0:ℝ) < k := by exact_mod_cast hk.1
      have kn : (k:ℝ) ≤ n := by exact_mod_cast hk.2
      refine ⟨⟨div_pos kp ap, (div_lt_one ap).mpr (by unfold a; linarith)⟩, ?_⟩
      apply mul_eq_zero.mpr
      right
      refine sin_eq_zero_iff.mpr ⟨k, ?_⟩
      change (k:ℝ)*π = a * π * (k/a)
      field_simp
  rw [eq,mono.injective.injOn.ncard_image,← Finset.coe_Ioc,Set.ncard_coe_finset,Int.card_Ioc]
  simp

lemma ropeData : Data unitRope 0 1 held held freq wave flux := by
  refine ⟨continuousOn_const,continuousOn_const,fun _ _ => one_pos,?_,?_,?_,wave_eigen,?_⟩
  · intro i j hij
    exact mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (by exact add_lt_add_left (Nat.cast_lt.mpr hij) 1)
        (by positivity) (by decide)) (by positivity)
  · have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht).atTop_mul_const (by positivity)
  · obtain ⟨Λ,U,V,_,_,spec,_,simple,count,_⟩ := Tones.certificate (P := unitRope)
      (q := 0) (w := 1) continuousOn_const continuousOn_const (fun _ _ => one_pos) held held
    have same (m : ℕ) : freq m = Λ m := by
      obtain ⟨n,h⟩ := (spec _).mp ⟨_,_,wave_eigen m⟩
      have e := wave_eigen m
      rw [h] at e
      obtain ⟨c,hc,hcU,_⟩ := (simple n _ _).mp e
      have eq : {x ∈ Ioo (0:ℝ) 1 | wave m x = 0} = {x ∈ Ioo unitRope.a unitRope.b | U n x = 0} := by
        ext x
        simp only [mem_ofPred_eq]
        refine and_congr_right fun hx => ?_
        have he := hcU (show x ∈ unitRope.I from Ioo_subset_Icc_self hx)
        simp only [cx, Pi.smul_apply, smul_eq_mul] at he
        rw [← Complex.ofReal_eq_zero, he, mul_eq_zero, or_iff_right hc, Complex.ofReal_eq_zero]
      have idn := wave_count m
      rw [eq, (count n).2] at idn
      subst n
      exact Complex.ofReal_injective h
    simpa only [funext same] using spec
  · intro n
    simpa only [unitRope,Pi.one_apply,one_mul] using wave_norm n

def Basel : Prop :=
  (∀ x : ℝ, kernel unitRope id (fun _ => 1) (fun t => 1-t) (fun _ => -1) x x = x*(1-x)) ∧
  HasSum (fun i : ℕ => 1 / (((i:ℝ)+1)^2 * π^2)) (1 / 6) ∧
  HasSum (fun i : ℕ => 1 / ((i:ℝ)+1)^2) (π^2 / 6)

theorem basel (parseval : Parseval unitRope 1 wave) : Basel := by
  obtain ⟨reg,hl,hr,_,kg⟩ := Green.rope
  refine ⟨fun x => by simpa using kg x x, Trace.basel ?_⟩
  have ht := (trace ropeData reg hl hr parseval).2
  simp only [kg, min_self, max_self, Pi.one_apply, mul_one] at ht
  exact ht

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.TraceApply
