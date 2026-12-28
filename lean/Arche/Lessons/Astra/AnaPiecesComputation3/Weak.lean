import Arche.Lessons.Astra.AnaPiecesComputation3.Shared

namespace Arche.Lessons.Astra.AnaPiecesComputation3.Weak
open Shared MeasureTheory Set
noncomputable section

abbrev sq := I ×ˢ I
abbrev μ : Measure (ℝ × ℝ) := volume.restrict sq
local instance : IsFiniteMeasure μ := by
  exact ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩

abbrev U (f : F) := Function.uncurry f
abbrev L (f : F) := MemLp (U f) 2 μ
def vol (v : F) := ∫ p, U v p ∂μ
def pair (a b : F) := ∫ p, U a p * U b p ∂μ
def energy (a b : F) := pair a a + pair b b

/-- Integration by parts for the weak derivatives of the zero extension.
Testing up to the edges encodes the zero boundary condition. -/
def Hzero (v dx dy : F) :=
  L v ∧ L dx ∧ L dy ∧
  (∀ a ax : F, OnSq a → OnSq ax → PartialX a ax → pair a dx = -pair ax v) ∧
  (∀ b by' : F, OnSq b → OnSq by' → PartialY b by' → pair b dy = -pair by' v)

def Solution (u gx gy : F) :=
  Hzero u gx gy ∧ ∀ v dx dy : F, Hzero v dx dy → pair dx gx + pair dy gy = vol v

lemma lp {a : F} (ha : OnSq a) : L a := by
  have hc : IsCompact sq := isCompact_Icc.prod isCompact_Icc
  have ms := hc.measurableSet
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn ha
  refine MemLp.of_bound (ha.aestronglyMeasurable ms) C ?_
  filter_upwards [ae_restrict_mem ms] with x hx using hC x hx

lemma product : μ = (volume.restrict I).prod (volume.restrict I) := by
  rw [μ, sq, Measure.volume_eq_prod, Measure.prod_restrict]

lemma avg_eq {a : F} (ha : OnSq a) : avg a = vol a := by
  have h := (lp ha).integrable (by norm_num)
  rw [vol, product, integral_prod _ (by rwa [← product])]
  simp only [avg, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, I,
    U]
  rfl

lemma row {a : F} (ha : OnSq a) {y : ℝ} (hy : y ∈ I) :
    ContinuousOn (fun x => a x y) I :=
  ha.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,hy⟩)
lemma col {a : F} (ha : OnSq a) {x : ℝ} (hx : x ∈ I) :
    ContinuousOn (a x) I :=
  ha.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h => ⟨hx,h⟩)

lemma parts {a ax v vx : ℝ → ℝ} (ha : ∀ x ∈ I, HasDerivWithinAt a (ax x) I x)
    (hv : ∀ x ∈ I, HasDerivWithinAt v (vx x) I x)
    (hc : ContinuousOn ax I) (hd : ContinuousOn vx I) (h0 : v 0 = 0) (h1 : v 1 = 0) :
    (∫ x in I, a x * vx x) = -(∫ x in I, ax x * v x) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a := (0:ℝ)) (b := 1) (u := a) (v := v) (u' := ax) (v' := vx)
    (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one])
    (hc.intervalIntegrable_of_Icc zero_le_one) (hd.intervalIntegrable_of_Icc zero_le_one)
  simpa [h0,h1,I,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc] using h

lemma mulInt {a b : F} (ha : L a) (hb : L b) :
    Integrable (fun p => U a p * U b p) μ := ha.integrable_mul hb

lemma test {v dx dy : F} (h : Trial v dx dy) : Hzero v dx dy := by
  obtain ⟨hv,hx,hy,dxv,dyv,z⟩ := h
  refine ⟨lp hv,lp hx,lp hy,?_,?_⟩
  · intro a ax ha hc dh
    rw [pair,pair,product,integral_prod_symm _ (by rw [← product]; exact mulInt (lp ha) (lp hx)),
      integral_prod_symm _ (by rw [← product]; exact mulInt (lp hc) (lp hv)),← integral_neg]
    apply setIntegral_congr_fun measurableSet_Icc
    intro y my
    exact parts (a := fun t => a t y) (v := fun t => v t y)
      (fun x mx => dh x mx y my) (fun x mx => dxv x mx y my)
      (row hc my) (row hx my) (z y my).1 (z y my).2.1
  · intro b by' hb hc dh
    rw [pair,pair,product,integral_prod _ (by rw [← product]; exact mulInt (lp hb) (lp hy)),
      integral_prod _ (by rw [← product]; exact mulInt (lp hc) (lp hv)),← integral_neg]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x mx
    exact parts (dh x mx) (dyv x mx) (col hc mx) (col hy mx) (z x mx).2.2.1 (z x mx).2.2.2

lemma sqAvg {a b : F} (ha : OnSq a) (hb : OnSq b) :
    avg (fun x y => (a x y)^2 + (b x y)^2) = energy a b := by
  rw [avg_eq (show OnSq (fun x y => (a x y)^2 + (b x y)^2) from (ha.pow 2).add (hb.pow 2)),
    energy,pair,pair,← integral_add (mulInt (lp ha) (lp ha)) (mulInt (lp hb) (lp hb))]
  simp [vol,U,Function.uncurry,pow_two]

lemma tangent {a b : F} (ha : L a) (hb : L b) :
    2 * pair a b ≤ pair a a + pair b b := by
  rw [pair,pair,pair,← integral_add (mulInt ha ha) (mulInt hb hb), ← integral_const_mul]
  apply integral_mono ((mulInt ha hb).const_mul _) ((mulInt ha ha).add (mulInt hb hb))
  intro z
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (U a z - U b z)]

lemma below {u gx gy v dx dy : F} (h : Solution u gx gy) (hv : Trial v dx dy) :
    2 * avg v - avg (fun x y => (dx x y)^2 + (dy x y)^2) ≤ vol u := by
  rw [avg_eq hv.1, sqAvg hv.2.1 hv.2.2.1, energy]
  linarith [h.2 _ _ _ h.1, h.2 _ _ _ (test hv), tangent (lp hv.2.1) h.1.2.1,
    tangent (lp hv.2.2.1) h.1.2.2.1]

lemma above {u gx gy a b : F} (h : Solution u gx gy) (hf : Flux a b) :
    vol u ≤ avg (fun x y => (a x y)^2 + (b x y)^2) := by
  obtain ⟨ha,hb,ax,by',hc,hd,px,py,div⟩ := hf
  have eq : pair a gx + pair b gy = vol u := by
    rw [h.1.2.2.2.1 a ax ha hc px, h.1.2.2.2.2 b by' hb hd py, ← neg_add,
      pair, pair, ← integral_add (mulInt (lp hc) h.1.1) (mulInt (lp hd) h.1.1),
      ← integral_neg,vol]
    apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    rintro ⟨x,y⟩ ⟨mx,my⟩
    change -(ax x y * u x y + by' x y * u x y) = u x y
    rw [← add_mul,div x mx y my]
    ring
  rw [sqAvg ha hb,energy]
  linarith [h.2 _ _ _ h.1, tangent (lp ha) h.1.2.1,tangent (lp hb) h.1.2.2.1]

end
end Arche.Lessons.Astra.AnaPiecesComputation3.Weak
