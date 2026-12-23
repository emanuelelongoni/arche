import Mathlib
import Arche.Lessons.LebesgueMeasure.RisingSun

open Set Filter Topology MeasureTheory
namespace Arche.Lessons.LebesgueMeasure.Monotone

open intervalIntegral
noncomputable section

/-- Slopes larger than `C` occur arbitrarily close to `x` on the right. This holds if `D⁺ > C`,
and it implies `D⁺ ≥ C`. The other three conditions are read in the same way. -/
def SteepR (f : ℝ → ℝ) (C x : ℝ) := ∃ᶠ y in 𝓝[>] x, C * (y - x) < f y - f x
def FlatR (f : ℝ → ℝ) (c x : ℝ) := ∃ᶠ y in 𝓝[>] x, f y - f x < c * (y - x)
def SteepL (f : ℝ → ℝ) (C x : ℝ) := ∃ᶠ y in 𝓝[<] x, C * (x - y) < f x - f y
def FlatL (f : ℝ → ℝ) (c x : ℝ) := ∃ᶠ y in 𝓝[<] x, f x - f y < c * (x - y)

/-- A countable family of disjoint open intervals in `(α, β)`, listed by their endpoints. -/
structure Family (α β : ℝ) (K : Set (ℝ × ℝ)) : Prop where
  countable : K.Countable
  disjoint : K.PairwiseDisjoint fun p => Ioo p.1 p.2
  inside : ∀ p ∈ K, α ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ β

/-- The growth of `f` over disjoint intervals adds up to at most the whole growth. -/
private lemma growthSum {α β : ℝ} {f : ℝ → ℝ} (hm : MonotoneOn f (Icc α β))
    {K : Set (ℝ × ℝ)} (hK : Family α β K) (hab : α ≤ β) :
    (∑' p : K, ENNReal.ofReal (f p.1.2 - f p.1.1)) ≤ ENNReal.ofReal (f β - f α) := by
  have : Countable K := hK.countable
  have mem (p : K) : p.1.1 ∈ Icc α β ∧ p.1.2 ∈ Icc α β := by
    obtain ⟨h1,h2,h3⟩ := hK.inside p p.2
    exact ⟨⟨h1,h2.le.trans h3⟩,⟨h1.trans h2.le,h3⟩⟩
  have dis : Pairwise (Function.onFun Disjoint fun p : K => Ioo (f p.1.1) (f p.1.2)) := by
    intro p q hpq
    have hd := hK.disjoint p.2 q.2 (fun h => hpq (Subtype.ext h))
    have hp := (hK.inside p p.2).2.1
    have hq := (hK.inside q q.2).2.1
    rw [Function.onFun, Ioo_disjoint_Ioo] at hd
    rw [Function.onFun, disjoint_left]
    rintro t ⟨a1,a2⟩ ⟨b1,b2⟩
    rcases le_total p.1.2 q.1.2 with h | h
    · rw [min_eq_left h] at hd
      rcases le_max_iff.mp hd with h' | h'
      · exact absurd h' hp.not_ge
      · linarith [hm (mem p).2 (mem q).1 h']
    · rw [min_eq_right h] at hd
      rcases le_max_iff.mp hd with h' | h'
      · linarith [hm (mem q).2 (mem p).1 h']
      · exact absurd h' hq.not_ge
  calc
    _ = ∑' p : K, volume (Ioo (f p.1.1) (f p.1.2)) := by simp only [Real.volume_Ioo]
    _ = volume (⋃ p : K, Ioo (f p.1.1) (f p.1.2)) :=
      (measure_iUnion dis fun _ => measurableSet_Ioo).symm
    _ ≤ volume (Ioo (f α) (f β)) := by
      apply measure_mono
      apply iUnion_subset
      intro p
      exact Ioo_subset_Ioo (hm (left_mem_Icc.mpr hab) (mem p).1 (mem p).1.1)
        (hm (mem p).2 (right_mem_Icc.mpr hab) (mem p).2.2)
    _ = _ := Real.volume_Ioo

/-- The rising sun lemma with the intervals listed by their endpoints. -/
private lemma sun {α β : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc α β)) :
    ∃ K, Family α β K ∧ (∀ p ∈ K, g p.1 ≤ g p.2) ∧
      ∀ x ∈ Ioo α β, (∃ y ∈ Ioc x β, g x < g y) → ∃ p ∈ K, x ∈ Ioo p.1 p.2 := by
  obtain ⟨C,hc,hd,hu,hs⟩ := RisingSun.risingSun hg
  choose! l r h using hs
  refine ⟨(fun S => (l S,r S)) '' C,⟨hc.image _,?_,?_⟩,?_,?_⟩
  · rintro _ ⟨S,hS,rfl⟩ _ ⟨T,hT,rfl⟩ hn
    have := hd hS hT (fun e => hn (by rw [e]))
    simp only [Function.onFun,id] at this ⊢
    rwa [← (h S hS).1,← (h T hT).1]
  · rintro _ ⟨S,hS,rfl⟩
    exact ⟨(h S hS).2.1,(h S hS).2.2.2.1,(h S hS).2.2.1⟩
  · rintro _ ⟨S,hS,rfl⟩
    exact (h S hS).2.2.2.2
  · intro x hx hy
    obtain ⟨S,hS,hxS⟩ : x ∈ ⋃₀ C := hu ▸ ⟨hx,hy⟩
    exact ⟨_,⟨S,hS,rfl⟩,(h S hS).1 ▸ hxS⟩

/-- ana.lebesgue.monotone.proof, step 1 (i): the points steep to the right are covered by
disjoint intervals of total length at most `(f β - f α) / C`. -/
theorem coverSteep {α β C : ℝ} (hab : α ≤ β) (hC : 0 < C) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc α β)) (hm : MonotoneOn f (Icc α β)) :
    ∃ K, Family α β K ∧ (∀ x ∈ Ioo α β, SteepR f C x → ∃ p ∈ K, x ∈ Ioo p.1 p.2) ∧
      (∑' p : K, ENNReal.ofReal (p.1.2 - p.1.1)) ≤ ENNReal.ofReal ((f β - f α) / C) := by
  obtain ⟨K,hK,hg,hcov⟩ := sun (g := fun x => f x - C * x) (hc.sub (by fun_prop))
  refine ⟨K,hK,?_,?_⟩
  · intro x hx hs
    obtain ⟨y,hy,hyx⟩ := (hs.and_eventually (Ioc_mem_nhdsGT hx.2)).exists
    exact hcov x hx ⟨y,hyx,by linarith⟩
  · calc
      _ ≤ ∑' p : K, ENNReal.ofReal C⁻¹ * ENNReal.ofReal (f p.1.2 - f p.1.1) := by
        apply tsum_le_tsum
        intro p
        beta_reduce
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le)]
        apply ENNReal.ofReal_le_ofReal
        rw [le_inv_mul_iff₀ hC]
        linarith [hg p p.2]
      _ ≤ ENNReal.ofReal C⁻¹ * ENNReal.ofReal (f β - f α) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact growthSum hm hK hab
      _ = _ := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le), div_eq_inv_mul]

/-- ana.lebesgue.monotone.proof, step 1 (ii): the points flat to the left are covered by
disjoint intervals on which `f` grows at most with slope `c`. Reflected rising sun lemma. -/
theorem coverFlat {α β c : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc α β)) :
    ∃ K, Family α β K ∧ (∀ x ∈ Ioo α β, FlatL f c x → ∃ p ∈ K, x ∈ Ioo p.1 p.2) ∧
      ∀ p ∈ K, f p.2 - f p.1 ≤ c * (p.2 - p.1) := by
  have hn : ContinuousOn (fun t => f (-t) - c * (-t)) (Icc (-β) (-α)) :=
    (hc.comp continuousOn_neg fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩).sub
      (by fun_prop)
  obtain ⟨K,hK,hg,hcov⟩ := sun hn
  refine ⟨(fun p : ℝ × ℝ => (-p.2,-p.1)) '' K,⟨hK.countable.image _,?_,?_⟩,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hpq
    have hd := hK.disjoint hp hq (fun e => hpq (by rw [e]))
    simp only [Function.onFun] at hd ⊢
    rw [disjoint_left] at hd ⊢
    exact fun t h1 h2 => hd (a := -t) ⟨by linarith [h1.2],by linarith [h1.1]⟩
      ⟨by linarith [h2.2],by linarith [h2.1]⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨h1,h2,h3⟩ := hK.inside p hp
    exact ⟨by linarith,by simpa using h2,by linarith⟩
  · intro x hx hs
    obtain ⟨y,hy,hyx⟩ := (hs.and_eventually (Ico_mem_nhdsLT hx.1)).exists
    obtain ⟨p,hp,hxp⟩ := hcov (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
      ⟨-y,⟨by linarith [hyx.2],by linarith [hyx.1]⟩,by simp only [neg_neg]; linarith⟩
    exact ⟨_,⟨p,hp,rfl⟩,by linarith [hxp.2],by linarith [hxp.1]⟩
  · rintro _ ⟨p,hp,rfl⟩
    have := hg p hp
    simp only at this ⊢
    linarith

/-- Step 2, the iteration: after `m` rounds the covering of the points that are flat to the
left and steep to the right has length at most `(c/C)^m (β - α)`. -/
private lemma rounds {a b c C : ℝ} (h0 : 0 < c) (hC : 0 < C) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) (m : ℕ) :
    ∀ α β, a ≤ α → α ≤ β → β ≤ b →
      volume {x ∈ Ioo α β | FlatL f c x ∧ SteepR f C x} ≤
        ENNReal.ofReal (c / C) ^ m * ENNReal.ofReal (β - α) := by
  induction m with
  | zero =>
    intro α β _ _ _
    rw [pow_zero,one_mul,← Real.volume_Ioo]
    exact measure_mono fun _ h => h.1
  | succ m ih =>
    intro α β ha hab hb
    let Z (α β : ℝ) := {x ∈ Ioo α β | FlatL f c x ∧ SteepR f C x}
    obtain ⟨K,hK,hcov,hgr⟩ := coverFlat (c := c) (hc.mono (Icc_subset_Icc ha hb))
    have : Countable K := hK.countable
    have inner (p : K) : volume (Z p.1.1 p.1.2) ≤
        ENNReal.ofReal (c / C) ^ (m+1) * ENNReal.ofReal (p.1.2 - p.1.1) := by
      obtain ⟨h1,h2,h3⟩ := hK.inside p p.2
      have sub : Icc p.1.1 p.1.2 ⊆ Icc a b := Icc_subset_Icc (ha.trans h1) (h3.trans hb)
      obtain ⟨L,hL,hcov',hlen⟩ := coverSteep h2.le hC (hc.mono sub) (hm.mono sub)
      have : Countable L := hL.countable
      calc
        _ ≤ volume (⋃ q : L, Z q.1.1 q.1.2) := by
          apply measure_mono
          intro x hx
          obtain ⟨q,hq,hxq⟩ := hcov' x hx.1 hx.2.2
          exact mem_iUnion.mpr ⟨⟨q,hq⟩,hxq,hx.2⟩
        _ ≤ ∑' q : L, volume (Z q.1.1 q.1.2) := measure_iUnion_le _
        _ ≤ ∑' q : L, ENNReal.ofReal (c / C) ^ m * ENNReal.ofReal (q.1.2 - q.1.1) := by
          apply tsum_le_tsum
          intro q
          obtain ⟨k1,k2,k3⟩ := hL.inside q q.2
          exact ih _ _ ((ha.trans h1).trans k1) k2.le (k3.trans (h3.trans hb))
        _ ≤ ENNReal.ofReal (c / C) ^ m * ENNReal.ofReal ((f p.1.2 - f p.1.1) / C) := by
          rw [ENNReal.tsum_mul_left]
          gcongr
        _ ≤ ENNReal.ofReal (c / C) ^ m *
            (ENNReal.ofReal (c / C) * ENNReal.ofReal (p.1.2 - p.1.1)) := by
          gcongr
          rw [← ENNReal.ofReal_mul (div_pos h0 hC).le]
          apply ENNReal.ofReal_le_ofReal
          rw [div_mul_eq_mul_div]
          gcongr
          exact hgr p p.2
        _ = _ := by rw [pow_succ,mul_assoc]
    have total : (∑' p : K, ENNReal.ofReal (p.1.2 - p.1.1)) ≤ ENNReal.ofReal (β - α) :=
      growthSum (f := id) monotoneOn_id hK hab
    calc
      _ ≤ volume (⋃ p : K, Z p.1.1 p.1.2) := by
        apply measure_mono
        intro x hx
        obtain ⟨p,hp,hxp⟩ := hcov x hx.1 hx.2.1
        exact mem_iUnion.mpr ⟨⟨p,hp⟩,hxp,hx.2⟩
      _ ≤ ∑' p : K, volume (Z p.1.1 p.1.2) := measure_iUnion_le _
      _ ≤ _ := tsum_le_tsum inner
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        gcongr

/-- Step 2: almost no point is flat to the left and steep to the right. -/
private lemma noCrossing {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) :
    ∀ᵐ x, x ∈ Ioo a b → ∀ c C : ℚ, 0 < c → c < C → ¬(FlatL f c x ∧ SteepR f C x) := by
  have key (c C : ℚ) (h0 : 0 < c) (h1 : c < C) :
      volume {x ∈ Ioo a b | FlatL f c x ∧ SteepR f C x} = 0 := by
    have h0' : (0:ℝ) < c := by exact_mod_cast h0
    have h1' : (c:ℝ) < C := by exact_mod_cast h1
    have hC := h0'.trans h1'
    have lt : ENNReal.ofReal ((c:ℝ) / C) < 1 := by
      rw [ENNReal.ofReal_lt_one]
      exact (div_lt_one hC).mpr h1'
    have lim := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (b - a))
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one lt) (Or.inr ENNReal.ofReal_ne_top)
    rw [zero_mul] at lim
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto lim (Eventually.of_forall fun m =>
      rounds h0' hC hc hm m a b le_rfl hab le_rfl))
  have all : ∀ᵐ x, ∀ c C : ℚ, 0 < c → c < C → ¬(x ∈ Ioo a b ∧ FlatL f c x ∧ SteepR f C x) := by
    refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun C => ?_
    by_cases h : 0 < c ∧ c < C
    · rw [ae_iff]
      exact measure_mono_null (fun x hx => by simpa [h.1,h.2,and_assoc] using hx) (key c C h.1 h.2)
    · exact Eventually.of_forall fun x h0 h1 => absurd ⟨h0,h1⟩ h
  filter_upwards [all] with x hx h c C h0 h1 h2
  exact hx c C h0 h1 ⟨h,h2⟩

/-- Step 2: the upper derivative from the right is finite almost everywhere. -/
private lemma finiteSlope {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) :
    ∀ᵐ x, x ∈ Ioo a b → ∃ n : ℕ, ¬ SteepR f (n+1) x := by
  have bound (n : ℕ) : volume {x ∈ Ioo a b | ∀ n : ℕ, SteepR f (n+1) x} ≤
      ENNReal.ofReal ((f b - f a) / (n+1)) := by
    obtain ⟨K,hK,hcov,hlen⟩ := coverSteep hab (C := n+1) (by positivity) hc hm
    have : Countable K := hK.countable
    calc
      _ ≤ volume (⋃ p : K, Ioo p.1.1 p.1.2) := by
        apply measure_mono
        intro x hx
        obtain ⟨p,hp,h⟩ := hcov x hx.1 (hx.2 n)
        exact mem_iUnion.mpr ⟨⟨p,hp⟩,h⟩
      _ ≤ ∑' p : K, volume (Ioo p.1.1 p.1.2) := measure_iUnion_le _
      _ ≤ _ := by simpa only [Real.volume_Ioo] using hlen
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal ((f b - f a) / ((n:ℝ)+1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (f b - f a)
    simpa [div_eq_mul_inv] using ENNReal.tendsto_ofReal this
  have null := nonpos_iff_eq_zero.mp (ge_of_tendsto lim (Eventually.of_forall bound))
  rw [ae_iff]
  exact measure_mono_null (fun x hx => by simpa [and_assoc] using hx) null

/-- The reflection `x ↦ -f(-x)` exchanges the two sides. -/
private lemma noCrossing' {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) :
    ∀ᵐ x, x ∈ Ioo a b → ∀ c C : ℚ, 0 < c → c < C → ¬(FlatR f c x ∧ SteepL f C x) := by
  have maps : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) :=
    fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have h := noCrossing (f := fun t => -f (-t)) (neg_le_neg hab)
    (hc.comp continuousOn_neg maps).neg
    (fun x hx y hy hxy => neg_le_neg (hm (maps hy) (maps hx) (neg_le_neg hxy)))
  filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h]
    with x hx hab c C h0 h1 ⟨hf,hs⟩
  refine hx ⟨by linarith [hab.2],by linarith [hab.1]⟩ c C h0 h1 ⟨?_,?_⟩
  · have t : Tendsto (fun y : ℝ => -y) (𝓝[>] x) (𝓝[<] (-x)) := tendsto_neg_nhdsGT
    refine t.frequently (hf.mono fun y hy => ?_)
    simp only [neg_neg]; linarith
  · have t : Tendsto (fun y : ℝ => -y) (𝓝[<] x) (𝓝[>] (-x)) := tendsto_neg_nhdsLT
    refine t.frequently (hs.mono fun y hy => ?_)
    simp only [neg_neg]; linarith

/-- Step 2, the chain of inequalities between the four derivatives at one point. -/
private lemma chain {a b x : ℝ} {f : ℝ → ℝ} (hm : MonotoneOn f (Icc a b)) (hx : x ∈ Ioo a b)
    (fin : ∃ n : ℕ, ¬ SteepR f (n+1) x)
    (h1 : ∀ c C : ℚ, 0 < c → c < C → ¬(FlatL f c x ∧ SteepR f C x))
    (h2 : ∀ c C : ℚ, 0 < c → c < C → ¬(FlatR f c x ∧ SteepL f C x)) :
    ∃ d, HasDerivAt f d x := by
  -- not steep means that all slopes are eventually at most `C`, and so not steep for larger `C`
  have flatR {c C : ℝ} (h : c < C) (hn : ¬ SteepR f c x) : FlatR f C x := by
    refine Eventually.frequently ?_
    filter_upwards [not_frequently.mp hn,self_mem_nhdsWithin] with y hy hxy
    have : 0 < (C-c) * (y-x) := mul_pos (sub_pos.mpr h) (sub_pos.mpr hxy)
    linarith
  have steepR {c C : ℝ} (h : c < C) (hn : ¬ FlatR f C x) : SteepR f c x := by
    refine Eventually.frequently ?_
    filter_upwards [not_frequently.mp hn,self_mem_nhdsWithin] with y hy hxy
    have : 0 < (C-c) * (y-x) := mul_pos (sub_pos.mpr h) (sub_pos.mpr hxy)
    linarith
  have steepL {c C : ℝ} (h : c < C) (hn : ¬ FlatL f C x) : SteepL f c x := by
    refine Eventually.frequently ?_
    filter_upwards [not_frequently.mp hn,self_mem_nhdsWithin] with y hy hxy
    have : 0 < (C-c) * (x-y) := mul_pos (sub_pos.mpr h) (sub_pos.mpr hxy)
    linarith
  -- `D⁺ ≤ D₋ ≤ D⁻ ≤ D₊`
  have right (c C : ℚ) (h0 : 0 < c) (h : c < C) : ¬(FlatR f c x ∧ SteepR f C x) := by
    rintro ⟨hf,hs⟩
    obtain ⟨u,hu,hu'⟩ := exists_between h
    obtain ⟨v,hv,hv'⟩ := exists_between hu'
    exact h2 c u h0 hu ⟨hf,steepL (by exact_mod_cast hv)
      fun hl => h1 v C (h0.trans (hu.trans hv)) hv' ⟨hl,hs⟩⟩
  have left (c C : ℚ) (h0 : 0 < c) (h : c < C) : ¬(FlatL f c x ∧ SteepL f C x) := by
    rintro ⟨hf,hs⟩
    obtain ⟨u,hu,hu'⟩ := exists_between h
    obtain ⟨v,hv,hv'⟩ := exists_between hu'
    exact h1 c u h0 hu ⟨hf,steepR (by exact_mod_cast hv)
      fun hl => h2 v C (h0.trans (hu.trans hv)) hv' ⟨hl,hs⟩⟩
  obtain ⟨n,hn⟩ := fin
  have hnl : ¬ SteepL f (((n:ℚ)+3 : ℚ)) x := fun hs =>
    h2 (n+2) (n+3) (by positivity) (by linarith)
      ⟨by push_cast; exact flatR (by linarith) hn,hs⟩
  have near : ∀ᶠ y in 𝓝[≠] x, y ∈ Icc a b :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hxI := Ioo_subset_Icc_self hx
  have low : ∀ᶠ y in 𝓝[≠] x, 0 ≤ slope f x y := by
    filter_upwards [near,self_mem_nhdsWithin] with y hy hne
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with h | h
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm hy hxI h.le)) (sub_nonpos.mpr h.le)
    · exact div_nonneg (sub_nonneg.mpr (hm hxI hy h.le)) (sub_nonneg.mpr h.le)
  have up : ∀ᶠ y in 𝓝[≠] x, slope f x y ≤ n+3 := by
    rw [← nhdsLT_sup_nhdsGT,eventually_sup]
    constructor
    · filter_upwards [not_frequently.mp hnl,self_mem_nhdsWithin] with y hy h
      rw [slope_comm,slope_def_field,div_le_iff₀ (sub_pos.mpr h)]
      push_cast at hy
      linarith
    · filter_upwards [not_frequently.mp hn,self_mem_nhdsWithin] with y hy h
      have : 0 < y - x := sub_pos.mpr h
      rw [slope_def_field,div_le_iff₀ this]
      linarith
  have split {p : ℝ → Prop} (h : ∃ᶠ y in 𝓝[≠] x, p y) :
      (∃ᶠ y in 𝓝[<] x, p y ∧ y < x) ∨ ∃ᶠ y in 𝓝[>] x, p y ∧ x < y := by
    rw [← nhdsLT_sup_nhdsGT,frequently_sup] at h
    exact h.imp (fun h => h.and_eventually self_mem_nhdsWithin)
      (fun h => h.and_eventually self_mem_nhdsWithin)
  obtain ⟨d,hd⟩ := tendsto_of_no_upcrossings (f := 𝓝[≠] x) (u := slope f x)
    (s := range ((↑) : ℚ → ℝ)) Rat.denseRange_cast (by
      rintro _ ⟨c,rfl⟩ _ ⟨C,rfl⟩ hcC ⟨hf,hs⟩
      have hcC : c < C := by exact_mod_cast hcC
      have h0 : 0 < c := by
        obtain ⟨y,hy,hy'⟩ := (hf.and_eventually low).exists
        exact_mod_cast hy'.trans_lt hy
      have F : FlatL f c x ∨ FlatR f c x := (split hf).imp
        (fun h => h.mono fun y ⟨hy,hxy⟩ => by
          rwa [slope_comm,slope_def_field,div_lt_iff₀ (sub_pos.mpr hxy)] at hy)
        (fun h => h.mono fun y ⟨hy,hxy⟩ => by
          rwa [slope_def_field,div_lt_iff₀ (sub_pos.mpr hxy)] at hy)
      have S : SteepL f C x ∨ SteepR f C x := (split hs).imp
        (fun h => h.mono fun y ⟨hy,hxy⟩ => by
          rwa [slope_comm,slope_def_field,lt_div_iff₀ (sub_pos.mpr hxy)] at hy)
        (fun h => h.mono fun y ⟨hy,hxy⟩ => by
          rwa [slope_def_field,lt_div_iff₀ (sub_pos.mpr hxy)] at hy)
      rcases F with F | F <;> rcases S with S | S
      · exact left c C h0 hcC ⟨F,S⟩
      · exact h1 c C h0 hcC ⟨F,S⟩
      · exact h2 c C h0 hcC ⟨F,S⟩
      · exact right c C h0 hcC ⟨F,S⟩)
    (isBoundedUnder_of_eventually_le up) (isBoundedUnder_of_eventually_ge low)
  exact ⟨d,hasDerivAt_iff_tendsto_slope.mpr hd⟩

/-- ana.lebesgue.monotone.proof, step 2: the derivative exists and is finite at almost
every point of `(a, b)`. -/
theorem derivativeExists {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), ∃ d, HasDerivAt f d x := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [noCrossing hab hc hm,noCrossing' hab hc hm,finiteSlope hab hc hm]
    with x h1 h2 h3 hx
  exact chain hm hx (h3 hx) (h1 hx) (h2 hx)

private def diff (F : ℝ → ℝ) (h x : ℝ) := h⁻¹ * (F (x+h) - F x)

private lemma estimate {a b h : ℝ} (hh : 0 < h)
    {F : ℝ → ℝ} (hc : Continuous F) (hm : Monotone F)
    (endpt : ∀ x ≥ b, F x = F b) :
    (∫ x in a..b, diff F h x) ≤ F b - F a := by
  have int (u v) := hc.intervalIntegrable u v (μ := volume)
  have shift : Continuous (fun x => F (x+h)) := hc.comp (continuous_id.add continuous_const)
  unfold diff
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (shift.intervalIntegrable _ _) (int _ _),
    integral_comp_add_right]
  have cancel : (∫ x in a+h..b+h, F x) - (∫ x in a..b, F x) =
      (∫ x in b..b+h, F x) - ∫ x in a..a+h, F x := by
    linarith [integral_add_adjacent_intervals (int a (a+h)) (int (a+h) (b+h)),
      integral_add_adjacent_intervals (int a b) (int b (b+h))]
  rw [cancel]
  have hi := integral_mono_on (show b ≤ b+h by linarith) (int b (b+h))
    (intervalIntegrable_const (c := F b)) (fun x hx => (endpt x hx.1).le)
  have lo := integral_mono_on (show a ≤ a+h by linarith)
    (intervalIntegrable_const (c := F a)) (int a (a+h)) (fun _ hx => hm hx.1)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hi lo
  rw [inv_mul_le_iff₀ hh]
  linarith

/-- ana.lebesgue.monotone.proof, step 3. Fatou on forward differences.
At points where differentiability fails Lean's derivative is zero. -/
theorem derivativeBound {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) :
    IntervalIntegrable (deriv f) volume a b ∧ (∫ x in a..b, deriv f x) ≤ f b - f a := by
  let p := fun x => max a (min x b)
  have hp (x) : p x ∈ Icc a b := ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩
  let F := f ∘ p
  have cont : Continuous F := hc.comp_continuous (by unfold p; fun_prop) hp
  have mono : Monotone F := fun _ _ h => hm (hp _) (hp _) (by unfold p; gcongr)
  have agree (x) (hx : x ∈ Icc a b) : F x = f x := by
    simp [F,p,min_eq_left hx.2,max_eq_right hx.1]
  have last (x) (hx : b ≤ x) : F x = F b := by simp [F,p,min_eq_right hx]
  let h (n : ℕ) := 1 / ((n:ℝ)+1)
  have pos (n) : 0 < h n := by unfold h; positivity
  have tends : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (pos n).ne'⟩
  let μ := volume.restrict (Ioo a b)
  let G (n : ℕ) := diff F (h n)
  have cg (n) : Continuous (G n) := by unfold G diff; fun_prop
  have nn (n x) : 0 ≤ G n x :=
    mul_nonneg (inv_nonneg.mpr (pos n).le)
      (sub_nonneg.mpr (mono (le_add_of_nonneg_right (pos n).le)))
  have est (n) : (∫⁻ x, ENNReal.ofReal (G n x) ∂μ) ≤ ENNReal.ofReal (f b - f a) := by
    have e := estimate (a := a) (pos n) cont mono last
    rw [agree b (right_mem_Icc.mpr hab),agree a (left_mem_Icc.mpr hab),
      integral_of_le hab,← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at e
    have ig : Integrable (G n) μ :=
      ((cg n).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal ig (Eventually.of_forall (nn n))]
    exact ENNReal.ofReal_le_ofReal e
  have point : ∀ᵐ x ∂μ, 0 ≤ deriv f x ∧ ENNReal.ofReal (deriv f x) ≤
      liminf (fun n => ENNReal.ofReal (G n x)) atTop := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))] with x hx
    by_cases hd : DifferentiableAt ℝ f x
    · have eq : F =ᶠ[𝓝 x] f := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using agree y (Ioo_subset_Icc_self hy)
      have t : Tendsto (fun n => G n x) atTop (𝓝 (deriv f x)) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp (hd.hasDerivAt.congr_of_eventuallyEq eq)).comp tends
      exact ⟨ge_of_tendsto t (Eventually.of_forall fun n => nn n x),
        (ENNReal.tendsto_ofReal t).liminf_eq.ge⟩
    · simp [deriv_zero_of_not_differentiableAt hd]
  have fatou := lintegral_liminf_le' (μ := μ) (u := atTop)
    (f := fun n x => ENNReal.ofReal (G n x)) (fun n => (cg n).measurable.ennreal_ofReal.aemeasurable)
  have bound := (lintegral_mono_ae (point.mono fun _ hx => hx.2)).trans
    (fatou.trans (liminf_le_of_frequently_le (Eventually.of_forall est).frequently))
  have integ : Integrable (deriv f) μ := by
    refine ⟨(measurable_deriv f).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (point.mono fun _ hx => hx.1)]
    exact bound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr integ,?_⟩
  rw [integral_of_le hab,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    integral_eq_lintegral_of_nonneg_ae (point.mono fun _ hx => hx.1)
      (measurable_deriv f).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr
      (hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)))

/-- ana.lebesgue.monotone.proof. A continuous increasing function on `[a, b]` has a finite
derivative at almost every point of `(a, b)`; the derivative is integrable, and its integral
is at most `f b - f a`. (`deriv f` is `0` on the null set where no derivative exists.) -/
theorem monotone {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) :
    (∀ᵐ x ∂volume.restrict (Ioo a b), ∃ d, HasDerivAt f d x) ∧
      IntervalIntegrable (deriv f) volume a b ∧ (∫ x in a..b, deriv f x) ≤ f b - f a :=
  ⟨derivativeExists hab hc hm,derivativeBound hab hc hm⟩

end
end Arche.Lessons.LebesgueMeasure.Monotone
