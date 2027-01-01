import Arche.Lessons.DigitPairs.Defs

/-!
# Pairs of digits: the limit of the shares

If `S b` takes from each class modulo `b` a point of smallest size, the share of the pairs of
digits without a carry tends to the volume of the set `Pairs`.
-/

namespace Arche.Lessons.DigitPairs.Limit

open Arche.Lessons.DigitPairs.Defs Set Filter Topology MeasureTheory
open scoped Pointwise

/-! ### Classes and representatives -/

theorem mem_multiples₂ {b : ℕ} {p : ℤ × ℤ} :
    p ∈ multiples₂ b ↔ ∃ m n : ℤ, p = ((b : ℤ) * m, (b : ℤ) * n) := by
  simp only [multiples₂, multiples, AddSubgroup.mem_prod, Int.mem_zmultiples_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨m, n, Prod.ext hm hn⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩

theorem size_nonneg (p : ℤ × ℤ) : 0 ≤ size p := by
  unfold size
  nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]

/-- A set of coset representatives has as many elements as there are cosets. -/
theorem ncard_reps {G : Type*} [AddGroup G] {H : AddSubgroup G} {X : Set G} (h : IsReps H X) :
    X.ncard = H.index := by
  rw [AddSubgroup.index, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun x : X => (QuotientAddGroup.mk x.1 : G ⧸ H)) ⟨?_, ?_⟩)
  · intro x y hxy
    have h1 : -x.1 + y.1 ∈ H := QuotientAddGroup.eq.1 hxy
    exact Subtype.ext ((h y.1).unique ⟨x.2, h1⟩ ⟨y.2, by simp⟩)
  · intro q
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, ⟨hx, hg⟩, -⟩ := h g
    exact ⟨⟨x, hx⟩, QuotientAddGroup.eq.2 hg⟩

theorem index_multiples₂ (b : ℕ) : (multiples₂ b).index = b ^ 2 := by
  simp [multiples₂, multiples, AddSubgroup.index_prod, Int.index_zmultiples, sq]

/-- For every `b ≥ 1` (in fact for every `b`) one can choose from each class modulo `b` an element
for which `x² + xy + y²` is smallest. -/
theorem exists_hexagonal (b : ℕ) (_hb : 1 ≤ b) : ∃ X, IsHexagonal b X := by
  have key : ∀ q : (ℤ × ℤ) ⧸ multiples₂ b, ∃ p : ℤ × ℤ, (QuotientAddGroup.mk p = q) ∧
      ∀ r : ℤ × ℤ, QuotientAddGroup.mk r = q → size p ≤ size r := by
    intro q
    obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨p, hp, hmin⟩ := (measure fun p : ℤ × ℤ => (size p).toNat).wf.has_min
      {p : ℤ × ℤ | QuotientAddGroup.mk p = q} ⟨g, hg⟩
    refine ⟨p, hp, fun r hr => ?_⟩
    have h1 : ¬ (size r).toNat < (size p).toNat := hmin r hr
    have := size_nonneg p
    have := size_nonneg r
    omega
  choose f hf hmin using key
  refine ⟨range f, fun g => ⟨f (QuotientAddGroup.mk g), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩, ?_⟩
  · exact QuotientAddGroup.eq.1 (hf _)
  · rintro _ ⟨⟨q, rfl⟩, h⟩
    rw [← QuotientAddGroup.eq.2 h, hf]
  · rintro _ ⟨q, rfl⟩ r h
    exact hmin q r ((QuotientAddGroup.eq.2 h).symm.trans (hf q))

/-! ### Smallest points and the hexagon -/

/-- Points of smallest size satisfy the inequalities of the closed hexagon. -/
theorem closed_of_min {b : ℕ} (hb : 1 ≤ b) {p : ℤ × ℤ}
    (h : ∀ q, -p + q ∈ multiples₂ b → size p ≤ size q) :
    |2 * p.1 + p.2| ≤ b ∧ |p.1 + 2 * p.2| ≤ b ∧ |p.1 - p.2| ≤ b := by
  obtain ⟨x, y⟩ := p
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have key : ∀ m n : ℤ, 0 ≤ (b : ℤ) * (m * (2 * x + y) + n * (x + 2 * y)
      + b * (m ^ 2 + m * n + n ^ 2)) := by
    intro m n
    have := h (x + b * m, y + b * n) (mem_multiples₂.2 ⟨m, n, by ext <;> simp⟩)
    simp only [size] at this
    linarith
  have key' := fun m n => nonneg_of_mul_nonneg_right (key m n) hb'
  have h1 := key' 1 0
  have h2 := key' (-1) 0
  have h3 := key' 0 1
  have h4 := key' 0 (-1)
  have h5 := key' 1 (-1)
  have h6 := key' (-1) 1
  norm_num at h1 h2 h3 h4 h5 h6
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> simp only <;> linarith

/-- The inequality behind the uniqueness: a linear form that is small on the six shortest vectors
is smaller than the quadratic form on every vector of the lattice except `0`. -/
theorem form_pos {b u v m n : ℤ} (hu : |u| < b) (hv : |v| < b) (huv : |u - v| < b)
    (hmn : ¬ (m = 0 ∧ n = 0)) : 0 < m * u + n * v + b * (m ^ 2 + m * n + n ^ 2) := by
  rw [abs_lt] at hu hv huv
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨hw1, hw2⟩ := huv
  have hb : 0 < b := by linarith
  have step : ∀ c : ℤ, c ≤ m ^ 2 + m * n + n ^ 2 → -(b * c) < m * u + n * v →
      0 < m * u + n * v + b * (m ^ 2 + m * n + n ^ 2) := by
    intro c h1 h2
    have := mul_le_mul_of_nonneg_left h1 hb.le
    linarith
  rcases le_total 0 m with hm | hm <;> rcases le_total 0 n with hn | hn
  · have hq : (m + n) ≤ m ^ 2 + m * n + n ^ 2 := by
      nlinarith [mul_nonneg hm hn, Int.le_self_sq m, Int.le_self_sq n]
    refine step _ hq ?_
    rcases hm.eq_or_lt with rfl | hm'
    · have : 0 < n := by omega
      nlinarith
    · nlinarith [mul_pos hm' (by linarith : 0 < b + u), mul_nonneg hn (by linarith : 0 ≤ b + v)]
  · rcases le_total 0 (m + n) with hs | hs
    · have hq : m ≤ m ^ 2 + m * n + n ^ 2 := by
        nlinarith [mul_nonneg hs (neg_nonneg.2 hn), Int.le_self_sq m, Int.le_self_sq (m + n), Int.le_self_sq (-n)]
      refine step _ hq ?_
      rcases hs.eq_or_lt with hs' | hs'
      · have : 0 < m := by omega
        have hn' : n = -m := by omega
        subst hn'
        nlinarith [mul_pos this (by linarith : 0 < b + (u - v))]
      · nlinarith [mul_pos hs' (by linarith : 0 < b + u),
          mul_nonneg (neg_nonneg.2 hn) (by linarith : 0 ≤ b + (u - v))]
    · have hq : (-n) ≤ m ^ 2 + m * n + n ^ 2 := by
        nlinarith [mul_nonneg (neg_nonneg.2 hs) hm, Int.le_self_sq m, Int.le_self_sq (-(m + n)), Int.le_self_sq (-n)]
      refine step _ hq ?_
      rcases hs.eq_or_lt with hs' | hs'
      · have : 0 < m := by omega
        have hn' : n = -m := by omega
        subst hn'
        nlinarith [mul_pos this (by linarith : 0 < b + (u - v))]
      · nlinarith [mul_pos (neg_pos.2 hs') (by linarith : 0 < b - v),
          mul_nonneg hm (by linarith : 0 ≤ b + (u - v))]
  · rcases le_total 0 (m + n) with hs | hs
    · have hq : n ≤ m ^ 2 + m * n + n ^ 2 := by
        nlinarith [mul_nonneg hs (neg_nonneg.2 hm), Int.le_self_sq n, Int.le_self_sq (m + n), Int.le_self_sq (-m)]
      refine step _ hq ?_
      rcases hs.eq_or_lt with hs' | hs'
      · have : 0 < n := by omega
        have hn' : m = -n := by omega
        subst hn'
        nlinarith [mul_pos this (by linarith : 0 < b - (u - v))]
      · nlinarith [mul_pos hs' (by linarith : 0 < b + v),
          mul_nonneg (neg_nonneg.2 hm) (by linarith : 0 ≤ b - (u - v))]
    · have hq : (-m) ≤ m ^ 2 + m * n + n ^ 2 := by
        nlinarith [mul_nonneg (neg_nonneg.2 hs) hn, Int.le_self_sq n, Int.le_self_sq (-(m + n)), Int.le_self_sq (-m)]
      refine step _ hq ?_
      rcases hs.eq_or_lt with hs' | hs'
      · have : 0 < n := by omega
        have hn' : m = -n := by omega
        subst hn'
        nlinarith [mul_pos this (by linarith : 0 < b - (u - v))]
      · nlinarith [mul_pos (neg_pos.2 hs') (by linarith : 0 < b - u),
          mul_nonneg hn (by linarith : 0 ≤ b - (u - v))]
  · have hq : (-(m + n)) ≤ m ^ 2 + m * n + n ^ 2 := by
      nlinarith [mul_nonneg (neg_nonneg.2 hm) (neg_nonneg.2 hn), Int.le_self_sq (-m), Int.le_self_sq (-n)]
    refine step _ hq ?_
    rcases hm.eq_or_lt with rfl | hm'
    · have : n < 0 := by omega
      nlinarith
    · nlinarith [mul_pos (neg_pos.2 hm') (by linarith : 0 < b - u),
        mul_nonneg (neg_nonneg.2 hn) (by linarith : 0 ≤ b - v)]

/-- A point of the open hexagon is the only smallest point of its class, so every choice of
smallest points contains it. -/
theorem mem_of_open {b : ℕ} {X : Set (ℤ × ℤ)} (hX : IsHexagonal b X) {p : ℤ × ℤ}
    (h1 : |2 * p.1 + p.2| < b) (h2 : |p.1 + 2 * p.2| < b) (h3 : |p.1 - p.2| < b) : p ∈ X := by
  obtain ⟨r, ⟨hr, hrp⟩, -⟩ := hX.1 p
  have hle := hX.2 r hr p hrp
  obtain ⟨m, n, hmn⟩ := mem_multiples₂.1 (by simpa using neg_mem hrp : -p + r ∈ multiples₂ b)
  by_cases h0 : m = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have : r = p := by
      have : -p + r = 0 := by rw [hmn]; ext <;> simp
      exact (neg_add_eq_zero.1 this).symm
    exact this ▸ hr
  · exfalso
    have hr1 : r.1 = p.1 + b * m := by
      have := congrArg Prod.fst hmn
      simp at this
      linarith
    have hr2 : r.2 = p.2 + b * n := by
      have := congrArg Prod.snd hmn
      simp at this
      linarith
    have hpos := form_pos (u := 2 * p.1 + p.2) (v := p.1 + 2 * p.2) h1 h2
      (by rwa [show 2 * p.1 + p.2 - (p.1 + 2 * p.2) = p.1 - p.2 by ring]) h0
    have hb : (0 : ℤ) < b := (abs_nonneg _).trans_lt h1
    have := mul_pos hb hpos
    simp only [size, hr1, hr2] at hle
    linarith

/-! ### The open and the closed set of pairs -/

/-- The open hexagon. -/
def HexO (x y : ℝ) : Prop := |2 * x + y| < 1 ∧ |x + 2 * y| < 1 ∧ |x - y| < 1

/-- `Pairs` with strict inequalities. -/
def PairsO : Set (Fin 4 → ℝ) :=
  {p | HexO (p 0) (p 1) ∧ HexO (p 2) (p 3) ∧ HexO (p 0 + p 2) (p 1 + p 3)}

theorem HexO.hex {x y : ℝ} (h : HexO x y) : Hex x y := ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem pairsO_subset : PairsO ⊆ Pairs := fun _ h => ⟨h.1.hex, h.2.1.hex, h.2.2.hex⟩

theorem isClosed_pairs : IsClosed Pairs := by
  simp only [Pairs, Hex, ofPred_and]
  repeat' apply IsClosed.inter
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

theorem isOpen_pairsO : IsOpen PairsO := by
  simp only [PairsO, HexO, ofPred_and]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

theorem hex_convex {x y x' y' s t : ℝ} (h : Hex x y) (h' : Hex x' y') (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : Hex (s * x + t * x') (s * y + t * y') := by
  simp only [Hex, abs_le] at *
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := h
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩ := h'
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem convex_pairs : Convex ℝ Pairs := by
  intro p hp q hq s t hs ht hst
  refine ⟨hex_convex hp.1 hq.1 hs ht hst, hex_convex hp.2.1 hq.2.1 hs ht hst, ?_⟩
  have := hex_convex hp.2.2 hq.2.2 hs ht hst
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  convert this using 1 <;> ring

theorem hexO_smul {x y t : ℝ} (h : Hex x y) (h0 : 0 ≤ t) (h1 : t < 1) : HexO (t * x) (t * y) := by
  have key : ∀ z : ℝ, |z| ≤ 1 → |t * z| < 1 := fun z hz => by
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [abs_nonneg z]
  refine ⟨?_, ?_, ?_⟩
  · convert key _ h.1 using 2; ring
  · convert key _ h.2.1 using 2; ring
  · convert key _ h.2.2 using 2; ring

theorem closure_pairsO : closure PairsO = Pairs := by
  refine (closure_minimal pairsO_subset isClosed_pairs).antisymm fun p hp => ?_
  have hlim : Tendsto (fun t : ℝ => t • p) (𝓝[<] 1) (𝓝 p) := by
    have : Tendsto (fun t : ℝ => t • p) (𝓝 1) (𝓝 ((1 : ℝ) • p)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  refine ⟨hexO_smul hp.1 ht.1.le ht.2, hexO_smul hp.2.1 ht.1.le ht.2, ?_⟩
  have := hexO_smul hp.2.2 ht.1.le ht.2
  simp only [Pi.smul_apply, smul_eq_mul]
  rwa [← mul_add, ← mul_add]

theorem frontier_pairs : volume (frontier Pairs) = 0 := convex_pairs.addHaar_frontier volume

theorem interior_pairs : interior Pairs = PairsO := by
  refine Subset.antisymm (fun p hp => ?_) (interior_maximal pairsO_subset isOpen_pairsO)
  -- a point of the interior is a contraction of a point of `Pairs`
  have hlim : Tendsto (fun t : ℝ => t • p) (𝓝[>] 1) (𝓝 p) := by
    have : Tendsto (fun t : ℝ => t • p) (𝓝 1) (𝓝 ((1 : ℝ) • p)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht1⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 hp)).and
    self_mem_nhdsWithin).exists
  have ht1 : 1 < t := ht1
  have h0 : 0 ≤ t⁻¹ := by positivity
  have h1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
  have hc : ∀ x : ℝ, t⁻¹ * (t * x) = x := fun x => by field_simp
  have e1 := hexO_smul ht.1 h0 h1
  have e2 := hexO_smul ht.2.1 h0 h1
  have e3 := hexO_smul ht.2.2 h0 h1
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hc] at e1 e2 e3
  exact ⟨e1, e2, e3⟩

theorem frontier_pairsO : volume (frontier PairsO) = 0 := by
  refine measure_mono_null ?_ frontier_pairs
  rw [← interior_pairs]
  exact frontier_interior_subset

theorem volume_pairsO : volume.real PairsO = volume.real Pairs := by
  rw [← closure_pairsO, measureReal_def, measureReal_def,
    measure_closure_of_null_frontier frontier_pairsO]

theorem isBounded_pairs : Bornology.IsBounded Pairs := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 4 → ℝ)) (r := 1)).subset fun p hp => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, -⟩ := hp
  rw [abs_le] at h1 h2 h3 h4 h5 h6
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp <;> constructor <;> linarith

/-! ### Counting -/

/-- The pair `(p, q)` divided by `b`, as a point of `ℝ⁴`. -/
noncomputable def scale (b : ℕ) (z : (ℤ × ℤ) × (ℤ × ℤ)) : Fin 4 → ℝ :=
  ![z.1.1 / b, z.1.2 / b, z.2.1 / b, z.2.2 / b]

theorem scale_injective {b : ℕ} (hb : 1 ≤ b) : Function.Injective (scale b) := by
  have hb' : (b : ℝ) ≠ 0 := by positivity
  rintro ⟨⟨x, y⟩, z, w⟩ ⟨⟨x', y'⟩, z', w'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [scale, div_left_inj₀ hb'] at h0 h1 h2 h3
  simp [h0, h1, h2, h3]

theorem range_scale {b : ℕ} (hb : 1 ≤ b) : range (scale b) =
    (b : ℝ)⁻¹ • (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin 4))) : Set (Fin 4 → ℝ)) := by
  have hb' : (b : ℝ) ≠ 0 := by positivity
  ext p
  rw [mem_inv_smul_set_iff₀ hb', SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem]
  constructor
  · rintro ⟨z, rfl⟩ i
    fin_cases i <;> simp [scale, mul_div_cancel₀ _ hb']
  · intro h
    choose f hf using h
    refine ⟨((f 0, f 1), (f 2, f 3)), ?_⟩
    have hf' : ∀ i, (f i : ℝ) / b = p i := fun i => by
      have := hf i
      simp at this
      rw [this]; field_simp
    ext i
    fin_cases i <;> simp [scale, hf']

theorem card_scale {b : ℕ} (hb : 1 ≤ b) (s : Set (Fin 4 → ℝ)) :
    Nat.card ↑(s ∩ (b : ℝ)⁻¹ •
      (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin 4))) : Set (Fin 4 → ℝ))) =
    (scale b ⁻¹' s).ncard := by
  rw [← range_scale hb, ← image_preimage_eq_inter_range, Nat.card_coe_set_eq,
    ncard_image_of_injective _ (scale_injective hb)]

theorem count_tendsto {s : Set (Fin 4 → ℝ)} (h1 : Bornology.IsBounded s) (h2 : MeasurableSet s)
    (h3 : volume (frontier s) = 0) :
    Tendsto (fun b : ℕ => ((scale b ⁻¹' s).ncard : ℝ) / b ^ 4) atTop (𝓝 (volume.real s)) := by
  refine (tendsto_card_div_pow_atTop_volume s h1 h2 h3).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  rw [card_scale hb, Fintype.card_fin]

theorem hex_div {b : ℕ} (hb : 1 ≤ b) {x y : ℤ} :
    Hex ((x : ℝ) / b) ((y : ℝ) / b) ↔ |2 * x + y| ≤ b ∧ |x + 2 * y| ≤ b ∧ |x - y| ≤ b := by
  have hb' : (0 : ℝ) < b := by positivity
  have key : ∀ (w : ℝ) (z : ℤ), w = z / b → (|w| ≤ 1 ↔ |z| ≤ b) := by
    rintro _ z rfl
    rw [abs_div, abs_of_pos hb', div_le_one hb']
    exact_mod_cast Iff.rfl
  exact and_congr (key _ _ (by push_cast; ring))
    (and_congr (key _ _ (by push_cast; ring)) (key _ _ (by push_cast; ring)))

theorem hexO_div {b : ℕ} (hb : 1 ≤ b) {x y : ℤ} :
    HexO ((x : ℝ) / b) ((y : ℝ) / b) ↔ |2 * x + y| < b ∧ |x + 2 * y| < b ∧ |x - y| < b := by
  have hb' : (0 : ℝ) < b := by positivity
  have key : ∀ (w : ℝ) (z : ℤ), w = z / b → (|w| < 1 ↔ |z| < b) := by
    rintro _ z rfl
    rw [abs_div, abs_of_pos hb', div_lt_one hb']
    exact_mod_cast Iff.rfl
  exact and_congr (key _ _ (by push_cast; ring))
    (and_congr (key _ _ (by push_cast; ring)) (key _ _ (by push_cast; ring)))

theorem noCarry_subset {b : ℕ} (hb : 1 ≤ b) {X : Set (ℤ × ℤ)} (hX : IsHexagonal b X) :
    noCarry X ⊆ scale b ⁻¹' Pairs := by
  rintro ⟨p, q⟩ ⟨hp, hq, hpq⟩
  have h : ∀ p ∈ X, Hex ((p.1 : ℝ) / b) ((p.2 : ℝ) / b) := fun p hp =>
    (hex_div hb).2 (closed_of_min hb (hX.2 p hp))
  refine ⟨h p hp, h q hq, ?_⟩
  have := h _ hpq
  simpa [scale, ← add_div] using this

theorem subset_noCarry {b : ℕ} (hb : 1 ≤ b) {X : Set (ℤ × ℤ)} (hX : IsHexagonal b X) :
    scale b ⁻¹' PairsO ⊆ noCarry X := by
  rintro ⟨p, q⟩ ⟨hp, hq, hpq⟩
  have h : ∀ p : ℤ × ℤ, HexO ((p.1 : ℝ) / b) ((p.2 : ℝ) / b) → p ∈ X := fun p hp =>
    have := (hexO_div hb).1 hp
    mem_of_open hX this.1 this.2.1 this.2.2
  refine ⟨h p hp, h q hq, h (p + q) ?_⟩
  simpa [scale, ← add_div] using hpq

theorem finite_scale {b : ℕ} (hb : 1 ≤ b) : (scale b ⁻¹' Pairs).Finite := by
  have hf : (Icc (-(b : ℤ)) b ×ˢ Icc (-(b : ℤ)) b).Finite :=
    (finite_Icc _ _).prod (finite_Icc _ _)
  refine (hf.prod hf).subset ?_
  rintro ⟨⟨x, y⟩, z, w⟩ ⟨h1, h2, -⟩
  have h1 := (hex_div hb).1 h1
  have h2 := (hex_div hb).1 h2
  simp only [abs_le] at h1 h2
  simp only [mem_prod, mem_Icc]
  omega

theorem share_eq {b : ℕ} {X : Set (ℤ × ℤ)} (hX : IsHexagonal b X) :
    share X = ((noCarry X).ncard : ℝ) / b ^ 4 := by
  rw [share, ncard_reps hX.1, index_multiples₂]
  push_cast
  ring

/-- **The limit.** If `S b` consists of exactly one element of each class modulo `b`,
one for which `x² + xy + y²` is smallest, whichever is taken if there are several, the shares of the
pairs without a carry tend to the volume of `Pairs`. -/
theorem share_tendsto (S : ℕ → Set (ℤ × ℤ)) (hS : ∀ b, 1 ≤ b → IsHexagonal b (S b)) :
    Tendsto (fun b => share (S b)) atTop (𝓝 (volume.real Pairs)) := by
  have hO := count_tendsto (isBounded_pairs.subset pairsO_subset) isOpen_pairsO.measurableSet
    frontier_pairsO
  rw [volume_pairsO] at hO
  have hC := count_tendsto isBounded_pairs isClosed_pairs.measurableSet frontier_pairs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hO hC ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with b hb
    rw [share_eq (hS b hb)]
    gcongr
    · exact (finite_scale hb).subset (noCarry_subset hb (hS b hb))
    · exact subset_noCarry hb (hS b hb)
  · filter_upwards [eventually_ge_atTop 1] with b hb
    rw [share_eq (hS b hb)]
    gcongr
    · exact finite_scale hb
    · exact noCarry_subset hb (hS b hb)

end Arche.Lessons.DigitPairs.Limit
