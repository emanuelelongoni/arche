import Arche.Lessons.Wavelets.Compact

/-! The Haar basis on the line and on the unit interval: `ana.wavelets.haar`. -/

noncomputable section
open MeasureTheory Filter Topology Submodule
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Arche.Lessons.Wavelets.Haar
open Scaling Multiresolution CompactNested Wavelets.Compact

/-- The function that is `1` on `[0,1)` and `0` elsewhere. -/
def box : ℝ → ℂ := (Set.Ico (0:ℝ) 1).indicator fun _ => 1

/-- The Haar function: `1` on `[0,1/2)`, `-1` on `[1/2,1)`, `0` elsewhere. -/
def psi (x : ℝ) : ℂ :=
  if 0 ≤ x ∧ x < 1/2 then 1 else if 1/2 ≤ x ∧ x < 1 then -1 else 0

/-- `c₀ = c₁ = 1`. -/
def coeffs (n : ℤ) : ℂ := if n = 0 ∨ n = 1 then 1 else 0

lemma box_in {x : ℝ} (h : 0 ≤ x) (h' : x < 1) : box x = 1 := Set.indicator_of_mem (s := Set.Ico (0:ℝ) 1) ⟨h, h'⟩ _
lemma box_out {x : ℝ} (h : x ∉ Set.Ico (0:ℝ) 1) : box x = 0 := Set.indicator_of_notMem h _
lemma box_low {x : ℝ} (h : x < 0) : box x = 0 := box_out fun m => absurd m.1 (not_le.mpr h)
lemma box_high {x : ℝ} (h : 1 ≤ x) : box x = 0 := box_out fun m => absurd m.2 (not_lt.mpr h)

/-- A box is the sum of its two halves. -/
lemma box_split (x : ℝ) : box x = box (2*x) + box (2*x-1) := by
  rcases lt_or_ge x 0 with h | h
  · rw [box_low h, box_low (x := 2*x) (by linarith), box_low (x := 2*x-1) (by linarith)]; simp
  rcases lt_or_ge x (1/2) with h1 | h1
  · rw [box_in h (by linarith), box_in (x := 2*x) (by linarith) (by linarith),
      box_low (x := 2*x-1) (by linarith)]; simp
  rcases lt_or_ge x 1 with h2 | h2
  · rw [box_in h h2, box_high (x := 2*x) (by linarith),
      box_in (x := 2*x-1) (by linarith) (by linarith)]; simp
  · rw [box_high h2, box_high (x := 2*x) (by linarith), box_high (x := 2*x-1) (by linarith)]; simp

lemma psi_box (x : ℝ) : psi x = box (2*x) - box (2*x-1) := by
  unfold psi
  split_ifs with h h'
  · rw [box_in (x := 2*x) (by linarith [h.1]) (by linarith [h.2]),
      box_low (x := 2*x-1) (by linarith [h.2])]; simp
  · rw [box_high (x := 2*x) (by linarith [h'.1]),
      box_in (x := 2*x-1) (by linarith [h'.1]) (by linarith [h'.2])]; simp
  · rcases lt_or_ge x 0 with q | q
    · rw [box_low (x := 2*x) (by linarith), box_low (x := 2*x-1) (by linarith)]; simp
    have a : 1/2 ≤ x := not_lt.mp fun t => h ⟨q, t⟩
    have b : 1 ≤ x := not_lt.mp fun t => h' ⟨a, t⟩
    rw [box_high (x := 2*x) (by linarith), box_high (x := 2*x-1) (by linarith)]; simp

/-- The translates of the box are orthonormal, since different ones have disjoint supports. -/
lemma box_ortho : Orthonormal ℂ (fun k : ℤ => cls volume (fun x => box (x - k))) := by
  have m (k : ℤ) : MemLp (fun x => box (x - k)) 2 volume := by
    have e : (fun x => box (x - k)) = (Set.Ico (k:ℝ) (k+1)).indicator fun _ => 1 := by
      funext x
      by_cases h : x ∈ Set.Ico (k:ℝ) (k+1)
      · rw [Set.indicator_of_mem h]; exact box_in (by linarith [h.1]) (by linarith [h.2])
      · rw [Set.indicator_of_notMem h]
        exact Set.indicator_of_notMem (fun q => h ⟨by linarith [q.1], by linarith [q.2]⟩) _
    rw [e]
    exact memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet 1 (.inr measure_Ico_lt_top.ne)
  rw [orthonormal_iff_ite]
  intro k l
  rw [cls_inner (m k) (m l)]
  split_ifs with h
  · subst h
    have e : (fun x => box (x - k) * conj (box (x - k))) = fun x => box (x - k) := by
      funext x
      by_cases h : x - k ∈ Set.Ico (0:ℝ) 1
      · rw [box_in h.1 h.2]; simp
      · rw [show box (x - k) = 0 from Set.indicator_of_notMem h _]; simp
    rw [e, integral_sub_right_eq_self, box, integral_indicator measurableSet_Ico]
    simp
  · have e : (fun x => box (x - l) * conj (box (x - k))) = fun _ => 0 := by
      funext x
      by_contra q
      have q1 : x - l ∈ Set.Ico (0:ℝ) 1 := by
        by_contra r; exact q (by rw [show box (x - l) = 0 from Set.indicator_of_notMem r _, zero_mul])
      have q2 : x - k ∈ Set.Ico (0:ℝ) 1 := by
        by_contra r; exact q (by rw [show box (x - k) = 0 from Set.indicator_of_notMem r _]; simp)
      apply h
      have a : (k:ℝ) < l + 1 := by linarith [q1.2, q2.1]
      have b : (l:ℝ) < k + 1 := by linarith [q2.2, q1.1]
      have a : k < l + 1 := by exact_mod_cast a
      have b : l < k + 1 := by exact_mod_cast b
      omega
    rw [e, integral_zero]

/-- The three conditions for a box, with `N = 1`. -/
lemma good : Good 1 box coeffs where
  pos := le_rfl
  meas := measurable_const.indicator measurableSet_Ico
  bounded := ⟨1, fun x => by
    by_cases h : x ∈ Set.Ico (0:ℝ) 1
    · rw [box_in h.1 h.2]; simp
    · rw [box_out h]; simp⟩
  supp x hx := box_out fun h => hx ⟨h.1, by simpa using h.2.le⟩
  coeff n hn := by
    have : ¬ (n = 0 ∨ n = 1) := by push_cast at hn; omega
    simp [coeffs, this]
  refine := .of_forall fun x => by
    rw [show Finset.Icc (0:ℤ) (1:ℕ) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simpa [coeffs] using box_split x
  unity := .of_forall fun x => by
    rw [tsum_eq_single ⌊x⌋]
    · exact box_in (by linarith [Int.floor_le x]) (by linarith [Int.lt_floor_add_one x])
    · intro k hk
      rcases lt_or_gt_of_ne hk with h | h
      · refine box_high ?_
        have : (k:ℝ) + 1 ≤ ⌊x⌋ := by exact_mod_cast h
        linarith [Int.floor_le x]
      · refine box_low ?_
        have : (⌊x⌋:ℝ) + 1 ≤ k := by exact_mod_cast h
        linarith [Int.lt_floor_add_one x]
  ortho := box_ortho

lemma wave_psi : wave box coeffs = psi := by
  rw [wave_sum good]
  funext x
  rw [show Finset.Icc (1-((1:ℕ):ℤ)) 1 = {0, 1} by decide, Finset.sum_pair (by decide), psi_box]
  simp [coeffs, sub_eq_add_neg]

/-- Step 1: the `ψ_{j,k}` are an orthonormal basis of `L²(ℝ)`. -/
theorem line : Wavelet psi := wave_psi ▸ (Compact.certificate good).2.1

/-! Step 2, the interval -/

/-- The measure of `[0,1]`. -/
abbrev unit : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- The indices of the Haar basis of `[0,1]`: one for the function `1`, and the pairs `(j,k)`
with `j ≥ 0` and `0 ≤ k < 2^j`. -/
abbrev Index := Option (Σ j : ℕ, Fin (2^j))

/-- The functions `1` and `ψ_{j,k}`. -/
def haar : Index → ℝ → ℂ
  | none => fun _ => 1
  | some ⟨j, k⟩ => scaled j (k:ℕ) psi

lemma psi_out {x : ℝ} (h : x ∉ Set.Ico (0:ℝ) 1) : psi x = 0 := by
  unfold psi
  rw [ite_eq_right fun q => h ⟨q.1, by linarith [q.2]⟩, ite_eq_right fun q => h ⟨by linarith [q.1], q.2⟩]

/-- For `0 ≤ k < 2^j` the function `ψ_{j,k}` vanishes outside `[0,1)`. -/
lemma inside (j : ℕ) (k : Fin (2^j)) {x : ℝ} (h : x ∉ Set.Ico (0:ℝ) 1) :
    scaled j (k:ℕ) psi x = 0 := by
  rw [scaled, psi_out, mul_zero]
  intro q
  apply h
  have p := two_pos j
  have k1 : ((k:ℕ):ℝ) + 1 ≤ 2^(j:ℤ) := by rw [zpow_natCast]; exact_mod_cast k.2
  obtain ⟨a, b⟩ := q
  push_cast at a b
  constructor
  · by_contra t
    have := mul_neg_of_pos_of_neg p (not_le.mp t)
    linarith [(Nat.cast_nonneg k.1 : (0:ℝ) ≤ (k:ℕ))]
  · by_contra t
    have := mul_le_mul_of_nonneg_left (not_lt.mp t) p.le
    linarith

/-- For the other `k` it vanishes on `[0,1)`. -/
lemma elsewhere (j : ℕ) (k : ℤ) (hk : k < 0 ∨ 2^j ≤ k) {f : ℝ → ℂ}
    (hf : ∀ x, x ∉ Set.Ico (0:ℝ) 1 → f x = 0) {x : ℝ} (h : x ∈ Set.Ico (0:ℝ) 1) :
    scaled j k f x = 0 := by
  rw [scaled, hf, mul_zero]
  rintro ⟨a, b⟩
  have p := two_pos j
  have u := mul_nonneg p.le h.1
  have v := mul_lt_mul_of_pos_left h.2 p
  rcases hk with hk | hk
  · have : (k:ℝ) + 1 ≤ 0 := by exact_mod_cast hk
    linarith
  · have : (2:ℝ)^(j:ℤ) ≤ k := by rw [zpow_natCast]; exact_mod_cast hk
    linarith

lemma unit_eq : unit = volume.restrict (Set.Ico 0 1) := (Measure.restrict_congr_set Ico_ae_eq_Icc).symm

lemma unit_mem : ∀ᵐ x ∂unit, x ∈ Set.Ico (0:ℝ) 1 := by
  rw [unit_eq]; exact ae_restrict_mem measurableSet_Ico

lemma mem_psi : MemLp psi 2 volume := by
  have := line.1 (0, 0)
  simpa [scaled_zero] using this

/-- The function `1` and the box agree on the interval. -/
def lift : Index → ℝ → ℂ
  | none => box
  | some ⟨j, k⟩ => scaled j (k:ℕ) psi

lemma mem_lift (i : Index) : MemLp (lift i) 2 volume := by
  rcases i with _ | ⟨j, k⟩
  · exact good.memφ
  · exact memLp_scaled _ _ mem_psi

lemma lift_out (i : Index) {x : ℝ} (h : x ∉ Set.Ico (0:ℝ) 1) : lift i x = 0 := by
  rcases i with _ | ⟨j, k⟩
  · exact box_out h
  · exact inside j k h

lemma haar_lift (i : Index) : haar i =ᵐ[unit] lift i := by
  rcases i with _ | ⟨j, k⟩
  · filter_upwards [unit_mem] with x hx
    exact (box_in hx.1 hx.2).symm
  · rfl

lemma mem_haar (i : Index) : MemLp (haar i) 2 unit :=
  (mem_lift i).restrict _ |>.ae_eq (haar_lift i).symm

lemma pair_box : ∃ h, Refines box h ∧ Partner box h psi := ⟨_, wave_psi ▸ pair good⟩

/-- On the line the functions `φ` and `ψ_{j,k}` with `j ≥ 0` are orthonormal. -/
lemma lift_ortho : Orthonormal ℂ (fun i => cls volume (lift i)) := by
  obtain ⟨h, r, p⟩ := pair_box
  have M := analysis good
  have perp (j : ℕ) (k : Fin (2^j)) : ⟪cls volume box, cls volume (scaled j (k:ℕ) psi)⟫_ℂ = 0 :=
    psi_perp M r p j _ (Multiresolution.monotone M (Int.natCast_nonneg j) M.mem.2)
  have o := line.2.1
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨j, k⟩)
    · have := box_ortho.1 0
      simpa [lift] using this
    · exact o.1 ((j:ℤ), ((k:ℕ):ℤ))
  · rintro (_ | ⟨j, k⟩) (_ | ⟨i, l⟩) hne
    · exact absurd rfl hne
    · exact perp i l
    · exact inner_eq_zero_symm.mp (perp j k)
    · refine o.2 (i := ((j:ℤ), ((k:ℕ):ℤ))) (j := ((i:ℤ), ((l:ℕ):ℤ))) fun e => hne ?_
      simp only [Prod.mk.injEq, Nat.cast_inj] at e
      obtain ⟨rfl, e⟩ := e
      rw [Fin.ext e]

/-- Integrals over the interval and over the line agree for functions that vanish outside. -/
lemma to_line (i : Index) {f : ℝ → ℂ} :
    ∫ x, f x * conj (haar i x) ∂unit = ∫ x, (Set.Ico (0:ℝ) 1).indicator f x * conj (lift i x) := by
  have a : ∫ x, f x * conj (haar i x) ∂unit = ∫ x, f x * conj (lift i x) ∂unit := by
    refine integral_congr_ae ?_
    filter_upwards [haar_lift i] with x hx
    rw [hx]
  rw [a, unit_eq, ← integral_indicator measurableSet_Ico]
  congr 1; funext x
  by_cases h : x ∈ Set.Ico (0:ℝ) 1
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

lemma haar_ortho : Orthonormal ℂ (fun i => cls unit (haar i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i l
  rw [← orthonormal_iff_ite.mp lift_ortho i l, cls_inner (mem_haar i) (mem_haar l), to_line,
    cls_inner (mem_lift i) (mem_lift l)]
  have e : (Set.Ico (0:ℝ) 1).indicator (haar l) = lift l := by
    funext x
    by_cases h : x ∈ Set.Ico (0:ℝ) 1
    · rw [Set.indicator_of_mem h]
      rcases l with _ | ⟨j, k⟩
      · exact (box_in h.1 h.2).symm
      · rfl
    · rw [Set.indicator_of_notMem h, lift_out l h]
  rw [e]

lemma extend {f : ℝ → ℂ} (mf : MemLp f 2 unit) :
    MemLp ((Set.Ico (0:ℝ) 1).indicator f) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Ico.nullMeasurableSet).mpr
    (mf.mono_measure (Measure.restrict_mono Set.Ico_subset_Icc_self le_rfl))

/-- A function on the interval that is perpendicular to all of them is zero. -/
lemma haar_complete (f : L2 unit) (hf : ∀ i, ⟪cls unit (haar i), f⟫_ℂ = 0) : f = 0 := by
  obtain ⟨h, r, p⟩ := pair_box
  have M := analysis good
  have (j : ℤ) : CompleteSpace (space box j) := level_complete box j
  -- extend by zero
  set F : ℝ → ℂ := (Set.Ico (0:ℝ) 1).indicator f with hF
  have mf := Lp.memLp f
  have mF : MemLp F 2 volume := extend mf
  have z (i : Index) : ⟪cls volume (lift i), cls volume F⟫_ℂ = 0 := by
    rw [cls_inner (mem_lift i) mF, ← to_line, ← cls_inner (mem_haar i) mf, cls_self]
    exact hf i
  have other (j : ℕ) (k : ℤ) (hk : k < 0 ∨ 2^j ≤ k) {g : ℝ → ℂ} (mg : MemLp g 2 volume)
      (hg : ∀ x, x ∉ Set.Ico (0:ℝ) 1 → g x = 0) :
      ⟪cls volume (scaled j k g), cls volume F⟫_ℂ = 0 := by
    rw [cls_inner (memLp_scaled _ _ mg) mF]
    have e : (fun x => F x * conj (scaled j k g x)) = fun _ => 0 := by
      funext x
      by_cases h : x ∈ Set.Ico (0:ℝ) 1
      · rw [elsewhere j k hk hg h]; simp
      · rw [hF, Set.indicator_of_notMem h, zero_mul]
    rw [e, integral_zero]
  have zψ (j : ℕ) (k : ℤ) : ⟪cls volume (scaled j k psi), cls volume F⟫_ℂ = 0 := by
    by_cases hk : k < 0 ∨ 2^j ≤ k
    · exact other j k hk mem_psi fun x hx => psi_out hx
    · have k0 : 0 ≤ k := by omega
      lift k to ℕ using k0
      have : k < 2^j := by exact_mod_cast not_le.mp fun t => hk (.inr t)
      exact z (some ⟨j, ⟨k, this⟩⟩)
  have zφ (k : ℤ) : ⟪cls volume (scaled 0 k box), cls volume F⟫_ℂ = 0 := by
    by_cases hk : k < 0 ∨ 2^0 ≤ k
    · exact other 0 k hk good.memφ fun x hx => box_out hx
    · obtain rfl : k = 0 := by norm_num at hk; omega
      have := z none
      simpa [lift, scaled_zero] using this
  -- `P_0 f = 0` and `P_{j+1} f = P_j f`
  have P (n : ℕ) : (space box n).starProjection (cls volume F) = 0 := by
    induction n with
    | zero =>
      refine (starProjection_apply_eq_zero_iff _).mpr ?_
      refine (mem_orthogonal _ _).mpr fun u hu => ?_
      exact perp_span (e := fun k : ℤ => cls volume (scaled 0 k box)) zφ hu
    | succ n ih =>
      rw [← ih]
      push_cast
      exact drop (one_level M r p n).1 (one_level M r p n).2 (level_basis M n).2 _ fun k => zψ n k
  have F0 : cls volume F = 0 := by
    refine ladder (fun n : ℕ => space box n)
      (fun a b hab => Multiresolution.monotone M (by exact_mod_cast hab)) ?_ _ 0 P
    refine M.dense.mono (Set.iUnion_subset fun j => ?_)
    exact Set.Subset.trans (Multiresolution.monotone M (Int.self_le_toNat j))
      (Set.subset_iUnion (fun n : ℕ => (space box n : Set H)) j.toNat)
  have ae : F =ᵐ[volume] 0 := by
    refine (cls_ae mF).symm.trans ?_
    rw [F0]; exact Lp.coeFn_zero _ _ _
  refine Lp.ext ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [ae_restrict_of_ae ae, unit_mem] with x h1 h2
  rwa [hF, Set.indicator_of_mem h2] at h1

/-- Step 2: the function `1` and the `ψ_{j,k}` with `j ≥ 0`, `0 ≤ k < 2^j` are an orthonormal
basis of `L²([0,1])`. -/
theorem interval : Basis unit ⊤ haar :=
  ⟨mem_haar, haar_ortho,
    (HilbertSpaces.Orthonormal.bases haar_ortho).1.mpr haar_complete⟩

/-- Step 3: for an orthonormal basis the series converges to `f`, and with changed signs
it converges to a vector with the same norm. -/
lemma signs {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {e : ι → E} (o : Orthonormal ℂ e) (s : (span ℂ (Set.range e)).topologicalClosure = ⊤) (f : E) :
    HasSum (fun i => ⟪e i, f⟫_ℂ • e i) f ∧
    ∀ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
      ∃ g, HasSum (fun i => ((ε i : ℂ) * ⟪e i, f⟫_ℂ) • e i) g ∧ ‖g‖ = ‖f‖ := by
  classical
  have full (f : E) := (HilbertSpaces.Orthonormal.bases o).2.mp s f
  refine ⟨?_, fun ε hε => ?_⟩
  · have h := (HilbertSpaces.Orthonormal.projection o f).2.2.1
    have m : f ∈ (span ℂ (Set.range e)).topologicalClosure := by rw [s]; trivial
    rwa [starProjection_eq_self_iff.mpr m] at h
  · have n (i : ι) : ‖(ε i : ℂ) * ⟪e i, f⟫_ℂ‖ = ‖⟪e i, f⟫_ℂ‖ := by
      rcases hε i with q | q <;> simp [q]
    have sq : Summable fun i => ‖(ε i : ℂ) * ⟪e i, f⟫_ℂ‖^2 := by
      simp only [n]; exact o.inner_products_summable f
    obtain ⟨g, hg⟩ := (o.orthogonalFamily.summable_iff_norm_sq_summable
      fun i => (ε i : ℂ) * ⟪e i, f⟫_ℂ).mpr sq
    have hg : HasSum (fun i => ((ε i : ℂ) * ⟪e i, f⟫_ℂ) • e i) g := hg
    have c (i : ι) : ⟪e i, g⟫_ℂ = (ε i : ℂ) * ⟪e i, f⟫_ℂ := by
      have t := hg.mapL (innerSL ℂ (e i))
      refine t.unique ?_
      convert hasSum_ite_eq i ((ε i : ℂ) * ⟪e i, f⟫_ℂ) using 2 with l
      have := orthonormal_iff_ite.mp o i l
      simp only [innerSL_apply_apply, inner_smul_right, this]
      by_cases q : l = i
      · subst q; simp
      · rw [ite_eq_right (Ne.symm q), ite_eq_right q, mul_zero]
    refine ⟨g, hg, ?_⟩
    have a := full g
    simp only [c, n] at a
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (a.symm.trans (full f))

/-- `ana.wavelets.haar.proof`, parts (a), (b) and (c). -/
theorem certificate : Wavelet psi ∧ Basis unit ⊤ haar ∧ ∀ f : H,
    HasSum (fun q : ℤ × ℤ => ⟪cls volume (scaled q.1 q.2 psi), f⟫_ℂ •
      cls volume (scaled q.1 q.2 psi)) f ∧
    ∀ ε : ℤ × ℤ → ℝ, (∀ q, ε q = 1 ∨ ε q = -1) →
      ∃ g : H, HasSum (fun q : ℤ × ℤ => ((ε q : ℂ) * ⟪cls volume (scaled q.1 q.2 psi), f⟫_ℂ) •
        cls volume (scaled q.1 q.2 psi)) g ∧ ‖g‖ = ‖f‖ :=
  ⟨line, interval, signs line.2.1 line.2.2⟩

end Arche.Lessons.Wavelets.Haar
