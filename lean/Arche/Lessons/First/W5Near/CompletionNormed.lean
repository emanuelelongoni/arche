import Arche.Lessons.CompactSpaces.Extension

/-!
# The completion of a normed space

`V` is a normed space over `𝕜 = ℝ` or `ℂ`, and `i : V → Y` is any completion of `V` as a metric
space. The addition, the scaling and the norm of `Y` are explicit functions, and each law is
proved for them. The theorem on extension from a dense subset (`top.compact.extension`) is
imported; Mathlib's structures on completions are not used.
-/

open Set Filter Topology

namespace Arche.Lessons.First.W5Near.CompletionNormed

universe u v w

/-- The functions `add`, `smul` and `nrm` make `Y` a vector space over `𝕜` with a norm, such that
`i` is linear and the given distance of `Y` is `‖y - y'‖`. Here `y - y'` is described as the
element `z` with `z + y' = y`. -/
structure IsNormedStructure (𝕜 : Type w) [RCLike 𝕜] {V : Type u} {Y : Type v}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [MetricSpace Y] (i : V → Y)
    (add : Y → Y → Y) (smul : 𝕜 → Y → Y) (nrm : Y → ℝ) : Prop where
  add_assoc : ∀ y z u, add (add y z) u = add y (add z u)
  add_comm : ∀ y z, add y z = add z y
  /-- There is a zero `o`, every element has a negative, and only `o` has the norm `0`. -/
  zero : ∃ o, (∀ y, add y o = y) ∧ (∀ y, ∃ z, add y z = o) ∧ ∀ y, nrm y = 0 → y = o
  smul_add : ∀ t y z, smul t (add y z) = add (smul t y) (smul t z)
  add_smul : ∀ s t y, smul (s + t) y = add (smul s y) (smul t y)
  mul_smul : ∀ s t y, smul (s * t) y = smul s (smul t y)
  one_smul : ∀ y, smul 1 y = y
  nrm_nonneg : ∀ y, 0 ≤ nrm y
  nrm_smul : ∀ t y, nrm (smul t y) = ‖t‖ * nrm y
  nrm_add : ∀ y z, nrm (add y z) ≤ nrm y + nrm z
  map_add : ∀ v w, i (v + w) = add (i v) (i w)
  map_smul : ∀ (t : 𝕜) v, i (t • v) = smul t (i v)
  dist_eq : ∀ y y' z, add z y' = y → dist y y' = nrm z

variable {𝕜 : Type w} [RCLike 𝕜] {V : Type u} {Y : Type v}
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [MetricSpace Y]

/-! ## Step 1: sums and multiples extend -/

/-- The addition extends from the pairs of points of `i(V)`, which are dense in `Y × Y`. The
distance of `Y × Y` is the maximum of the two distances. -/
theorem exists_add [CompleteSpace Y] {i : V → Y} (hi : Isometry i) (hd : DenseRange i) :
    ∃ A : Y × Y → Y, Continuous A ∧ ∀ v w, A (i v, i w) = i (v + w) := by
  have est (p q : V × V) : dist (i (p.1 + p.2)) (i (q.1 + q.2)) ≤ 2 * dist p q := by
    rw [hi.dist_eq, dist_eq_norm, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    calc ‖p.1 + p.2 - (q.1 + q.2)‖ = ‖(p.1 - q.1) + (p.2 - q.2)‖ := by congr 1; abel
      _ ≤ ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := norm_add_le _ _
      _ ≤ 2 * max ‖p.1 - q.1‖ ‖p.2 - q.2‖ := by
        linarith [le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖, le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖]
  have uc : UniformContinuous fun p : V × V => i (p.1 + p.2) := by
    refine Metric.uniformContinuous_iff.mpr fun ε he => ⟨ε / 2, half_pos he, fun p q h => ?_⟩
    linarith [est p q]
  have iso : Isometry (Prod.map i i) := Isometry.of_dist_eq fun p q => by
    simp only [Prod.dist_eq, Prod.map_fst, Prod.map_snd, hi.dist_eq]
  obtain ⟨A, cA, eA, _⟩ := CompactSpaces.Extension.extend iso (hd.prodMap hd) uc
  exact ⟨A, cA, fun v w => congrFun eA (v, w)⟩

theorem exists_smul [CompleteSpace Y] {i : V → Y} (hi : Isometry i) (hd : DenseRange i) (t : 𝕜) :
    ∃ S : Y → Y, Continuous S ∧ ∀ v, S (i v) = i (t • v) := by
  have est (v v' : V) : dist (i (t • v)) (i (t • v')) = ‖t‖ * dist v v' := by
    rw [hi.dist_eq, dist_eq_norm, dist_eq_norm, ← _root_.smul_sub, norm_smul]
  have uc : UniformContinuous fun v : V => i (t • v) := by
    refine Metric.uniformContinuous_iff.mpr fun ε he =>
      ⟨ε / (‖t‖ + 1), by positivity, fun v v' h => ?_⟩
    rw [est]
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith [dist_nonneg (x := v) (y := v')]
  obtain ⟨S, cS, eS, _⟩ := CompactSpaces.Extension.extend hi hd uc
  exact ⟨S, cS, congrFun eS⟩

/-! ## Passing from the dense set to `Y` along sequences -/

omit [NormedAddCommGroup V] in
theorem approx {i : V → Y} (hd : DenseRange i) (y : Y) :
    ∃ v : ℕ → V, Tendsto (fun n => i (v n)) atTop (𝓝 y) := by
  obtain ⟨u, hu, hy⟩ := mem_closure_iff_seq_limit.mp (hd y)
  choose v hv using hu
  exact ⟨v, by simpa only [hv] using hy⟩

omit [NormedAddCommGroup V] in
/-- Two continuous expressions in three variables that agree on `i(V)` agree on `Y`: choose
sequences in `i(V)`, and use that limits are unique. -/
theorem law {Z : Type*} [TopologicalSpace Z] [T2Space Z] {i : V → Y} (hd : DenseRange i)
    {F G : Y × Y × Y → Z} (cF : Continuous F) (cG : Continuous G)
    (h : ∀ v w u, F (i v, i w, i u) = G (i v, i w, i u)) (y z x : Y) :
    F (y, z, x) = G (y, z, x) := by
  obtain ⟨v, hv⟩ := approx hd y
  obtain ⟨w, hw⟩ := approx hd z
  obtain ⟨u, hu⟩ := approx hd x
  have lim := hv.prodMk_nhds (hw.prodMk_nhds hu)
  refine tendsto_nhds_unique ((cF.tendsto _).comp lim) ?_
  exact ((cG.tendsto _).comp lim).congr fun n => (h (v n) (w n) (u n)).symm

omit [NormedAddCommGroup V] in
/-- The same for an inequality between real numbers, in two variables. -/
theorem law_le {i : V → Y} (hd : DenseRange i) {F G : Y × Y → ℝ} (cF : Continuous F)
    (cG : Continuous G) (h : ∀ v w, F (i v, i w) ≤ G (i v, i w)) (y z : Y) :
    F (y, z) ≤ G (y, z) := by
  obtain ⟨v, hv⟩ := approx hd y
  obtain ⟨w, hw⟩ := approx hd z
  have lim := hv.prodMk_nhds hw
  exact le_of_tendsto_of_tendsto' ((cF.tendsto _).comp lim) ((cG.tendsto _).comp lim)
    fun n => h (v n) (w n)

/-! ## Steps 2 and 3: the laws and the norm -/

theorem exists_structure [CompleteSpace Y] {i : V → Y} (hi : Isometry i) (hd : DenseRange i) :
    ∃ (add : Y → Y → Y) (smul : 𝕜 → Y → Y) (nrm : Y → ℝ), IsNormedStructure 𝕜 i add smul nrm := by
  obtain ⟨A, cA, eA⟩ := exists_add hi hd
  choose S cS eS using exists_smul (𝕜 := 𝕜) hi hd
  -- Step 2. The laws of a vector space, with the zero `i 0` and the negative `(-1) y`.
  have assoc (y z u : Y) : A (A (y, z), u) = A (y, A (z, u)) :=
    law hd (F := fun p => A (A (p.1, p.2.1), p.2.2)) (G := fun p => A (p.1, A (p.2.1, p.2.2)))
      (by fun_prop) (by fun_prop) (fun v w u => by simp only [eA, _root_.add_assoc]) y z u
  have comm (y z : Y) : A (y, z) = A (z, y) :=
    law hd (F := fun p => A (p.1, p.2.1)) (G := fun p => A (p.2.1, p.1))
      (by fun_prop) (by fun_prop) (fun v w _ => by simp only [eA, _root_.add_comm]) y z y
  have zero (y : Y) : A (y, i 0) = y :=
    law hd (F := fun p => A (p.1, i 0)) (G := fun p => p.1)
      (by fun_prop) (by fun_prop) (fun v _ _ => by simp only [eA, _root_.add_zero]) y y y
  have neg (y : Y) : A (y, S (-1) y) = i 0 :=
    law hd (F := fun p => A (p.1, S (-1) p.1)) (G := fun _ => i 0)
      (by fun_prop) (by fun_prop)
      (fun v _ _ => by simp only [eA, eS, _root_.neg_smul, _root_.one_smul, add_neg_cancel]) y y y
  have smulAdd (t : 𝕜) (y z : Y) : S t (A (y, z)) = A (S t y, S t z) :=
    law hd (F := fun p => S t (A (p.1, p.2.1))) (G := fun p => A (S t p.1, S t p.2.1))
      (by fun_prop) (by fun_prop) (fun v w _ => by simp only [eA, eS, _root_.smul_add]) y z y
  have addSmul (s t : 𝕜) (y : Y) : S (s + t) y = A (S s y, S t y) :=
    law hd (F := fun p => S (s + t) p.1) (G := fun p => A (S s p.1, S t p.1))
      (by fun_prop) (by fun_prop) (fun v _ _ => by simp only [eA, eS, _root_.add_smul]) y y y
  have mulSmul (s t : 𝕜) (y : Y) : S (s * t) y = S s (S t y) :=
    law hd (F := fun p => S (s * t) p.1) (G := fun p => S s (S t p.1))
      (by fun_prop) (by fun_prop) (fun v _ _ => by simp only [eS, SemigroupAction.mul_smul]) y y y
  have oneSmul (y : Y) : S 1 y = y :=
    law hd (F := fun p => S 1 p.1) (G := fun p => p.1)
      (by fun_prop) (by fun_prop) (fun v _ _ => by simp only [eS, _root_.one_smul]) y y y
  -- Step 3. The function `d(y, i 0)`.
  have norm_i (v : V) : dist (i v) (i 0) = ‖v‖ := by rw [hi.dist_eq, dist_zero_right]
  have distSub (y z : Y) : dist y z = dist (A (y, S (-1) z)) (i 0) :=
    law hd (F := fun p => dist p.1 p.2.1) (G := fun p => dist (A (p.1, S (-1) p.2.1)) (i 0))
      (by fun_prop) (by fun_prop) (fun v w _ => by
        simp only [eA, eS, norm_i, hi.dist_eq, _root_.neg_smul, _root_.one_smul, dist_eq_norm,
          sub_eq_add_neg]) y z y
  have nrmSmul (t : 𝕜) (y : Y) : dist (S t y) (i 0) = ‖t‖ * dist y (i 0) :=
    law hd (F := fun p => dist (S t p.1) (i 0)) (G := fun p => ‖t‖ * dist p.1 (i 0))
      (by fun_prop) (by fun_prop) (fun v _ _ => by simp only [eS, norm_i, norm_smul]) y y y
  have nrmAdd (y z : Y) : dist (A (y, z)) (i 0) ≤ dist y (i 0) + dist z (i 0) :=
    law_le hd (F := fun p => dist (A p) (i 0)) (G := fun p => dist p.1 (i 0) + dist p.2 (i 0))
      (by fun_prop) (by fun_prop) (fun v w => by simp only [eA, norm_i]; exact norm_add_le v w) y z
  refine ⟨fun y z => A (y, z), S, fun y => dist y (i 0),
    { add_assoc := assoc
      add_comm := comm
      zero := ⟨i 0, zero, fun y => ⟨_, neg y⟩, fun y hy => dist_eq_zero.mp hy⟩
      smul_add := smulAdd
      add_smul := addSmul
      mul_smul := mulSmul
      one_smul := oneSmul
      nrm_nonneg := fun _ => dist_nonneg
      nrm_smul := nrmSmul
      nrm_add := nrmAdd
      map_add := fun v w => (eA v w).symm
      map_smul := fun t v => (eS t v).symm
      dist_eq := ?_ }⟩
  rintro y y' z rfl
  rw [distSub, assoc, neg, zero]

/-! ## Step 4: uniqueness -/

namespace IsNormedStructure

variable {i : V → Y} {add : Y → Y → Y} {smul : 𝕜 → Y → Y} {nrm : Y → ℝ}

/-- Differences exist. -/
theorem exists_sub (h : IsNormedStructure 𝕜 i add smul nrm) (y y' : Y) : ∃ z, add z y' = y := by
  obtain ⟨o, ho, hn, _⟩ := h.zero
  obtain ⟨n, hn⟩ := hn y'
  exact ⟨add y n, by rw [h.add_assoc, h.add_comm n, hn, ho]⟩

/-- In every normed space the addition is continuous. -/
theorem continuous_add (h : IsNormedStructure 𝕜 i add smul nrm) :
    Continuous fun p : Y × Y => add p.1 p.2 := by
  have est (p q : Y × Y) :
      dist (add p.1 p.2) (add q.1 q.2) ≤ dist p.1 q.1 + dist p.2 q.2 := by
    obtain ⟨a, ha⟩ := h.exists_sub p.1 q.1
    obtain ⟨b, hb⟩ := h.exists_sub p.2 q.2
    have e : add (add a b) (add q.1 q.2) = add p.1 p.2 := by
      rw [← ha, ← hb, h.add_assoc, h.add_assoc, ← h.add_assoc b, h.add_comm b, h.add_assoc]
    rw [h.dist_eq _ _ _ e, h.dist_eq _ _ _ ha, h.dist_eq _ _ _ hb]
    exact h.nrm_add a b
  refine continuous_iff_continuousAt.mpr fun q => tendsto_iff_dist_tendsto_zero.mpr ?_
  have lim : Tendsto (fun p : Y × Y => dist p.1 q.1 + dist p.2 q.2) (𝓝 q) (𝓝 0) := by
    have c : Continuous fun p : Y × Y => dist p.1 q.1 + dist p.2 q.2 := by fun_prop
    simpa using c.tendsto q
  exact squeeze_zero (fun _ => dist_nonneg) (fun p => est p q) lim

/-- In every normed space the scaling by `t` is continuous. -/
theorem continuous_smul (h : IsNormedStructure 𝕜 i add smul nrm) (t : 𝕜) :
    Continuous (smul t) := by
  have est (y y' : Y) : dist (smul t y) (smul t y') = ‖t‖ * dist y y' := by
    obtain ⟨a, ha⟩ := h.exists_sub y y'
    rw [h.dist_eq _ _ _ ha, h.dist_eq _ _ (smul t a) (by rw [← h.smul_add, ha]), h.nrm_smul]
  refine continuous_iff_continuousAt.mpr fun y' => tendsto_iff_dist_tendsto_zero.mpr ?_
  simp only [est]
  have c : Continuous fun y : Y => ‖t‖ * dist y y' := by fun_prop
  simpa using c.tendsto y'

/-- The zero is `i 0`, and `‖y‖ = d(y, i 0)`. -/
theorem nrm_eq (h : IsNormedStructure 𝕜 i add smul nrm) (y : Y) : nrm y = dist y (i 0) := by
  obtain ⟨o, ho, hn, _⟩ := h.zero
  have e : i 0 = o := by
    obtain ⟨n, hn⟩ := hn (i 0)
    have := h.map_add 0 0
    rw [_root_.add_zero] at this
    calc i 0 = add (i 0) (add (i 0) n) := by rw [hn, ho]
      _ = add (i 0) n := by rw [← h.add_assoc, ← this]
      _ = o := hn
  exact (h.dist_eq y (i 0) y (by rw [e, ho])).symm

theorem unique (hd : DenseRange i) (h : IsNormedStructure 𝕜 i add smul nrm)
    {add' : Y → Y → Y} {smul' : 𝕜 → Y → Y} {nrm' : Y → ℝ}
    (h' : IsNormedStructure 𝕜 i add' smul' nrm') : add = add' ∧ smul = smul' ∧ nrm = nrm' := by
  refine ⟨?_, ?_, funext fun y => (h.nrm_eq y).trans (h'.nrm_eq y).symm⟩
  · funext y z
    have c := h.continuous_add
    have c' := h'.continuous_add
    exact law hd (F := fun p => add p.1 p.2.1) (G := fun p => add' p.1 p.2.1)
      (c.comp (by fun_prop : Continuous fun p : Y × Y × Y => (p.1, p.2.1)))
      (c'.comp (by fun_prop : Continuous fun p : Y × Y × Y => (p.1, p.2.1)))
      (fun v w _ => (h.map_add v w).symm.trans (h'.map_add v w)) y z y
  · funext t y
    exact law hd (F := fun p => smul t p.1) (G := fun p => smul' t p.1)
      ((h.continuous_smul t).comp continuous_fst) ((h'.continuous_smul t).comp continuous_fst)
      (fun v _ _ => (h.map_smul t v).symm.trans (h'.map_smul t v)) y y y

end IsNormedStructure

/-- Certifies `ana.near.completion-normed.proof`. On a completion `Y` of the normed space `V`
there is exactly one triple of an addition, a scaling and a norm that makes `Y` a normed space
with the given distance and `i` linear. Every Cauchy sequence for this norm converges. -/
theorem completionNormed [CompleteSpace Y] {i : V → Y} (hi : Isometry i) (hd : DenseRange i) :
    (∃! s : (Y → Y → Y) × (𝕜 → Y → Y) × (Y → ℝ), IsNormedStructure 𝕜 i s.1 s.2.1 s.2.2) ∧
    ∀ (add : Y → Y → Y) (smul : 𝕜 → Y → Y) (nrm : Y → ℝ), IsNormedStructure 𝕜 i add smul nrm →
      ∀ x : ℕ → Y, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, nrm (add (x m) (smul (-1) (x n))) < ε) →
        ∃ y, ∀ ε > 0, ∃ N, ∀ n ≥ N, nrm (add (x n) (smul (-1) y)) < ε := by
  constructor
  · obtain ⟨add, smul, nrm, h⟩ := exists_structure (𝕜 := 𝕜) hi hd
    refine ⟨(add, smul, nrm), h, ?_⟩
    rintro ⟨add', smul', nrm'⟩ h'
    obtain ⟨rfl, rfl, rfl⟩ := h.unique hd h'
    rfl
  · intro add smul nrm h x hx
    have sub (y z : Y) : nrm (add y (smul (-1) z)) = dist y z := by
      refine (h.dist_eq y z _ ?_).symm
      -- `(-1) z` is the negative of `z`.
      obtain ⟨o, ho, hn, h0⟩ := h.zero
      have z0 : add (smul (-1) z) z = o := by
        apply h0
        have : add (smul (-1) z) z = smul 0 z := by
          conv_lhs => rw [← h.one_smul z, ← h.mul_smul, ← h.add_smul]
          norm_num
        rw [this, h.nrm_smul, norm_zero, zero_mul]
      rw [h.add_assoc, z0, ho]
    simp only [sub] at hx ⊢
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr hx)
    exact ⟨y, Metric.tendsto_atTop.mp hy⟩

end Arche.Lessons.First.W5Near.CompletionNormed
