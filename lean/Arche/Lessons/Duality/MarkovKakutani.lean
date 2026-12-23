import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic

noncomputable section
open Set Topology
namespace Arche.Lessons.Duality.MarkovKakutani

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {K : Set X}

/-- The point `t x + (1-t) y` of the convex set `K`. -/
def mix (hv : Convex ℝ K) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x y : K) : K :=
  ⟨t • (x:X) + (1-t) • (y:X), hv x.2 y.2 ht.1 (sub_nonneg.mpr ht.2) (by ring)⟩

/-- `T` respects convex combinations. -/
def Respects (hv : Convex ℝ K) (T : K → K) : Prop :=
  ∀ x y : K, ∀ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, T (mix hv t ht x y) = mix hv t ht (T x) (T y)

lemma weight (n : ℕ) : (1/((n:ℝ)+2)) ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩

/-- The mean of the points `y 0, …, y n`, built by adding one point at a time. -/
def avg (hv : Convex ℝ K) (y : ℕ → K) : ℕ → K
  | 0 => y 0
  | n+1 => mix hv (1/((n:ℝ)+2)) (weight n) (y (n+1)) (avg hv y n)

lemma avg_val (hv : Convex ℝ K) (y : ℕ → K) (n : ℕ) :
    (avg hv y n : X) = ((n:ℝ)+1)⁻¹ • ∑ i ∈ Finset.range (n+1), (y i : X) := by
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    rw [Finset.sum_range_succ, smul_add]
    change (1/((n:ℝ)+2)) • (y (n+1) : X) + (1-1/((n:ℝ)+2)) • (avg hv y n : X) = _
    rw [ih, smul_smul, add_comm]
    have h : (n:ℝ)+1 ≠ 0 := by positivity
    have h' : (n:ℝ)+2 ≠ 0 := by positivity
    congr 2
    · push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring

lemma Respects.avg {hv : Convex ℝ K} {T : K → K} (hT : Respects hv T) (y : ℕ → K) (n : ℕ) :
    T (avg hv y n) = MarkovKakutani.avg hv (T ∘ y) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [MarkovKakutani.avg, hT, ih]; rfl

/-- The map `T_(n+1) = (1 + T + ⋯ + T^n)/(n+1)`. -/
def mean (hv : Convex ℝ K) (T : K → K) (n : ℕ) (x : K) : K := avg hv (fun i => T^[i] x) n

lemma mean_continuous [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (hv : Convex ℝ K) {T : K → K} (hT : Continuous T) (n : ℕ) : Continuous (mean hv T n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    apply Continuous.subtype_mk
    exact ((continuous_subtypeVal.comp (hT.iterate (n+1))).const_smul _).add
      ((continuous_subtypeVal.comp ih).const_smul _)

lemma iterate_respects {hv : Convex ℝ K} {T : K → K} (hT : Respects hv T) (n : ℕ) :
    Respects hv T^[n] := by
  induction n with
  | zero => exact fun _ _ _ _ => rfl
  | succ n ih =>
    intro x y t ht
    simp only [Function.iterate_succ_apply', ih x y t ht, hT _ _ t ht]

/-- A map that respects convex combinations and commutes with `T` commutes with its means. -/
lemma mean_commute {hv : Convex ℝ K} {S T : K → K} (hS : Respects hv S)
    (h : Function.Commute S T) (n : ℕ) : Function.Commute S (mean hv T n) := by
  intro x
  unfold mean
  rw [hS.avg]
  congr 1
  funext i
  exact (h.iterate_right i) x

/-- All the maps `T_(n)` commute. -/
lemma means_commute {hv : Convex ℝ K} {S T : K → K} (hS : Respects hv S) (hT : Respects hv T)
    (h : Function.Commute S T) (m n : ℕ) : Function.Commute (mean hv S m) (mean hv T n) := by
  have one (i : ℕ) : Function.Commute T^[i] (mean hv S m) :=
    mean_commute (iterate_respects hT i) (h.symm.iterate_left i) m
  intro x
  -- `S_(m)` respects convex combinations only after the sums are exchanged, so exchange them.
  apply Subtype.ext
  have left : (mean hv S m (mean hv T n x) : X) = ((m:ℝ)+1)⁻¹ • ∑ i ∈ Finset.range (m+1),
      ((n:ℝ)+1)⁻¹ • ∑ j ∈ Finset.range (n+1), (S^[i] (T^[j] x) : X) := by
    unfold mean
    rw [avg_val]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [(iterate_respects hS i).avg, avg_val]
    rfl
  have right : (mean hv T n (mean hv S m x) : X) = ((n:ℝ)+1)⁻¹ • ∑ j ∈ Finset.range (n+1),
      ((m:ℝ)+1)⁻¹ • ∑ i ∈ Finset.range (m+1), (S^[i] (T^[j] x) : X) := by
    conv_lhs => unfold mean
    rw [avg_val]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change (T^[j] (mean hv S m x) : X) = _
    rw [one j x]
    unfold mean
    rw [avg_val]
  rw [left, right]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [smul_smul, mul_comm]

/-- Step 1. The images of all the means have a common point. -/
lemma common [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [T2Space X]
    (ne : K.Nonempty) (hc : IsCompact K) (hv : Convex ℝ K) (F : Set (K → K))
    (cont : ∀ T ∈ F, Continuous T) (aff : ∀ T ∈ F, Respects hv T)
    (comm : ∀ S ∈ F, ∀ T ∈ F, ∀ x, S (T x) = T (S x)) :
    ∃ x : K, ∀ T ∈ F, ∀ n, x ∈ range (mean hv T n) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : Nonempty K := ne.to_subtype
  let R : F × ℕ → K → K := fun a => mean hv a.1.1 a.2
  have cR (a) : Continuous (R a) := mean_continuous hv (cont _ a.1.2) _
  have com (a b) : Function.Commute (R a) (R b) :=
    means_commute (aff _ a.1.2) (aff _ b.1.2) (comm _ a.1.2 _ b.1.2) _ _
  -- the product `S₁ ⋯ S_k`, whose image lies in the image of each factor
  have product : ∀ s : Finset (F × ℕ), ∃ P : K → K, (∀ b, Function.Commute P (R b)) ∧
      ∀ a ∈ s, range P ⊆ range (R a) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, fun _ _ => rfl, by simp⟩
    | insert a s _ ih =>
      obtain ⟨P,hP,sub⟩ := ih
      refine ⟨R a ∘ P, fun b => (com a b).comp_left (hP b), fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact range_comp_subset_range _ _
      · rw [show R a ∘ P = P ∘ R a from funext fun x => (hP a x).symm]
        exact (range_comp_subset_range _ _).trans (sub b hb)
  obtain ⟨x,hx⟩ : (⋂ a, range (R a)).Nonempty := by
    apply CompactSpace.iInter_nonempty (fun a => (isCompact_range (cR a)).isClosed)
    intro s
    obtain ⟨P,_,sub⟩ := product s
    exact ⟨P (Classical.arbitrary K), mem_iInter₂.mpr fun a ha => sub a ha ⟨_,rfl⟩⟩
  exact ⟨x, fun T hT n => mem_iInter.mp hx (⟨T,hT⟩,n)⟩

/-- A mean changes under `T` only by `(T^n y - y)/n`. -/
lemma shift {hv : Convex ℝ K} {T : K → K} (hT : Respects hv T) (n : ℕ) (y : K) :
    (T (mean hv T n y) : X) - mean hv T n y = ((n:ℝ)+1)⁻¹ • ((T^[n+1] y : X) - y) := by
  unfold mean
  rw [hT.avg, avg_val, avg_val, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  simp only [Function.comp_apply, ← Function.iterate_succ_apply' T]
  exact Finset.sum_range_sub (fun i => (T^[i] y : X)) (n+1)

/-- ana.duality.markov-kakutani.proof. A common point of the images of all means is fixed. -/
theorem markov_kakutani {ι : Type*} [TopologicalSpace X] {p : SeminormFamily ℝ X ι}
    (hp : WithSeminorms p) (sep : ∀ x : X, x ≠ 0 → ∃ i, p i x ≠ 0)
    (ne : K.Nonempty) (hc : IsCompact K) (hv : Convex ℝ K) (F : Set (K → K))
    (cont : ∀ T ∈ F, Continuous T)
    (aff : ∀ T ∈ F, ∀ x y z : K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (z : X) = t • (x:X) + (1-t) • (y:X) → (T z : X) = t • (T x : X) + (1-t) • (T y : X))
    (comm : ∀ S ∈ F, ∀ T ∈ F, ∀ x, S (T x) = T (S x)) :
    ∃ x : K, ∀ T ∈ F, T x = x := by
  have := hp.isTopologicalAddGroup
  have := hp.continuousSMul
  have := hp.T1_of_separating sep
  have aff' : ∀ T ∈ F, Respects hv T := fun T hT x y t ht =>
    Subtype.ext (aff T hT x y _ t ht.1 ht.2 rfl)
  obtain ⟨x,hx⟩ := common ne hc hv F cont aff' comm
  refine ⟨x, fun T hT => Subtype.ext ?_⟩
  by_contra hne
  obtain ⟨i,hi⟩ := sep _ (sub_ne_zero.mpr hne)
  have cp : Continuous (p i) := hp.continuous_seminorm i
  have cd : Continuous fun q : X × X => p i (q.1 - q.2) := cp.comp (continuous_fst.sub continuous_snd)
  obtain ⟨c,hcb⟩ := (hc.prod hc).bddAbove_image cd.continuousOn
  have bound (n : ℕ) : p i (T x - x) ≤ ((n:ℝ)+1)⁻¹ * c := by
    obtain ⟨y,rfl⟩ := hx T hT n
    rw [shift (aff' T hT), map_smul_eq_mul, Real.norm_of_nonneg (show 0 ≤ ((n:ℝ)+1)⁻¹ by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    generalize T^[n+1] y = z
    exact hcb (mem_image_of_mem (fun q : X × X => p i (q.1 - q.2))
      (show ((z:X),(y:X)) ∈ K ×ˢ K from ⟨z.2, y.2⟩))
  have lim : Filter.Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹ * c) Filter.atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const c
  exact hi (le_antisymm (ge_of_tendsto' lim bound) (apply_nonneg _ _))

end Arche.Lessons.Duality.MarkovKakutani
