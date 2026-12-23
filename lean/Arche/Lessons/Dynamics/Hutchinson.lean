import Mathlib

open Set Filter Topology Metric TopologicalSpace
namespace Arche.Lessons.Dynamics.Hutchinson

variable {X : Type*} {k : ℕ}

def word (f : Fin k → X → X) (a : ℕ → Fin k) : ℕ → X → X
  | 0 => id
  | n+1 => fun x => word f a n (f (a n) x)

lemma headWord (f : Fin k → X → X) (a : ℕ → Fin k) (n : ℕ) (x : X) :
    word f a (n+1) x = f (a 0) (word f (fun m => a (m+1)) n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih _

lemma agreeWord (f : Fin k → X → X) (a b : ℕ → Fin k) (n : ℕ)
    (h : ∀ i < n, a i = b i) (x : X) : word f a n x = word f b n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [word, h n (Nat.lt_succ_self _)]
    exact ih (fun i hi => h i (by omega)) _

variable [MetricSpace X]

lemma decay (q : ℝ) (hq : 0 ≤ q) (lt : q < 1) (C : ℝ) :
    Tendsto (fun n : ℕ => C * q^n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq lt).const_mul C

def Fixed (f : Fin k → X → X) (K : Set X) :=
  K.Nonempty ∧ IsCompact K ∧ K = ⋃ i, f i '' K

/-- top.dynamics.hutchinson.proof. Addresses give the unique compact attractor. -/
theorem attractor [CompleteSpace X] [Nonempty X] (hk : 0 < k)
    (f : Fin k → X → X) (q : ℝ) (hq : q < 1)
    (lip : ∀ i x y, dist (f i x) (f i y) ≤ q * dist x y) :
    ∃ K : Set X, Fixed f K ∧ (∀ L, Fixed f L → L = K) ∧
      ∃ π : (ℕ → Fin k) → X, Continuous π ∧ range π = K ∧
        ∀ a x, Tendsto (fun n => word f a n x) atTop (𝓝 (π a)) := by
  classical
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let r := max q 0
  have pos : 0 ≤ r := le_max_right _ _
  have lt : r < 1 := max_lt hq zero_lt_one
  have bound (a : ℕ → Fin k) (n : ℕ) (x y : X) :
      dist (word f a n x) (word f a n y) ≤ dist x y * r^n := by
    induction n generalizing x y with
    | zero => simp [word]
    | succ n ih =>
      have h := (lip (a n) x y).trans
        (mul_le_mul_of_nonneg_right (show q ≤ r from le_max_left _ _) dist_nonneg)
      exact (ih _ _).trans ((mul_le_mul_of_nonneg_right h (pow_nonneg pos n)).trans_eq
        (by rw [pow_succ]; ring))
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨j, _, maxj⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Fin k))
    (f := fun i => dist x (f i x)) (continuous_of_discreteTopology.continuousOn)
  let C := dist x (f j x)
  have diff (a : ℕ → Fin k) (n : ℕ) :
      dist (word f a n x) (word f a (n+1) x) ≤ C * r^n :=
    (bound a n x (f (a n) x)).trans
      (mul_le_mul_of_nonneg_right (maxj (mem_univ (a n))) (pow_nonneg pos _))
  choose π conv using fun a => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r C lt (diff a))
  have err (a : ℕ → Fin k) (n : ℕ) :
      dist (word f a n x) (π a) ≤ C * r^n / (1-r) :=
    dist_le_of_le_geometric_of_tendsto r C lt (diff a) (conv a) n
  have allconv (a : ℕ → Fin k) (y : X) :
      Tendsto (fun n => word f a n y) atTop (𝓝 (π a)) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [(decay r pos lt (dist y x)).eventually (gt_mem_nhds (half_pos he)),
      Metric.tendsto_nhds.mp (conv a) _ (half_pos he)] with n h u
    exact (dist_triangle _ (word f a n x) _).trans_lt
      ((add_lt_add ((bound a n y x).trans_lt h) u).trans_eq (add_halves e))
  have cont : Continuous π := by
    refine continuous_iff_continuousAt.mpr fun a => Metric.tendsto_nhds.mpr fun e he => ?_
    have lim : Tendsto (fun n : ℕ => C * r^n / (1-r)) atTop (𝓝 0) := by
      simpa using (decay r pos lt C).div_const (1-r)
    obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (half_pos he))).exists
    have same : ∀ᶠ b in 𝓝 a, ∀ i ∈ Finset.range n, b i = a i := by
      apply (eventually_all_finite (Finset.range n).finite_toSet).mpr
      intro i _
      exact (continuous_apply i).continuousAt
        (isOpen_discrete ({a i} : Set (Fin k)) |>.mem_nhds (mem_singleton _))
    filter_upwards [same] with b hb
    have eq := agreeWord f b a n (fun i hi => hb i (Finset.mem_range.mpr hi)) x
    have u := (err b n).trans_lt hn
    rw [eq, dist_comm] at u
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add u ((err a n).trans_lt hn)).trans_eq (add_halves e))
  have fc (i : Fin k) : Continuous (f i) := by
    apply (show LipschitzWith ⟨r,pos⟩ (f i) from ?_).continuous
    exact LipschitzWith.of_dist_le_mul fun y z =>
      (lip i y z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have split (a : ℕ → Fin k) : π a = f (a 0) (π fun m => a (m+1)) := by
    have h := (conv a).comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def, headWord] at h
    exact tendsto_nhds_unique h ((fc _).continuousAt.tendsto.comp (conv _))
  have fixed : Fixed f (range π) := by
    refine ⟨range_nonempty _, isCompact_range cont, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨a,rfl⟩
      exact mem_iUnion.mpr ⟨a 0, _, mem_range_self _, (split a).symm⟩
    · intro z hz
      obtain ⟨i, _, ⟨a,rfl⟩, rfl⟩ := mem_iUnion.mp hz
      exact ⟨fun m => Nat.casesOn m i a, split (fun m => Nat.casesOn m i a)⟩
  refine ⟨range π, fixed, ?_, π, cont, rfl, allconv⟩
  rintro L ⟨ne, compact, eq⟩
  obtain ⟨z,hz⟩ := ne
  have inside (i : Fin k) : MapsTo (f i) L L := by
    intro y hy
    rw [eq]
    exact mem_iUnion.mpr ⟨i,y,hy,rfl⟩
  have sub : range π ⊆ L := by
    rintro _ ⟨a,rfl⟩
    have stays (n : ℕ) (y : X) (hy : y ∈ L) : word f a n y ∈ L := by
      induction n generalizing y with
      | zero => exact hy
      | succ n ih => exact ih _ (inside (a n) hy)
    exact compact.isClosed.mem_of_tendsto (allconv a z) (Eventually.of_forall fun n => stays n z hz)
  refine Subset.antisymm ?_ sub
  intro y hy
  have prev (w : L) : ∃ i : Fin k, ∃ v : L, f i v.val = w.val := by
    have mem := (Set.ext_iff.mp eq w.val).mp w.property
    obtain ⟨i,v,hv,h⟩ := mem_iUnion.mp mem
    exact ⟨i,⟨v,hv⟩,h⟩
  choose index pred link using prev
  let v : ℕ → L := Nat.rec ⟨y,hy⟩ (fun _ => pred)
  let a (n : ℕ) := index (v n)
  have unwind (n : ℕ) : word f a n (v n).val = y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change word f a n (f (index (v n)) (pred (v n)).val) = y
      rwa [link]
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp compact.isBounded
  refine ⟨a, tendsto_nhds_unique (allconv a z) (Metric.tendsto_nhds.mpr ?_)⟩
  intro e he
  filter_upwards [(decay r pos lt D).eventually (gt_mem_nhds he)] with n hn
  have b := (bound a n z (v n).val).trans
    (mul_le_mul_of_nonneg_right (hD hz (v n).property) (pow_nonneg pos n))
  rw [unwind] at b
  exact b.trans_lt hn

end Arche.Lessons.Dynamics.Hutchinson
