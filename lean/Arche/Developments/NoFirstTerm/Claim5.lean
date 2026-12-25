import Arche.Developments.NoFirstTerm.Claim2

set_option autoImplicit false

namespace Arche.Developments.NoFirstTerm.Claim5

/-!
Certificate for the claim `m5` of `dev.top.filters.unordered-sums.no-first-term`: the problem "How
often can a rising function jump?". The proof is the one of the text.
-/

open Set Claim1 Claim2

/-- The height of the jump at `t`: the greatest lower bound of all `f v` with `v > t`, minus the
least upper bound of all `f u` with `u < t`. -/
noncomputable def jump (f : ℝ → ℝ) (t : ℝ) : ℝ := sInf (f '' Ioi t) - sSup (f '' Iio t)

variable {f : ℝ → ℝ}

theorem lub (hf : Monotone f) (t : ℝ) : IsLUB (f '' Iio t) (sSup (f '' Iio t)) :=
  isLUB_csSup (nonempty_Iio.image f) ⟨f t, by rintro _ ⟨u, hu, rfl⟩; exact hf (le_of_lt hu)⟩

theorem glb (hf : Monotone f) (t : ℝ) : IsGLB (f '' Ioi t) (sInf (f '' Ioi t)) :=
  isGLB_csInf (nonempty_Ioi.image f) ⟨f t, by rintro _ ⟨u, hu, rfl⟩; exact hf (le_of_lt hu)⟩

theorem around (hf : Monotone f) (t : ℝ) : sSup (f '' Iio t) ≤ f t ∧ f t ≤ sInf (f '' Ioi t) :=
  ⟨(lub hf t).2 (by rintro _ ⟨u, hu, rfl⟩; exact hf (le_of_lt hu)),
    (glb hf t).2 (by rintro _ ⟨u, hu, rfl⟩; exact hf (le_of_lt hu))⟩

theorem jump_nonneg (hf : Monotone f) (t : ℝ) : 0 ≤ jump f t :=
  sub_nonneg.2 ((around hf t).1.trans (around hf t).2)

theorem continuousAt (hf : Monotone f) {t : ℝ} (h : jump f t = 0) : ContinuousAt f t := by
  have h1 := around hf t
  have h2 : sInf (f '' Ioi t) - sSup (f '' Iio t) = 0 := h
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨_, ⟨u, hu, rfl⟩, hu', -⟩ := (lub hf t).exists_between
    (show f t - ε < sSup (f '' Iio t) by linarith)
  obtain ⟨_, ⟨v, hv, rfl⟩, -, hv'⟩ := (glb hf t).exists_between
    (show sInf (f '' Ioi t) < f t + ε by linarith)
  filter_upwards [Ioo_mem_nhds hu hv] with y hy
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hf hy.1.le, hf hy.2.le]

theorem jump_le (hf : Monotone f) {c t d : ℝ} (h1 : c < t) (h2 : t < d) :
    jump f t ≤ f d - f c :=
  sub_le_sub ((glb hf t).1 ⟨d, h2, rfl⟩) ((lub hf t).1 ⟨c, h1, rfl⟩)

/-- The jumps at finitely many points between `a` and `b` have together at most the height
`f b - f a`. -/
theorem sum_jumps (hf : Monotone f) {a : ℝ} (E : Finset ℝ) :
    ∀ b, a ≤ b → (∀ t ∈ E, a < t ∧ t < b) → ∑ t ∈ E, jump f t ≤ f b - f a := by
  classical
  induction E using Finset.induction_on_max with
  | empty => intro b hab _; simpa using hf hab
  | insert t E hE ih =>
    intro b _ hb
    have ht := hb t (Finset.mem_insert_self _ _)
    have hm : (insert a E).max' (Finset.insert_nonempty _ _) < t := by
      rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ht.1
      · exact hE y hy
    obtain ⟨c, hc1, hc2⟩ := exists_between hm
    have hlt : ∀ y ∈ insert a E, y < c := fun y hy => (Finset.le_max' _ y hy).trans_lt hc1
    have h1 := ih c (hlt a (Finset.mem_insert_self _ _)).le fun y hy =>
      ⟨(hb y (Finset.mem_insert_of_mem hy)).1, hlt y (Finset.mem_insert_of_mem hy)⟩
    have h2 := jump_le hf hc2 ht.2
    rw [Finset.sum_insert fun h => lt_irrefl t (hE t h)]
    linarith

/-- At most countably many jumps are not `0`: this is the theorem on unordered sums, applied to the
points between `-n` and `n`. -/
theorem countable_jumps (hf : Monotone f) : {t | jump f t ≠ 0}.Countable := by
  have h : ∀ n : ℕ, {t : Ioo (-(n : ℝ)) n | jump f t ≠ 0}.Countable := by
    intro n
    refine countable_support ((sum_iff _).2 ⟨f n - f (-n), fun E => ?_⟩)
    have h1 := sum_jumps hf (a := -(n : ℝ)) (E.map (Function.Embedding.subtype _)) n
      (by linarith [n.cast_nonneg (α := ℝ)]) (by
        intro t ht
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 ht
        exact y.2)
    rw [Finset.sum_map] at h1
    simp only [abs_of_nonneg (jump_nonneg hf _)]
    exact h1
  refine (countable_iUnion fun n => (h n).image Subtype.val).mono fun t ht => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  exact mem_iUnion.2 ⟨n, ⟨t, abs_lt.1 hn⟩, ht, rfl⟩

/-- The claim `m5`. Let `f s ≤ f t` whenever `s ≤ t`.
1. The greatest lower bound and the least upper bound in the definition of the jump exist.
2. All jumps are `≥ 0`, and `f` is continuous at `t` if the jump there is `0`.
3. For `a < t 1 < ⋯ < t m < b` the sum of the jumps at these points is at most `f b - f a`.
4. `f` is continuous at all but countably many points. -/
theorem certificate (f : ℝ → ℝ) (hf : ∀ s t, s ≤ t → f s ≤ f t) :
    (∀ t, IsGLB (f '' {v | t < v}) (sInf (f '' {v | t < v})) ∧
      IsLUB (f '' {u | u < t}) (sSup (f '' {u | u < t})) ∧
      jump f t = sInf (f '' {v | t < v}) - sSup (f '' {u | u < t})) ∧
    (∀ t, 0 ≤ jump f t ∧ (jump f t = 0 → ContinuousAt f t)) ∧
    (∀ (a b : ℝ) (m : ℕ) (t : Fin m → ℝ), a < b → StrictMono t → (∀ k, a < t k ∧ t k < b) →
      ∑ k, jump f (t k) ≤ f b - f a) ∧
    {t | ¬ ContinuousAt f t}.Countable := by
  have hf : Monotone f := fun s t => hf s t
  refine ⟨fun t => ⟨glb hf t, lub hf t, rfl⟩, fun t => ⟨jump_nonneg hf t, continuousAt hf⟩,
    fun a b m t hab ht h => ?_, (countable_jumps hf).mono ?_⟩
  swap
  · intro t ht h
    exact ht (continuousAt hf h)
  have h1 := sum_jumps hf (Finset.univ.map ⟨t, ht.injective⟩) b hab.le (by
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.1 hy
    exact h k)
  rwa [Finset.sum_map] at h1

end Arche.Developments.NoFirstTerm.Claim5
