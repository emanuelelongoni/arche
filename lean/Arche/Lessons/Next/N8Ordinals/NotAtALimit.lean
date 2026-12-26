import Arche.Lessons.Next.N8Ordinals.ErasingEnds
open Ordinal Order Filter Topology
noncomputable section
namespace Arche.Lessons.Next.N8Ordinals.NotAtALimit
open Rounds ErasingEnds

/-- Step 1: the least number of rounds after which nothing is left is not a limit ordinal. -/
lemma not_limit {F : Set ℝ} (ne : F.Nonempty) (hF : IsClosed F) {p q : ℝ} (sub : F ⊆ Set.Icc p q)
    {a : Ordinal.{0}} (h : rounds F a = ∅) (least : ∀ b < a, rounds F b ≠ ∅) :
    ¬ IsSuccLimit a := by
  intro hl
  -- the complements cover `[p, q]`, and finitely many of them are enough
  obtain ⟨t, ht⟩ := (isCompact_Icc (a := p) (b := q)).elim_finite_subcover
    (fun b : Set.Iio a => (rounds F b)ᶜ) (fun b => (closed_rounds hF b).isOpen_compl) (by
      intro x _
      by_contra hn
      simp only [Set.mem_iUnion, not_exists, Set.mem_compl_iff, not_not] at hn
      exact (h ▸ (mem_limit hl).mpr fun b hb => hn ⟨b, hb⟩ : x ∈ (∅ : Set ℝ)))
  have tn : t.Nonempty := by
    obtain ⟨x, hx⟩ := ne
    obtain ⟨b, hb, _⟩ := Set.mem_iUnion₂.mp (ht (sub hx))
    exact ⟨b, hb⟩
  -- one of them contains the others
  obtain ⟨m, _, hm⟩ := t.exists_max_image id tn
  refine least m m.2 (Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
  obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp (ht (sub (erase_sub _ hx)))
  exact hxb (erase_anti (hm b hb) hx)

/-- Step 2: a closed bounded set in which all points are isolated is finite. The intervals around
its points and its complement (the index `none`) cover `[p, q]`. -/
lemma finite_of_isolated {A : Set ℝ} (hA : IsClosed A) {p q : ℝ} (sub : A ⊆ Set.Icc p q)
    (h : ∀ x ∈ A, Isolated A x) : A.Finite := by
  choose l r hl hr only using fun x : A => (h x x.2).2
  let U : Option A → Set ℝ := fun i => i.elim Aᶜ fun x => Set.Ioo (l x) (r x)
  obtain ⟨t, ht⟩ := (isCompact_Icc (a := p) (b := q)).elim_finite_subcover U
    (fun i => match i with
      | none => hA.isOpen_compl
      | some _ => isOpen_Ioo)
    (fun x _ => by
      by_cases hx : x ∈ A
      · exact Set.mem_iUnion.mpr ⟨some ⟨x, hx⟩, hl _, hr _⟩
      · exact Set.mem_iUnion.mpr ⟨none, hx⟩)
  refine (((t.finite_toSet).preimage (Option.some_injective A).injOn).image Subtype.val).subset
    fun y hy => ?_
  obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp (ht (sub hy))
  match i, hi, hyi with
  | none, _, hyi => exact (hyi hy).elim
  | some x, hi, hyi => exact ⟨x, hi, (only x y hy hyi.1 hyi.2).symm⟩

/-- The part for `k`: the copy of `S_k` between `2k` and `2k+1`. -/
def P (k : ℕ) : Set ℝ := (fun s : ℝ => 2 * (k : ℝ) + 1 / k * s) '' S k

/-- The set of Step 3: the numbers `2k + s/k` with `k ≥ 1` and `s ∈ S_k`. -/
def G : Set ℝ := {x | ∃ k : ℕ, 1 ≤ k ∧ ∃ s ∈ S k, x = 2 * k + s / k}

lemma G_eq : G = ⋃ k : {k : ℕ // 1 ≤ k}, P k := by
  ext x
  simp only [G, P, Set.mem_iUnion, Set.mem_image, Subtype.exists, Set.mem_ofPred_eq]
  refine exists_congr fun k => ?_
  constructor
  · rintro ⟨hk, s, hs, rfl⟩
    exact ⟨hk, s, hs, by ring⟩
  · rintro ⟨hk, s, hs, rfl⟩
    exact ⟨hk, s, hs, by ring⟩

lemma P_bounds {k : ℕ} (hk : 1 ≤ k) : P k ⊆ Set.Icc (2 * (k : ℝ)) (2 * k + 1) := by
  rintro _ ⟨s, hs, rfl⟩
  have b := S_bounds hs
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h0 : 0 ≤ 1 / (k : ℝ) * s := mul_nonneg (by positivity) b.1
  have h1 : 1 / (k : ℝ) * s ≤ 1 := by rw [one_div_mul_eq_div, div_le_one k0]; exact b.2
  constructor <;> simp only <;> linarith

lemma S_compact (k : ℕ) : IsCompact (S k) :=
  Metric.isCompact_of_isClosed_isBounded (S_closed k)
    ((Metric.isBounded_Icc (0 : ℝ) k).subset fun _ hs => S_bounds hs)

lemma P_closed (k : ℕ) : IsClosed (P k) := ((S_compact k).image (by fun_prop)).isClosed

lemma G_closed : IsClosed G := by
  rw [G_eq]
  refine LocallyFinite.isClosed_iUnion (fun x => ?_) fun k => P_closed k
  refine ⟨Set.Iio (x + 1), Iio_mem_nhds (by linarith), ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (x + 1)
  refine ((Set.finite_Iio N).preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨k, hk⟩ ⟨y, hy, hy'⟩
  have b := (P_bounds hk hy).1
  have : (k : ℝ) < N := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : y < x + 1 := hy'
    linarith
  exact Nat.cast_lt.mp this

/-- The parts do not influence each other. -/
lemma G_part {k : ℕ} (hk : 1 ≤ k) :
    G ∩ Set.Ioo (2 * (k : ℝ) - 1 / 2) (2 * k + 3 / 2) = P k := by
  rw [G_eq]
  ext x
  constructor
  · rintro ⟨h, h1, h2⟩
    obtain ⟨⟨i, hi⟩, hx⟩ := Set.mem_iUnion.mp h
    have b := P_bounds hi hx
    have e : i = k := by
      rcases lt_trichotomy i k with h | h | h
      · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
        linarith [b.2]
      · exact h
      · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast h
        linarith [b.1]
    exact e ▸ hx
  · intro hx
    have b := P_bounds hk hx
    exact ⟨Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hx⟩, by linarith [b.1], by linarith [b.2]⟩

lemma G_rounds {k : ℕ} (hk : 1 ≤ k) (a : Ordinal.{0}) :
    rounds G a ∩ Set.Ioo (2 * (k : ℝ) - 1 / 2) (2 * k + 3 / 2) =
      (fun s : ℝ => 2 * (k : ℝ) + 1 / k * s) '' rounds (S k) a := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  exact rounds_copy (by positivity) (G_part hk) a

/-- x.logic.ordinals.not-at-a-limit.solution. (a) For a non-empty closed bounded set the least
number of rounds after which nothing is left is `b + 1`, and `F_b` is finite. (b) The closed set `G`
is empty after `ω` rounds and not after finitely many. -/
theorem not_at_a_limit :
    (∀ F : Set ℝ, F.Nonempty → IsClosed F → Bornology.IsBounded F →
      (∃ a : Ordinal.{0}, rounds F a = ∅) →
      ∃ b : Ordinal.{0}, IsLeast {a | rounds F a = ∅} (b + 1) ∧ (rounds F b).Finite) ∧
    IsClosed G ∧ rounds G ω = ∅ ∧ ∀ n : ℕ, rounds G n ≠ ∅ := by
  refine ⟨fun F ne hF bd ex => ?_, G_closed, ?_, fun n => ?_⟩
  · obtain ⟨p, hp⟩ := bd.bddBelow
    obtain ⟨q, hq⟩ := bd.bddAbove
    have sub : F ⊆ Set.Icc p q := fun x hx => ⟨hp hx, hq hx⟩
    obtain ⟨a, ha, least⟩ := WellFounded.has_min wellFounded_lt {a | rounds F a = ∅} ex
    have ha : rounds F a = ∅ := ha
    have low : ∀ b < a, rounds F b ≠ ∅ := fun b hb h => least b h hb
    rcases zero_or_succ_or_isSuccLimit a with rfl | ⟨b, rfl⟩ | hl
    · simp only [rounds, erase_zero] at ha
      exact (ne.ne_empty ha).elim
    · rw [succ_eq_add_one] at ha low least
      refine ⟨b, ⟨ha, fun c hc => not_lt.mp (least c hc)⟩, ?_⟩
      refine finite_of_isolated (closed_rounds hF b) ((erase_sub b).trans sub) fun x hx => ?_
      by_contra hn
      simp only [rounds] at ha hx hn
      rw [erase_add_one] at ha
      exact (ha ▸ (⟨hx, hn⟩ : x ∈ {x | x ∈ _ ∧ ¬ _}) : x ∈ (∅ : Set ℝ))
    · exact (not_limit ne hF sub ha low hl).elim
  · refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have hG := erase_sub _ hx
    rw [G_eq] at hG
    obtain ⟨⟨k, hk⟩, hP⟩ := Set.mem_iUnion.mp hG
    have hn : x ∈ rounds G (k + 1 : ℕ) :=
      (mem_limit isSuccLimit_omega0).mp hx _ (natCast_lt_omega0 _)
    have := (G_rounds hk _).subset ⟨hn, ((G_part hk).superset hP).2⟩
    rw [rounds_S_empty (Nat.lt_succ_self k)] at this
    simp at this
  · exact Set.ne_empty_iff_nonempty.mpr ⟨_, ((G_rounds (Nat.le_add_left 1 n) n).superset
      ⟨0, rounds_S_nonempty (Nat.le_succ n), rfl⟩).1⟩

end Arche.Lessons.Next.N8Ordinals.NotAtALimit
