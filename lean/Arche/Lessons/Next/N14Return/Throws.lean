import Arche.Lessons.Next.N14Return.OwnPiece
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.BorelCantelli

/-! Independent throws with one distribution, for `ana.recurrence.eg-loaded-coin`: the shift preserves
the law, after `m` throws one begins anew, every word comes, and the mean return of a word.
The space is the set of all sequences of results, with the product measure `law P` of independent
throws that all have the distribution `P`. -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace Arche.Lessons.Next.N14Return.Throws

open Words

variable {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- The law of a sequence of independent throws with the distribution `P`. -/
noncomputable abbrev law (P : Measure α) [IsProbabilityMeasure P] : Measure (ℕ → α) :=
  Measure.infinitePi fun _ => P

/-- The shift forgets the first throw. -/
def shift (x : ℕ → α) : ℕ → α := fun n => x (n + 1)

omit [DiscreteMeasurableSpace α] in
theorem shift_measurable : Measurable (shift : (ℕ → α) → ℕ → α) :=
  Measurable.of_eval fun n => measurable_pi_apply (n + 1)

omit [MeasurableSpace α] [DiscreteMeasurableSpace α] in
theorem shift_iterate (m : ℕ) (x : ℕ → α) (n : ℕ) : shift^[m] x n = x (n + m) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', shift, ih, add_right_comm, add_assoc]

/-- The sequences whose first `m` throws lie in given sets. -/
def box {m : ℕ} (t : Fin m → Set α) : Set (ℕ → α) := {x | ∀ i : Fin m, x i ∈ t i}

/-- The piece of the sequences that begin with the word `w`. -/
def piece {m : ℕ} (w : Fin m → α) : Set (ℕ → α) := {x | ∀ i : Fin m, x i = w i}

omit [MeasurableSpace α] [DiscreteMeasurableSpace α] in
theorem piece_eq_box {m : ℕ} (w : Fin m → α) : piece w = box fun i => {w i} := rfl

theorem measurableSet_box {m : ℕ} (t : Fin m → Set α) : MeasurableSet (box t) := by
  simp only [box, ofPred_forall]
  exact MeasurableSet.iInter fun i => measurable_pi_apply (i : ℕ) MeasurableSet.of_discrete

theorem measurableSet_piece {m : ℕ} (w : Fin m → α) : MeasurableSet (piece w) :=
  piece_eq_box w ▸ measurableSet_box _

variable (P : Measure α) [IsProbabilityMeasure P]

/-- The first `m` throws and finitely many of the later ones are independent. -/
theorem law_box_inter {m : ℕ} (t : Fin m → Set α) (s : Finset ℕ) (u : ℕ → Set α) :
    law P (box t ∩ shift^[m] ⁻¹' (Set.pi s u)) = (∏ i, P (t i)) * ∏ i ∈ s, P (u i) := by
  classical
  let r : ℕ → Set α := fun n => if h : n < m then t ⟨n, h⟩ else u (n - m)
  have hr : ∀ i, r (i + m) = u i := fun i => by simp [r]
  have hset : box t ∩ shift^[m] ⁻¹' (Set.pi s u) =
      Set.pi (↑(Finset.range m ∪ s.map (addRightEmbedding m)) : Set ℕ) r := by
    ext x
    simp only [mem_inter_iff, box, mem_ofPred_eq, mem_preimage, Set.mem_pi, Finset.mem_coe,
      Finset.mem_union, Finset.mem_range, Finset.mem_map, addRightEmbedding_apply, shift_iterate]
    constructor
    · rintro ⟨h1, h2⟩ n (hn | ⟨i, hi, rfl⟩)
      · simpa [r, hn] using h1 ⟨n, hn⟩
      · rw [hr]; exact h2 i hi
    · intro h
      refine ⟨fun i => by simpa [r] using h i (Or.inl i.2), fun i hi => ?_⟩
      rw [← hr i]
      exact h (i + m) (Or.inr ⟨i, hi, rfl⟩)
  have hdisj : Disjoint (Finset.range m) (s.map (addRightEmbedding m)) := by
    rw [Finset.disjoint_left]
    intro n hn h
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 h
    simp at hn
  rw [hset, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete,
    Finset.prod_union hdisj, Finset.prod_map, Finset.prod_range]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by simp [r]
  · exact Finset.prod_congr rfl fun i _ => by rw [addRightEmbedding_apply, hr]

theorem law_box {m : ℕ} (t : Fin m → Set α) : law P (box t) = ∏ i, P (t i) := by
  simpa using law_box_inter P t ∅ fun _ => univ

theorem law_piece {m : ℕ} (w : Fin m → α) : law P (piece w) = ∏ i, P {w i} := by
  rw [piece_eq_box, law_box]

/-- After `m` throws one begins anew: the throws after the first `m` have the law of the whole
sequence, whatever the first `m` were. -/
theorem map_restrict_box {m : ℕ} (t : Fin m → Set α) :
    ((law P).restrict (box t)).map shift^[m] = law P (box t) • law P := by
  have hm : Measurable (shift^[m] : (ℕ → α) → ℕ → α) := shift_measurable.iterate m
  rcases eq_or_ne (law P (box t)) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0, h0, Measure.map_zero, zero_smul]
  have h1 : (law P (box t))⁻¹ • ((law P).restrict (box t)).map shift^[m] = law P := by
    refine Measure.eq_infinitePi _ fun s u hu => ?_
    have hs : MeasurableSet (Set.pi (s : Set ℕ) u) :=
      MeasurableSet.pi s.countable_toSet fun _ _ => MeasurableSet.of_discrete
    rw [smul_apply, Measure.map_apply hm hs, Measure.restrict_apply (hm hs), inter_comm,
      law_box_inter, ← law_box, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
  have h2 := congrArg (law P (box t) • ·) h1
  simpa only [smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_smul] using h2

/-- The mean over the sequences that begin in a box, of a quantity of the later throws. -/
theorem lintegral_anew {m : ℕ} (t : Fin m → Set α) {f : (ℕ → α) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in box t, f (shift^[m] x) ∂(law P) = law P (box t) * ∫⁻ x, f x ∂(law P) := by
  rw [← lintegral_map hf (shift_measurable.iterate m), map_restrict_box, lintegral_smul_measure,
    smul_eq_mul]

/-- The shift preserves the law, because it only forgets the first throw. -/
theorem shift_preserves : MeasurePreserving shift (law P) (law P) := by
  refine ⟨shift_measurable, ?_⟩
  have h : box (fun _ : Fin 1 => (univ : Set α)) = univ := by simp [box]
  simpa [h] using map_restrict_box P fun _ : Fin 1 => (univ : Set α)

/-! ### Every word comes -/

variable {P}

/-- The times `j m` cut the sequence into blocks of the length `m`. That the blocks spell the word
`w` are independent events. -/
theorem blocks_indep {m : ℕ} (hm : 0 < m) (w : Fin m → α) :
    ProbabilityTheory.iIndepSet (fun j : ℕ => shift^[j * m] ⁻¹' piece w) (law P) := by
  classical
  rw [ProbabilityTheory.iIndepSet_iff_meas_biInter
    fun j => shift_measurable.iterate _ (measurableSet_piece w)]
  intro S
  let g : ℕ × Fin m → ℕ := fun p => p.2 + p.1 * m
  have hmod : ∀ p, g p % m = p.2 := fun p => by
    simp [g, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]
  have hdiv : ∀ p, g p / m = p.1 := fun p => by
    simp [g, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt p.2.2]
  have hg : Function.Injective g := fun p q h =>
    Prod.ext (by rw [← hdiv p, ← hdiv q, h]) (Fin.ext (by rw [← hmod p, ← hmod q, h]))
  let t : ℕ → Set α := fun n => {w ⟨n % m, Nat.mod_lt _ hm⟩}
  have ht : ∀ p, t (g p) = {w p.2} := fun p => by simp only [t, hmod]
  have hset : ⋂ j ∈ S, shift^[j * m] ⁻¹' piece w =
      Set.pi (↑((S ×ˢ (Finset.univ : Finset (Fin m))).image g) : Set ℕ) t := by
    ext x
    simp only [mem_iInter, mem_preimage, piece, mem_ofPred_eq, shift_iterate, Set.mem_pi,
      Finset.mem_coe, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · rintro h n ⟨p, hp, rfl⟩
      rw [ht]
      exact h p.1 hp p.2
    · intro h j hj i
      have := h (g (j, i)) ⟨(j, i), hj, rfl⟩
      rw [ht] at this
      exact this
  rw [hset, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete,
    Finset.prod_image fun _ _ _ _ h => hg h, Finset.prod_product]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [((shift_preserves P).iterate _).measure_preimage (measurableSet_piece w).nullMeasurableSet,
    law_piece]
  exact Finset.prod_congr rfl fun i _ => by rw [ht]

/-- By the lemma of Borel and Cantelli almost every sequence contains every word. -/
theorem every_word (hP : ∀ a, 0 < P {a}) {m : ℕ} (hm : 0 < m) (w : Fin m → α) :
    ∀ᵐ x ∂(law P), ∃ n : ℕ, shift^[n] x ∈ piece w := by
  have hE : ∀ j : ℕ, MeasurableSet (shift^[j * m] ⁻¹' piece w : Set (ℕ → α)) :=
    fun j => shift_measurable.iterate _ (measurableSet_piece w)
  have hsum : ∑' j : ℕ, law P (shift^[j * m] ⁻¹' piece w) = ⊤ := by
    simp only [((shift_preserves P).iterate _).measure_preimage
      (measurableSet_piece w).nullMeasurableSet, law_piece]
    exact ENNReal.tsum_const_eq_top_of_ne_zero
      (Finset.prod_ne_zero_iff.2 fun i _ => (hP (w i)).ne')
  have h1 := ProbabilityTheory.measure_limsup_eq_one hE (blocks_indep hm w) hsum
  have h2 := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hE)).2 h1
  filter_upwards [h2] with x hx
  obtain ⟨j, hj⟩ := (mem_limsup_iff_frequently_mem.1 hx).exists
  exact ⟨j * m, hj⟩

/-- The mean number of further throws until the last `m` throws spell the word of the first `m`
is the number of the words. -/
theorem mean_word [Fintype α] (hP : ∀ a, 0 < P {a}) {m : ℕ} (hm : 0 < m) :
    ∫⁻ x, (retTime shift {y | ∀ i < m, y i = x i} x : ℝ≥0∞) ∂(law P) =
      (Fintype.card α : ℝ≥0∞) ^ m := by
  classical
  have key := OwnPiece.own_piece (shift_preserves P) (A := fun w : Fin m → α => piece w)
    (R := fun x => retTime shift {y | ∀ i < m, y i = x i} x)
    (fun w => measurableSet_piece w)
    (fun v w hvw => disjoint_left.2 fun x hv hw =>
      hvw (funext fun i => (hv i).symm.trans (hw i)))
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨fun i => x i, fun _ => rfl⟩)
    (fun w x hx => by
      congr 1
      ext y
      exact ⟨fun h i => (h i i.2).trans (hx i), fun h i hi => (h ⟨i, hi⟩).trans (hx ⟨i, hi⟩).symm⟩)
  rw [key.2.2 (ae_all_iff.2 fun w => every_word hP hm w)]
  simp

end Arche.Lessons.Next.N14Return.Throws
