import Arche.Lessons.Degrees.Trees
import Mathlib.Probability.ProductMeasure

/-! # A list of all tests (step 1 of logic.degrees.randomness.proof) -/

noncomputable section
open Encodable Denumerable MeasureTheory
open scoped Classical ENNReal
namespace Arche.Lessons.Degrees.Tests
open Shared Shared2 Oracle Trees

/-! ### The measure and the tests -/

/-- Zero and one with the weights `1/2`. -/
def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := ⟨by
  simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The product measure on `{0,1}^ℕ`. -/
def μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coin

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

/-- `[σ]`, the set of the sequences that begin with `σ`. -/
def cyl (σ : List Bool) : Set (ℕ → Bool) := {x | beg x σ.length = σ}

lemma cyl_eq_pi (σ : List Bool) :
    cyl σ = Set.pi (Finset.range σ.length) fun i => {σ.getD i false} := by
  ext x
  simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
    Set.mem_singleton_iff]
  constructor
  · intro h i hi
    have := beg_getElem? (x := x) hi
    rw [h, List.getElem?_eq_getElem hi, Option.some_inj] at this
    rw [List.getD_eq_getElem _ _ hi, this]
  · refine fun h => List.ext_getElem (by simp) fun i _ hi => ?_
    have := h i hi
    rw [List.getD_eq_getElem _ _ hi] at this
    simp [beg, this]

lemma measurableSet_cyl (σ : List Bool) : MeasurableSet (cyl σ) := by
  rw [cyl_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _

/-- `[σ]` has the measure `2^{-|σ|}`. -/
lemma measure_cyl (σ : List Bool) : μ (cyl σ) = 2⁻¹ ^ σ.length := by
  have h (b : Bool) : coin {b} = 2⁻¹ := by
    cases b <;> simp [coin]
  rw [cyl_eq_pi, μ, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
  simp [h]

/-- The union of the `[σ]` with `(n, σ) ∈ W`. -/
def union (W : Set (ℕ × List Bool)) (n : ℕ) : Set (ℕ → Bool) := {x | ∃ σ, (n, σ) ∈ W ∧ x ∈ cyl σ}

/-- A test is a sequence `V₁, V₂, …`, where `V_n` is the union of the `[σ]` with `(n, σ) ∈ W` for one
listable set `W`, and where the measure of `V_n` is at most `2^{-n}`. The value `V 0` plays no role. -/
def IsTest (V : ℕ → Set (ℕ → Bool)) : Prop := ∃ W : Set (ℕ × List Bool), REPred (· ∈ W) ∧
  ∀ n ≥ 1, V n = union W n ∧ μ (V n) ≤ 2⁻¹ ^ n

lemma measurableSet_union (W : Set (ℕ × List Bool)) (n : ℕ) : MeasurableSet (union W n) := by
  have : union W n = ⋃ σ ∈ {σ | (n, σ) ∈ W}, cyl σ := by ext; simp [union]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun σ _ => measurableSet_cyl σ

/-! ### A computation with finitely many fractions -/

lemma nodup_words (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    change ((words n).map _ ++ (words n).map _).Nodup
    refine List.Nodup.append (ih.map (List.cons_injective)) (ih.map (List.cons_injective)) ?_
    intro σ h1 h2
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨_, -, h⟩ := List.mem_map.1 h2
    simp at h

/-- The sequences of the length `m` that begin with a member of `l`. -/
def above (l : List (List Bool)) (m : ℕ) : List (List Bool) :=
  (words m).filter fun w => ∃ σ ∈ l, σ <+: w

/-- A length that no member of `l` exceeds. -/
def top (l : List (List Bool)) : ℕ := l.flatten.length

lemma length_le_top {l : List (List Bool)} {σ : List Bool} (h : σ ∈ l) : σ.length ≤ top l :=
  (List.sublist_flatten_of_mem h).length_le

/-- The measure of the union of the `[σ]` with `σ ∈ l` is at most `2^{-n}`, as a condition on natural
numbers. -/
def Small (n : ℕ) (l : List (List Bool)) : Prop := (above l (top l)).length * 2 ^ n ≤ 2 ^ top l

lemma prefix_beg {x : ℕ → Bool} {σ : List Bool} {m : ℕ} (h : σ.length ≤ m) :
    x ∈ cyl σ ↔ σ <+: beg x m := by
  have hp : beg x σ.length <+: beg x m := by
    rw [← start_places]; exact start_prefix _ h
  exact ⟨fun hx => hx ▸ hp, fun hx =>
    ((List.prefix_of_prefix_length_le hp hx (by simp)).eq_of_length (by simp) : _)⟩

lemma measure_list (l : List (List Bool)) :
    μ {x | ∃ σ ∈ l, x ∈ cyl σ} = (above l (top l)).length * 2⁻¹ ^ top l := by
  have hset : {x | ∃ σ ∈ l, x ∈ cyl σ} = ⋃ w ∈ (above l (top l)).toFinset, cyl w := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_toFinset, exists_prop, above,
      List.mem_filter, decide_eq_true_eq, mem_words]
    constructor
    · rintro ⟨σ, hσ, hx⟩
      exact ⟨beg x (top l), ⟨by simp, σ, hσ, (prefix_beg (length_le_top hσ)).1 hx⟩, by simp [cyl]⟩
    · rintro ⟨w, ⟨hw, σ, hσ, hp⟩, hx⟩
      refine ⟨σ, hσ, (prefix_beg (length_le_top hσ)).2 ?_⟩
      rw [← hw, show beg x w.length = w from hx]; exact hp
  have hlen {w : List Bool} (hw : w ∈ (above l (top l)).toFinset) : w.length = top l :=
    mem_words.1 (List.mem_filter.1 (List.mem_toFinset.1 hw)).1
  rw [hset, measure_biUnion_finset ?_ fun w _ => measurableSet_cyl w,
    Finset.sum_congr rfl fun w hw => by rw [measure_cyl, hlen hw], Finset.sum_const,
    List.toFinset_card_of_nodup (l := above l (top l)) ((nodup_words _).filter _), nsmul_eq_mul]
  intro v hv w hw hvw
  refine Set.disjoint_left.2 fun x hx hy => hvw ?_
  rw [← show beg x v.length = v from hx, ← show beg x w.length = w from hy, hlen hv, hlen hw]

lemma small_iff {n : ℕ} {l : List (List Bool)} :
    Small n l ↔ μ {x | ∃ σ ∈ l, x ∈ cyl σ} ≤ 2⁻¹ ^ n := by
  have h2 (k : ℕ) : (2 : ℝ≥0∞) ^ k ≠ 0 := by simp
  have ht (k : ℕ) : (2 : ℝ≥0∞) ^ k ≠ ∞ := by simp
  rw [measure_list, ← ENNReal.inv_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
    ENNReal.div_le_iff (h2 _) (ht _), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (h2 _)) (.inl (ht _)), Small]
  exact_mod_cast Iff.rfl

lemma primrec_prefix : PrimrecRel fun σ w : List Bool => σ <+: w :=
  (Primrec.eq.comp .fst (Primrec.list_take.comp (Primrec.list_length.comp .fst) .snd)).of_eq
    fun _ => List.prefix_iff_eq_take.symm

lemma primrec_small : PrimrecRel Small := by
  have ht : Primrec fun q : ℕ × List (List Bool) => top q.2 :=
    Primrec.list_length.comp (Primrec.list_flatten.comp .snd)
  have hR : PrimrecRel fun (w : List Bool) (l : List (List Bool)) => ∃ σ ∈ l, σ <+: w :=
    primrec_prefix.exists_mem_list.swap
  have ha : Primrec fun q : ℕ × List (List Bool) => (above q.2 (top q.2)).length :=
    Primrec.list_length.comp (hR.listFilter.comp (primrec_words.comp ht) .snd)
  have hpow : Primrec fun k : ℕ => 2 ^ k :=
    (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp Primrec.snd (.const 2)).to₂).of_eq fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, ← ih]
  exact Primrec.nat_le.comp (Primrec.nat_mul.comp ha (hpow.comp .fst)) (hpow.comp ht)

/-! ### Step 1: the list -/

/-- The pair `(n, σ)` with the number `m`. -/
def pairAt (m : ℕ) : ℕ × List Bool := (decode m).getD (0, [])

/-- The `σ` with `(n, σ)` in the list. -/
def slice (L : List (ℕ × List Bool)) (n : ℕ) : List (List Bool) :=
  (L.filter fun p => p.1 = n).map Prod.snd

lemma mem_slice {L : List (ℕ × List Bool)} {n : ℕ} {σ : List Bool} :
    σ ∈ slice L n ↔ (n, σ) ∈ L := by simp [slice]

/-- The step `t = ⟨m, k⟩`: if the `e`-th program stops on `m` within `k` steps, the pair with the number
`m` is listed. It is accepted if the measure of the union of the `[σ]` accepted so far for this `n`
remains at most `2^{-n}`. -/
def accept (e t : ℕ) (L : List (ℕ × List Bool)) : List (ℕ × List Bool) :=
  if (phiFin e (start ∅ t.unpair.2) t.unpair.1).isSome = true ∧
      Small (pairAt t.unpair.1).1 ((pairAt t.unpair.1).2 :: slice L (pairAt t.unpair.1).1)
  then pairAt t.unpair.1 :: L else L

/-- The pairs accepted in the first `t` steps. -/
def accepted (e t : ℕ) : List (ℕ × List Bool) := t.rec [] (accept e)

lemma accepted_succ (e t : ℕ) : accepted e (t + 1) = accept e t (accepted e t) := rfl

lemma primrec_accepted : Primrec₂ accepted := by
  have ht : Primrec fun q : ℕ × ℕ × List (ℕ × List Bool) => q.2.1.unpair :=
    Primrec.unpair.comp (Primrec.fst.comp .snd)
  have hrun : Primrec fun q : ℕ × ℕ × List (ℕ × List Bool) =>
      (phiFin q.1 (start ∅ q.2.1.unpair.2) q.2.1.unpair.1).isSome :=
    primrec_stops.comp ((Primrec.fst.pair (Primrec.fst.comp ht)).pair (Primrec.snd.comp ht))
  have hp : Primrec fun q : ℕ × ℕ × List (ℕ × List Bool) => pairAt q.2.1.unpair.1 :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp ht)) (.const _)
  have hslice : Primrec₂ slice := Primrec.list_map
    ((PrimrecRel.listFilter (R := fun (p : ℕ × List Bool) (n : ℕ) => p.1 = n)
      (Primrec.eq.comp (Primrec.fst.comp .fst) .snd)).comp .fst .snd) (Primrec.snd.comp .snd).to₂
  have hs := primrec_small.comp (Primrec.fst.comp hp) (Primrec.list_cons.comp (Primrec.snd.comp hp)
    (hslice.comp (Primrec.snd.comp .snd) (Primrec.fst.comp hp)))
  have h : Primrec₂ fun (e : ℕ) (q : ℕ × List (ℕ × List Bool)) => accept e q.1 q.2 :=
    Primrec.ite ((Primrec.eq.comp hrun (.const true)).and hs)
      (Primrec.list_cons.comp hp (Primrec.snd.comp .snd)) (Primrec.snd.comp .snd)
  exact Primrec.nat_rec (.const []) h

lemma mem_accepted_mono {e s t : ℕ} (h : s ≤ t) {p : ℕ × List Bool} (hp : p ∈ accepted e s) :
    p ∈ accepted e t := by
  induction h with
  | refl => exact hp
  | step _ ih =>
    rw [accepted_succ, accept]
    split_ifs
    exacts [List.mem_cons_of_mem _ ih, ih]

/-- The pairs `(n, σ)` accepted for the program `e`. -/
def listed (e : ℕ) : Set (ℕ × List Bool) := {p | ∃ t, p ∈ accepted e t}

/-- The accepted pairs form a test. -/
lemma measure_listed (e n : ℕ) : μ (union (listed e) n) ≤ 2⁻¹ ^ n := by
  have hset : union (listed e) n = ⋃ t, {x | ∃ σ ∈ slice (accepted e t) n, x ∈ cyl σ} := by
    ext x
    simp only [union, listed, Set.mem_iUnion, Set.mem_ofPred_eq, mem_slice]
    exact ⟨fun ⟨σ, ⟨t, h⟩, hx⟩ => ⟨t, σ, h, hx⟩, fun ⟨t, σ, h, hx⟩ => ⟨σ, ⟨t, h⟩, hx⟩⟩
  have hmono : Monotone fun t => {x | ∃ σ ∈ slice (accepted e t) n, x ∈ cyl σ} :=
    fun s t hst x ⟨σ, hσ, hx⟩ => ⟨σ, mem_slice.2 (mem_accepted_mono hst (mem_slice.1 hσ)), hx⟩
  rw [hset, hmono.measure_iUnion]
  refine iSup_le fun t => ?_
  induction t with
  | zero => simp [accepted, slice]
  | succ t ih =>
    rw [accepted_succ, accept]
    split_ifs with h
    · by_cases hn : (pairAt t.unpair.1).1 = n
      · have := small_iff.1 h.2
        rw [hn] at this
        simpa [slice, hn] using this
      · simpa [slice, hn] using ih
    · exact ih

/-- If the `e`-th set gives a test, all pairs are accepted. -/
lemma exists_listed {W : Set (ℕ × List Bool)} (hW : REPred (· ∈ W))
    (hm : ∀ n ≥ 1, μ (union W n) ≤ 2⁻¹ ^ n) : ∃ e, ∀ n ≥ 1, union (listed e) n = union W n := by
  have hp : Computable pairAt :=
    (Primrec.option_getD.comp Primrec.decode (.const _)).to_comp
  have hre : REPred (· ∈ {m | pairAt m ∈ W}) := Partrec.comp hW hp
  obtain ⟨e, he⟩ := listable_empty_iff.2 hre
  have hsub (t : ℕ) : ∀ p ∈ accepted e t, p ∈ W := by
    induction t with
    | zero => simp [accepted]
    | succ t ih =>
      rw [accepted_succ, accept]
      split_ifs with h
      · rintro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact (he _).2 (dom_phi_iff.2 ⟨_, h.1⟩)
        · exact ih p hp
      · exact ih
  refine ⟨e, fun n hn => Set.ext fun x => ⟨fun ⟨σ, ⟨t, ht⟩, hx⟩ => ⟨σ, hsub t _ ht, hx⟩, ?_⟩⟩
  rintro ⟨σ, hσ, hx⟩
  have hdec : pairAt (encode (n, σ)) = (n, σ) := by simp [pairAt]
  obtain ⟨k, hk⟩ := dom_phi_iff.1 ((he (encode (n, σ))).1 (by rw [Set.mem_ofPred_eq, hdec]; exact hσ))
  refine ⟨σ, ⟨Nat.pair (encode (n, σ)) k + 1, ?_⟩, hx⟩
  rw [accepted_succ, accept, ite_eq_left]
  · rw [Nat.unpair_pair, hdec]; exact List.mem_cons_self
  · rw [Nat.unpair_pair, hdec]
    refine ⟨hk, small_iff.2 ((measure_mono ?_).trans (hm n hn))⟩
    rintro y ⟨τ, hτ, hy⟩
    refine ⟨τ, ?_, hy⟩
    rcases List.mem_cons.1 hτ with rfl | hτ
    exacts [hσ, hsub _ _ (mem_slice.1 hτ)]

lemma decidable_accepted :
    ComputablePred fun q : (ℕ × ℕ × List Bool) × ℕ => q.1.2 ∈ accepted q.1.1 q.2 := by
  have h : PrimrecRel fun (L : List (ℕ × List Bool)) (a : ℕ × List Bool) => a ∈ L :=
    (PrimrecRel.exists_mem_list (R := fun a b : ℕ × List Bool => a = b) Primrec.eq).of_eq
      fun L a => by simp
  exact (h.comp (primrec_accepted.comp (Primrec.fst.comp .fst) .snd)
    (Primrec.snd.comp .fst)).computablePred

/-- Step 1. There is a listable set of triples `(e, n, σ)` such that for each `e` the sets
`V_n^e = ⋃ [σ]` form a test and each test is one of them. -/
theorem all_tests : REPred (fun p : ℕ × ℕ × List Bool => p.2 ∈ listed p.1) ∧
    (∀ e, IsTest (union (listed e))) ∧ ∀ V, IsTest V → ∃ e, ∀ n ≥ 1, V n = union (listed e) n := by
  have hre : REPred (fun p : ℕ × ℕ × List Bool => p.2 ∈ listed p.1) :=
    decidable_accepted.rePred_exists (p := fun (p : ℕ × ℕ × List Bool) t => p.2 ∈ accepted p.1 t)
  refine ⟨hre, fun e => ⟨listed e, Partrec.comp hre ((Primrec.const e).pair .id).to_comp,
    fun n _ => ⟨rfl, measure_listed e n⟩⟩, ?_⟩
  rintro V ⟨W, hW, hV⟩
  obtain ⟨e, he⟩ := exists_listed hW fun n hn => (hV n hn).1 ▸ (hV n hn).2
  exact ⟨e, fun n hn => by rw [he n hn, (hV n hn).1]⟩

end Arche.Lessons.Degrees.Tests
