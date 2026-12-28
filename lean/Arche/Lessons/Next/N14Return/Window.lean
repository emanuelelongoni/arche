import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic
import Arche.Lessons.Next.N14Return.Words

/-!
The return time, the first return map of a set of finite measure, and the proof that this map
preserves the measure although the whole space may be infinite.
-/

open MeasureTheory Set
open scoped ENNReal Function

noncomputable section
namespace Arche.Lessons.Next.N14Return.Window

variable {X : Type*}

/-- The return time `r_A(x)` of `Words`: the least `n ≥ 1` with `T^n(x) ∈ A`, or `∞`. -/
abbrev r (T : X → X) (A : Set X) (x : X) : ℕ∞ := Words.retTime T A x

variable {T : X → X} {A : Set X}

lemma r_eq {x : X} {n : ℕ} (hn : 1 ≤ n) :
    r T A x = n ↔ T^[n] x ∈ A ∧ ∀ i, 1 ≤ i → i < n → T^[i] x ∉ A :=
  Words.retTime_eq_coe.trans (and_iff_right hn)

lemma r_top {x : X} : r T A x = ⊤ ↔ ∀ n, 1 ≤ n → T^[n] x ∉ A := Words.retTime_eq_top

lemma r_fin {x : X} (h : r T A x ≠ ⊤) :
    ∃ n : ℕ, 1 ≤ n ∧ r T A x = n ∧ T^[n] x ∈ A := by
  obtain ⟨n, e⟩ := ENat.ne_top_iff_exists.1 h
  obtain ⟨hn, m, _⟩ := Words.retTime_eq_coe.1 e.symm
  exact ⟨n, hn, e.symm, m⟩

/-- `T^{r_A(x)}(x)`, and `x` itself where `r_A(x) = ∞`. -/
def jump (T : X → X) (A : Set X) (x : X) : X := T^[(r T A x).toNat] x

lemma jump_top {x : X} (h : r T A x = ⊤) : jump T A x = x := by simp [jump, h]

lemma jump_eq {x : X} {n : ℕ} (h : r T A x = n) : jump T A x = T^[n] x := by simp [jump, h]

lemma jump_mem {x : X} (hx : x ∈ A) : jump T A x ∈ A := by
  by_cases h : r T A x = ⊤
  · rwa [jump_top h]
  · obtain ⟨n, _, e, m⟩ := r_fin h
    rwa [jump_eq e]

/-- The first return map `S : A → A`. -/
def S (T : X → X) (A : Set X) (x : A) : A := ⟨jump T A x, jump_mem x.2⟩

/-- As long as the return times are finite, `S^j(x)` is a later point `T^t(x)`, with `t ≥ j`. -/
lemma walk (x : A) (j : ℕ) (h : ∀ i, r T A (((S T A)^[i] x : A) : X) ≠ ⊤) :
    ∃ t ≥ j, (((S T A)^[j] x : A) : X) = T^[t] x := by
  induction j with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ j ih =>
    obtain ⟨t, ht, e⟩ := ih
    obtain ⟨n, hn, q, _⟩ := r_fin (h j)
    refine ⟨n + t, by omega, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_add_apply, ← e]
    exact jump_eq q

/-- `E_n`: the points of `A` whose first return is at the time `n` and lies in `E`. -/
def En (T : X → X) (A E : Set X) (n : ℕ) : Set X := {x | x ∈ A ∧ r T A x = n ∧ T^[n] x ∈ E}

/-- `D_n`: the points outside `A` at the times `0, …, n-1` that are in `E` at the time `n`. -/
def D (T : X → X) (A E : Set X) (n : ℕ) : Set X := {x | (∀ i < n, T^[i] x ∉ A) ∧ T^[n] x ∈ E}

/-- The points of `A` with a finite return time that `S` sends into `E`. -/
def P (T : X → X) (A E : Set X) : Set X := {x | x ∈ A ∧ r T A x ≠ ⊤ ∧ jump T A x ∈ E}

/-- One step earlier: `T⁻¹(D_n)` consists of `E_{n+1}` (inside `A`) and `D_{n+1}` (outside). -/
lemma pre {E : Set X} (hE : E ⊆ A) (n : ℕ) :
    T ⁻¹' D T A E n = En T A E (n + 1) ∪ D T A E (n + 1) := by
  ext x
  have q : x ∈ T ⁻¹' D T A E n ↔ (∀ i < n, T^[i + 1] x ∉ A) ∧ T^[n + 1] x ∈ E := Iff.rfl
  rw [q]
  constructor
  · rintro ⟨out, e⟩
    by_cases hx : x ∈ A
    · refine Or.inl ⟨hx, (r_eq (by omega)).2 ⟨hE e, fun i hi l => ?_⟩, e⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact out i (by omega)
    · refine Or.inr ⟨fun i hi => ?_, e⟩
      cases i with
      | zero => exact hx
      | succ i => exact out i (by omega)
  · rintro (⟨_, e, m⟩ | ⟨out, m⟩)
    · exact ⟨fun i hi => ((r_eq (by omega)).1 e).2 (i + 1) (by omega) (by omega), m⟩
    · exact ⟨fun i hi => out (i + 1) (by omega), m⟩

/-- The points that `S` sends into `E` form the union `E_1 ∪ E_2 ∪ ⋯`. -/
lemma P_eq (E : Set X) : P T A E = ⋃ n, En T A E (n + 1) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨hx, f, e⟩
    obtain ⟨n, hn, q, _⟩ := r_fin f
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨n, hx, q, by rwa [jump_eq q] at e⟩
  · rintro ⟨n, hx, q, e⟩
    exact ⟨hx, by rw [q]; exact ENat.natCast_ne_top _, by rwa [jump_eq q]⟩

lemma En_disjoint (E : Set X) : Pairwise (Disjoint on fun n => En T A E (n + 1)) := by
  intro i j ne
  refine disjoint_left.2 fun x hi hj => ne ?_
  have := Nat.cast_injective (hi.2.1.symm.trans hj.2.1)
  omega

variable [MeasurableSpace X] {μ : Measure X}

lemma D_meas (hT : Measurable T) (hA : MeasurableSet A) {E : Set X} (mE : MeasurableSet E)
    (n : ℕ) : MeasurableSet (D T A E n) := by
  have e : D T A E n = (⋂ i, ⋂ (_ : i < n), (T^[i] ⁻¹' A)ᶜ) ∩ T^[n] ⁻¹' E := by
    ext x; simp [D]
  rw [e]
  exact (MeasurableSet.iInter fun i => .iInter fun _ => ((hT.iterate i) hA).compl).inter
    ((hT.iterate n) mE)

omit [MeasurableSpace X] in
lemma En_eq {E : Set X} (hE : E ⊆ A) (n : ℕ) :
    En T A E (n + 1) = A ∩ T ⁻¹' D T A E n := by
  rw [pre hE, inter_union_distrib_left]
  have a : A ∩ En T A E (n + 1) = En T A E (n + 1) := inter_eq_right.2 fun _ h => h.1
  have b : A ∩ D T A E (n + 1) = ∅ :=
    eq_empty_of_forall_notMem fun x h => h.2.1 0 (by omega) h.1
  rw [a, b, union_empty]

lemma En_meas (hT : Measurable T) (hA : MeasurableSet A) {E : Set X} (mE : MeasurableSet E)
    (hE : E ⊆ A) (n : ℕ) : MeasurableSet (En T A E (n + 1)) := by
  rw [En_eq hE]
  exact hA.inter (hT (D_meas hT hA mE n))

/-- `μ(D_n) = μ(E_{n+1}) + μ(D_{n+1})`. -/
lemma split (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) {E : Set X}
    (mE : MeasurableSet E) (hE : E ⊆ A) (n : ℕ) :
    μ (D T A E n) = μ (En T A E (n + 1)) + μ (D T A E (n + 1)) := by
  rw [← h.measure_preimage (D_meas h.measurable hA mE n).nullMeasurableSet, pre hE]
  exact measure_union (disjoint_left.2 fun x a b => b.1 0 (by omega) a.1)
    (D_meas h.measurable hA mE _)

/-- The equations added up: `μ(E) = μ(E_1) + ⋯ + μ(E_n) + μ(D_n)`. -/
lemma added (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) {E : Set X}
    (mE : MeasurableSet E) (hE : E ⊆ A) (n : ℕ) :
    μ E = ∑ i ∈ Finset.range n, μ (En T A E (i + 1)) + μ (D T A E n) := by
  induction n with
  | zero => simp [D]
  | succ n ih => rw [ih, split h hA mE hE, Finset.sum_range_succ, add_assoc]

lemma P_meas (hT : Measurable T) (hA : MeasurableSet A) {E : Set X} (mE : MeasurableSet E)
    (hE : E ⊆ A) : MeasurableSet (P T A E) := by
  rw [P_eq]
  exact .iUnion fun n => En_meas hT hA mE hE n

/-- Step 1: preimages under the first return map are not larger. -/
lemma smaller (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) {E : Set X}
    (mE : MeasurableSet E) (hE : E ⊆ A) : μ (P T A E) ≤ μ E := by
  rw [P_eq, measure_iUnion (En_disjoint E) (fun n => En_meas h.measurable hA mE hE n)]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [added h hA mE hE n]
  exact le_self_add

/-- Step 2: they are not smaller either, since the inequalities for `E` and `A \ E` add up to
an equation between finite numbers. -/
lemma equal (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) (fin : μ A ≠ ∞)
    (ret : ∀ᵐ x ∂μ, x ∈ A → r T A x ≠ ⊤) {E : Set X}
    (mE : MeasurableSet E) (hE : E ⊆ A) : μ (P T A E) = μ E := by
  have one := smaller h hA mE hE
  have two := smaller h hA (hA.diff mE) (sdiff_subset (s := A) (t := E))
  have left : μ A = μ (P T A E) + μ (P T A (A \ E)) := by
    rw [← measure_union (disjoint_left.2 fun x (a : x ∈ P T A E) (b : x ∈ P T A (A \ E)) => b.2.2.2 a.2.2)
      (P_meas h.measurable hA (hA.diff mE) sdiff_subset)]
    refine measure_congr ?_
    filter_upwards [ret] with x hx
    refine ⟨fun a => ?_, fun a => a.elim (·.1) (·.1)⟩
    by_cases e : jump T A x ∈ E
    · exact Or.inl ⟨a, hx a, e⟩
    · exact Or.inr ⟨a, hx a, jump_mem a, e⟩
  have right : μ A = μ E + μ (A \ E) := by
    rw [← measure_union disjoint_sdiff_right (hA.diff mE), union_sdiff_cancel hE]
  refine le_antisymm one ?_
  have f : μ (A \ E) ≠ ∞ := ne_top_of_le_ne_top fin (measure_mono sdiff_subset)
  refine (ENNReal.add_le_add_iff_right f).1 ?_
  rw [← right, left]
  exact add_le_add le_rfl two

/-- Step 2, part (a), on the space `A` with the measure `μ`. -/
lemma preserves (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) (fin : μ A ≠ ∞)
    (ret : ∀ᵐ x ∂μ, x ∈ A → r T A x ≠ ⊤) :
    MeasurePreserving (S T A) (μ.comap (↑)) (μ.comap (↑)) := by
  have emb := MeasurableEmbedding.subtypeVal hA
  have never : MeasurableSet {x | r T A x = ⊤} := by
    have e : {x | r T A x = ⊤} = ⋂ n, ⋂ (_ : 1 ≤ n), (T^[n] ⁻¹' A)ᶜ := by
      ext x; simp [r_top]
    rw [e]
    exact .iInter fun n => .iInter fun _ => ((h.measurable.iterate n) hA).compl
  have im (F : Set A) : ((↑) '' (S T A ⁻¹' F) : Set X) =
      P T A ((↑) '' F) ∪ ({x | r T A x = ⊤} ∩ (↑) '' F) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have j : jump T A y ∈ ((↑) '' F : Set X) := ⟨_, hy, rfl⟩
      by_cases t : r T A y = ⊤
      · exact Or.inr ⟨t, by rwa [jump_top t] at j⟩
      · exact Or.inl ⟨y.2, t, j⟩
    · have back (hx : x ∈ A) (j : jump T A x ∈ ((↑) '' F : Set X)) :
          x ∈ ((↑) '' (S T A ⁻¹' F) : Set X) := by
        obtain ⟨z, hz, e⟩ := j
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        have : S T A ⟨x, hx⟩ = z := Subtype.ext e.symm
        rwa [mem_preimage, this]
      rintro (⟨hx, _, j⟩ | ⟨t, j⟩)
      · exact back hx j
      · refine back ?_ (by rwa [jump_top t])
        obtain ⟨z, _, rfl⟩ := j
        exact z.2
  have sub (F : Set A) : ((↑) '' F : Set X) ⊆ A := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have meas : Measurable (S T A) := fun F hF => by
    have mF := emb.measurableSet_image.2 hF
    rw [← emb.measurableSet_image, im]
    exact (P_meas h.measurable hA mF (sub F)).union (never.inter mF)
  refine ⟨meas, Measure.ext fun F hF => ?_⟩
  have mF := emb.measurableSet_image.2 hF
  rw [Measure.map_apply meas hF, emb.comap_apply, emb.comap_apply, im,
    ← equal h hA fin ret mF (sub F)]
  refine measure_congr ?_
  filter_upwards [ret] with x hx
  exact ⟨fun a => a.elim id fun b => absurd b.1 (hx (sub F b.2)), Or.inl⟩

/-- Almost every point keeps finite return times along its whole `S`-orbit. -/
lemma always (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) (fin : μ A ≠ ∞)
    (ret : ∀ᵐ x ∂μ, x ∈ A → r T A x ≠ ⊤) :
    ∀ᵐ x : A ∂(μ.comap (↑)), ∀ i, r T A (((S T A)^[i] x : A) : X) ≠ ⊤ := by
  have base : ∀ᵐ x : A ∂(μ.comap (↑)), r T A x ≠ ⊤ :=
    (ae_restrict_iff_subtype hA).1 ((ae_restrict_iff' hA).2 ret)
  exact ae_all_iff.2 fun i =>
    ((preserves h hA fin ret).iterate i).quasiMeasurePreserving.ae base

/-- ana.recurrence.window.proof. Let `T` preserve `μ`, where `μ(X) = ∞` is allowed, let `A` have
finite measure and let `r_A` be finite almost everywhere on `A`. (a) The first return map
`S : A → A` preserves `μ` on `A`. (b) Almost every point of `A` returns infinitely often. -/
theorem window (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) (fin : μ A < ∞)
    (ret : ∀ᵐ x ∂μ, x ∈ A → r T A x ≠ ⊤) :
    MeasurePreserving (S T A) (μ.comap (↑)) (μ.comap (↑)) ∧
    ∀ᵐ x ∂μ, x ∈ A → ∀ n : ℕ, ∃ k > n, T^[k] x ∈ A := by
  refine ⟨preserves h hA fin.ne ret, ?_⟩
  refine (ae_restrict_iff' hA).1 ((ae_restrict_iff_subtype hA).2 ?_)
  filter_upwards [always h hA fin.ne ret] with x hx n
  obtain ⟨t, ht, e⟩ := walk x (n + 1) hx
  exact ⟨t, by omega, e ▸ ((S T A)^[n + 1] x).2⟩

end Arche.Lessons.Next.N14Return.Window
