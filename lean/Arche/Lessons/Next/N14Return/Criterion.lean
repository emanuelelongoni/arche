import Arche.Lessons.MeasureTheory.Recurrence
import Arche.Lessons.Next.N14Return.Window

/-!
Recurrence in a space of infinite measure: a set of finite measure that almost every point visits
is enough. The proof uses the windows `A_k = A ∪ T⁻¹(A) ∪ ⋯ ∪ T⁻ᵏ(A)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Arche.Lessons.Next.N14Return.Criterion

open Window (r r_top S walk)

variable {X : Type*} {T : X → X} {A : Set X}

/-- The window `A_k = A ∪ T⁻¹(A) ∪ ⋯ ∪ T⁻ᵏ(A)`. -/
def W (T : X → X) (A : Set X) (k : ℕ) : Set X := ⋃ i ∈ Finset.range (k + 1), T^[i] ⁻¹' A

lemma mem_W {k : ℕ} {x : X} : x ∈ W T A k ↔ ∃ i ≤ k, T^[i] x ∈ A := by
  simp [W]

variable [MeasurableSpace X] {μ : Measure X}

lemma W_meas (hT : Measurable T) (hA : MeasurableSet A) (k : ℕ) : MeasurableSet (W T A k) :=
  Finset.measurableSet_biUnion _ fun i _ => (hT.iterate i) hA

/-- `μ(A_k) ≤ (k+1) μ(A)`. -/
lemma W_le (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) (k : ℕ) :
    μ (W T A k) ≤ (k + 1) * μ A := by
  refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
  simp only [(h.iterate _).measure_preimage hA.nullMeasurableSet]
  simp

/-- Almost every orbit avoids a set of measure `0` at all times. -/
lemma avoid (h : MeasurePreserving T μ μ) {Z : Set X} (hZ : μ Z = 0) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, T^[n] x ∉ Z :=
  ae_all_iff.2 fun n => (h.iterate n).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 hZ)

/-- Step 1: almost every point visits `A` infinitely often. If the last visit were at the time `n`,
then `T^{n+1}(x)` would lie in the null set `Z` of the points that never visit `A`. -/
lemma often (h : MeasurePreserving T μ μ) (vis : ∀ᵐ x ∂μ, ∃ n : ℕ, T^[n] x ∈ A) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, ∃ m > n, T^[m] x ∈ A := by
  let Z := {x | ¬∃ n : ℕ, T^[n] x ∈ A}
  have hZ : μ Z = 0 := ae_iff.1 vis
  filter_upwards [avoid h hZ] with x hx n
  obtain ⟨m, hm⟩ : ∃ m : ℕ, T^[m] (T^[n + 1] x) ∈ A := not_not.1 (hx (n + 1))
  exact ⟨m + (n + 1), by omega, by rwa [Function.iterate_add_apply]⟩

/-- Step 2: the points of `B` that never return to `B` have measure `0`. -/
lemma never (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) (fin : μ A < ∞)
    (vis : ∀ᵐ x ∂μ, ∃ n : ℕ, T^[n] x ∈ A) {B : Set X} (hB : MeasurableSet B) :
    μ {x | x ∈ B ∧ ∀ m, 1 ≤ m → T^[m] x ∉ B} = 0 := by
  set N := {x | x ∈ B ∧ ∀ m, 1 ≤ m → T^[m] x ∉ B} with hN
  have mN : MeasurableSet N := by
    have e : N = B ∩ ⋂ m, ⋂ (_ : 1 ≤ m), (T^[m] ⁻¹' B)ᶜ := by ext x; simp [hN]
    rw [e]
    exact hB.inter (.iInter fun m => .iInter fun _ => ((h.measurable.iterate m) hB).compl)
  -- It is enough to look inside each window.
  have each (k : ℕ) : μ (N ∩ W T A k) = 0 := by
    have mW := W_meas h.measurable hA k
    have fW : μ (W T A k) < ∞ :=
      (W_le h hA k).trans_lt (ENNReal.mul_lt_top (by finiteness) fin)
    have ret : ∀ᵐ x ∂μ, x ∈ W T A k → r T (W T A k) x ≠ ⊤ := by
      filter_upwards [often h vis] with x hx _ top
      obtain ⟨m, hm, a⟩ := hx 0
      exact r_top.1 top m hm (mem_W.2 ⟨0, by omega, a⟩)
    -- The first return map of the window preserves a finite measure: Poincaré applies to it.
    have pres := (Window.window h mW fW ret).1
    have : IsFiniteMeasure (μ.comap ((↑) : W T A k → X)) := ⟨by
      rw [(MeasurableEmbedding.subtypeVal mW).comap_apply]
      exact (measure_mono (by rintro _ ⟨z, _, rfl⟩; exact z.2)).trans_lt fW⟩
    have poin := MeasureTheory.Recurrence.returns pres (measurable_subtypeVal mN)
    have bad : ∀ᵐ x : W T A k ∂(μ.comap (↑)), (x : X) ∉ N := by
      filter_upwards [poin, Window.always h mW fW.ne ret] with x hx f mem
      obtain ⟨j, hj, back⟩ := hx mem 0
      obtain ⟨t, ht, e⟩ := walk x j f
      have back : (((S T (W T A k))^[j] x : W T A k) : X) ∈ N := back
      rw [e] at back
      exact mem.2 t (by omega) back.1
    have := (ae_restrict_iff' mW).1 ((ae_restrict_iff_subtype mW (p := (· ∉ N))).2 bad)
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 this)
    exact fun f => f hx.2 hx.1
  -- The windows fill the space up to a null set.
  have cover : N ⊆ (⋃ k, N ∩ W T A k) ∪ {x | ¬∃ n : ℕ, T^[n] x ∈ A} := by
    intro x hx
    by_cases v : ∃ n : ℕ, T^[n] x ∈ A
    · obtain ⟨n, hn⟩ := v
      exact Or.inl (mem_iUnion.2 ⟨n, hx, mem_W.2 ⟨n, le_rfl, hn⟩⟩)
    · exact Or.inr v
  exact measure_mono_null cover (measure_union_null (measure_iUnion_null each) (ae_iff.1 vis))

/-- ana.recurrence.criterion.proof. Let `T` preserve `μ`, where `μ(X) = ∞` is allowed, and let `A`
have finite measure and be visited by almost every point. Then for every measurable `B` almost
every point of `B` returns to `B` infinitely often. -/
theorem criterion (h : MeasurePreserving T μ μ)
    (hyp : ∃ A : Set X, MeasurableSet A ∧ μ A < ∞ ∧ ∀ᵐ x ∂μ, ∃ n : ℕ, T^[n] x ∈ A) :
    ∀ B : Set X, MeasurableSet B → ∀ᵐ x ∂μ, x ∈ B → ∀ n : ℕ, ∃ k > n, T^[k] x ∈ B := by
  obtain ⟨A, hA, fin, vis⟩ := hyp
  intro B hB
  -- Step 3: a last visit at the time `n` puts `T^n(x)` into `N`.
  filter_upwards [avoid h (never h hA fin vis hB)] with x hx hxB n
  by_contra! no
  have bdd : ({k : ℕ | T^[k] x ∈ B}).Finite :=
    (finite_Iic n).subset fun k hk => le_of_not_gt fun l => no k l hk
  obtain ⟨k, hk, last⟩ := bdd.bddAbove.exists_isGreatest_of_nonempty ⟨0, hxB⟩
  refine hx k ⟨hk, fun m hm back => ?_⟩
  rw [← Function.iterate_add_apply] at back
  have : m + k ≤ k := last back
  omega

end Arche.Lessons.Next.N14Return.Criterion
