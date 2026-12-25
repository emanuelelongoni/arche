import Arche.Developments.SameSpace.Claim1
import Arche.Lessons.First.W4Topology.GluedCircle
import Arche.Lessons.First.W4Topology.RecogniseQuotients

set_option autoImplicit false

namespace Arche.Developments.SuperfluousPoint.Claim3

/-!
Certificate for the claim `m3` of `dev.top.built.quotient-map.the-superfluous-point`, stated in the
section "Is it really the circle?" and its pause.

`Setoid.ker f` is the relation `f x = f x'`. `GluedCircle.e t` is the point `(cos 2πt, sin 2πt)` of
the circle `S1`, `ends` is the smallest equivalence relation on `[0, 1]` for which the two ends are
equivalent, and `shifts` is the relation "`t - t'` is an integer" on the line.
-/

open Set Function Topology
open Arche.Lessons.First.W4Topology
open Arche.Lessons.First.W4Topology.GluedCircle (I S1 e e₀ ends shifts)

/-- A quotient map takes open sets behind to open sets, in the words of the text. -/
theorem isQuot_iff {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {f : X → Z}
    (hf : Continuous f) (hs : Surjective f) :
    Quotients.IsQuot f ↔ ∀ V : Set Z, IsOpen (f ⁻¹' V) → IsOpen V :=
  ⟨fun h V => (h.2 V).2, fun h => ⟨hs, fun V => ⟨fun hV => hV.preimage hf, h V⟩⟩⟩

/-- The sets `[0, 1 - 1/n)` of the pause, as sets of the space `[0, 1)`. -/
def upTo (n : ℕ) : Set (Ico (0 : ℝ) 1) := {t | (t : ℝ) < 1 - 1 / n}

theorem isOpen_upTo (n : ℕ) : IsOpen (upTo n) :=
  isOpen_lt continuous_subtypeVal continuous_const

theorem upTo_cover (t : Ico (0 : ℝ) 1) : ∃ n, 2 ≤ n ∧ t ∈ upTo n := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 t.2.2)
  have h : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  exact ⟨n + 2, by omega, show (t : ℝ) < 1 - 1 / ((n + 2 : ℕ) : ℝ) by linarith⟩

/-- Finitely many of them do not reach far enough: with `N` above all the numbers `n`, the point
`1 - 1/N` is in none. -/
theorem upTo_finite (F : Finset ℕ) (hF : ∀ n ∈ F, 2 ≤ n) :
    ∃ t : Ico (0 : ℝ) 1, ∀ n ∈ F, t ∉ upTo n := by
  have hN : (1 : ℝ) ≤ ((F.sup id + 1 : ℕ) : ℝ) := by
    push_cast; linarith [(F.sup id).cast_nonneg (α := ℝ)]
  have h1 : (1 : ℝ) / ((F.sup id + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hN
  refine ⟨⟨1 - 1 / ((F.sup id + 1 : ℕ) : ℝ), by linarith, sub_lt_self _ (by positivity)⟩,
    fun n hn h => ?_⟩
  have h' : 1 - 1 / ((F.sup id + 1 : ℕ) : ℝ) < 1 - 1 / (n : ℝ) := h
  have h2 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by linarith [hF n hn])
  have h3 : (n : ℝ) ≤ ((F.sup id + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.le_sup (f := id) hn).trans (Nat.le_succ _)
  linarith [one_div_le_one_div_of_le h2 h3]

theorem not_compact : ¬ CompactSpace (Ico (0 : ℝ) 1) := by
  intro h
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun n : {n : ℕ // 2 ≤ n} => upTo n)
    (fun n => isOpen_upTo n) fun t _ => by
      obtain ⟨n, hn, ht⟩ := upTo_cover t
      exact mem_iUnion.2 ⟨⟨n, hn⟩, ht⟩
  obtain ⟨t, ht⟩ := upTo_finite (F.image Subtype.val) (by
    intro n hn
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact m.2)
  obtain ⟨n, hn, h⟩ := mem_iUnion₂.1 (hF (mem_univ t))
  exact ht n (Finset.mem_image_of_mem _ hn) h

/-- `m3`. -/
theorem certificate :
    -- how to recognise a glued space
    (∀ (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] (f : X → Z),
      Continuous f → Surjective f →
        (∃ g : Quotient (Setoid.ker f) → Z, (∀ x, g (Quotient.mk _ x) = f x) ∧
          Continuous g ∧ Bijective g ∧
          ((∃ h : Quotient (Setoid.ker f) ≃ₜ Z, ⇑h = g) ↔
            ∀ V : Set Z, IsOpen (f ⁻¹' V) → IsOpen V)) ∧
        (CompactSpace X → T2Space Z → ∀ V : Set Z, IsOpen (f ⁻¹' V) → IsOpen V)) ∧
    -- the interval with its ends glued is the circle
    (Continuous e₀ ∧ Surjective e₀ ∧
      (∀ t : I, (e₀ t : ℝ × ℝ) = (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) ∧
      (∀ t t' : I, t ≠ t' → (e₀ t = e₀ t' ↔ ({t, t'} : Set I) = {0, 1})) ∧
      ∃ h : Quotient ends ≃ₜ S1, ∀ t : I, h (Quotient.mk ends t) = e₀ t) ∧
    -- the line modulo the integers is the circle
    ((∀ t : ℝ, (e t : ℝ × ℝ) = (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) ∧
      ∃ h : Quotient shifts ≃ₜ S1, ∀ t : ℝ, h (Quotient.mk shifts t) = e t) ∧
    -- `[0, 1)` is not compact
    (¬ CompactSpace (Ico (0 : ℝ) 1) ∧
      (∀ n : ℕ, 2 ≤ n → IsOpen {t : Ico (0 : ℝ) 1 | (t : ℝ) < 1 - 1 / n}) ∧
      (⋃ n : {n : ℕ // 2 ≤ n}, {t : Ico (0 : ℝ) 1 | (t : ℝ) < 1 - 1 / (n : ℕ)}) = univ ∧
      ∀ F : Finset ℕ, (∀ n ∈ F, 2 ≤ n) →
        (⋃ n ∈ F, {t : Ico (0 : ℝ) 1 | (t : ℝ) < 1 - 1 / n}) ≠ univ) ∧
    -- the ladder of moments above a point of the circle
    (∀ t t' : ℝ, e t = e t' → ∃! n : ℤ, t + n = t') := by
  obtain ⟨-, ⟨-, hends, hI⟩, ⟨-, hL⟩, -, -⟩ := GluedCircle.circle
  refine ⟨fun X Z _ _ f hf hs => ⟨?_, fun hX hZ => ?_⟩,
    ⟨GluedCircle.continuous_e₀, GluedCircle.surjective_e₀, fun _ => rfl,
      fun t t' hne => ⟨hends t t' hne, fun h => ?_⟩, hI⟩, ⟨fun _ => rfl, hL⟩,
    ⟨not_compact, fun n _ => isOpen_upTo n, ?_, fun F hF h => ?_⟩, fun t t' h => ?_⟩
  · obtain ⟨g, h1, h2, h3, h4⟩ := (RecogniseQuotients.recognise X Z f hf hs).1
    exact ⟨g, h1, h2, h3, (SameSpace.Claim1.isHomeo_iff g).symm.trans (h4.trans (isQuot_iff hf hs))⟩
  · exact (isQuot_iff hf hs).1 ((RecogniseQuotients.recognise X Z f hf hs).2 hX hZ).1
  · rw [GluedCircle.e₀_eq_iff]
    exact Or.inr (Set.pair_eq_pair_iff.1 h)
  · refine eq_univ_of_forall fun t => ?_
    obtain ⟨n, hn, ht⟩ := upTo_cover t
    exact mem_iUnion.2 ⟨⟨n, hn⟩, ht⟩
  · obtain ⟨t, ht⟩ := upTo_finite F hF
    obtain ⟨n, hn, h⟩ := mem_iUnion₂.1 (h ▸ mem_univ t)
    exact ht n hn h
  · obtain ⟨n, hn⟩ := (GluedCircle.e_eq_iff t' t).1 h.symm
    refine ⟨n, by simp only [← hn]; ring, fun m hm => ?_⟩
    have : (m : ℝ) = n := by linarith
    exact_mod_cast this

end Arche.Developments.SuperfluousPoint.Claim3
