import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Rational

namespace Arche.Lessons.Astra.NtDedekindZetaNumbers2.Density
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Shared
open NumberField Module Polynomial Ideal IsDedekindDomain
open scoped Classical IntermediateField
open Arche.Lessons Frobenius DedekindZeta
open NumberField.Ideal NumberField.RingOfIntegers
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Rational

variable {A : ℕ → Prop}

/-- Reindex the Dirichlet series itself, retaining the exact prime set. -/
def places (A : ℕ → Prop) : Set Place := {P | A (Rational.norm P)}

def index (A : ℕ → Prop) : {p : ℕ // p.Prime ∧ A p} ≃ places A where
  toFun p := ⟨placeAt p.1 p.2.1,by
    change A (Rational.norm (placeAt p.1 p.2.1))
    rw [over_norm]; exact p.2.2⟩
  invFun P := ⟨Rational.norm P.1,(number P.1).1,P.2⟩
  left_inv p := Subtype.ext (over_norm _ p.2.1)
  right_inv P := Subtype.ext (inj (over_norm _ (number P.1).1))

lemma reindex (s : ℝ) :
    (∑' p : {p : ℕ // p.Prime ∧ A p}, ((p.1:ℕ) : ℝ)^(-s)) =
      Primes.primeSum (places A) s := by
  unfold Primes.primeSum
  rw [← (index A).tsum_eq]
  apply tsum_congr
  intro p
  change _ = (Rational.norm (placeAt p.1 p.2.1) : ℝ)^(-s)
  rw [over_norm]

lemma same {S T F : Set Place} (h : F.Finite)
    (e : ∀ P ∉ F, P ∈ S ↔ P ∈ T) {δ : ℝ} (t : Primes.IsLogSum T δ) :
    Primes.IsLogSum S δ := by
  obtain ⟨C,c⟩ := t
  refine ⟨C+F.ncard,fun s u v => ?_⟩
  have a := Split.primeSum_le_add (A := S) (T := T) (F := F)
    (fun P p => or_iff_not_imp_right.mpr fun w => (e P w).mp p) u
  have b := Split.primeSum_le_add (A := T) (T := S) (F := F)
    (fun P p => or_iff_not_imp_right.mpr fun w => (e P w).mpr p) u
  have l := Primes.primeSum_finite h (s := s) (by linarith)
  have k := c s u v
  rw [abs_le] at k ⊢
  constructor <;> linarith

theorem of_splitting (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    {T : Set ℕ} (h : T.Finite)
    (e : ∀ p : ℕ, p.Prime → p ∉ T → (A p ↔ splitsIn L p)) :
    density A (1 / (finrank ℚ L : ℝ)) := by
  have r : Primes.IsLogSum (places A) (1 / (finrank ℚ L : ℝ)) :=
    same (exceptional h) (fun P u =>
      (e _ (number P).1 u).trans (Rational.mem L P).symm) (Split.spl_isLogSum ℚ L)
  unfold density
  simp only [reindex]
  exact r.hasDensity
end
end Arche.Lessons.Astra.NtDedekindZetaNumbers2.Density
