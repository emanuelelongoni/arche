import Mathlib
import Arche.Lessons.Orthogonal.Recurrence
import Arche.Lessons.Orthogonal.PositiveForm
noncomputable section
open Polynomial MeasureTheory Filter Topology
namespace Arche.Lessons.Orthogonal.RecurrenceFull
open Recurrence PositiveForm

/-- `p n` is monic of degree `n` and orthogonal in `L²(μ)` to all polynomials of smaller degree. -/
def Family (μ : Measure ℝ) (p : ℕ → ℝ[X]) : Prop :=
  ∀ n, (p n).Monic ∧ (p n).natDegree = n ∧
    ∀ q : ℝ[X], q.degree < n → (∫ x, eval x (p n) * eval x q ∂μ) = 0

/-- Part (b): `p n` has `n` different real zeros, it shares no zero with `p (n+1)`, and between two
neighbouring zeros of `p (n+1)` there is exactly one zero of `p n`. -/
def Alternate (p : ℕ → ℝ[X]) : Prop := ∀ n,
  {z | eval z (p n) = 0}.ncard = n ∧ {z | eval z (p n) = 0}.Finite ∧
  (∀ z, ¬ (eval z (p n) = 0 ∧ eval z (p (n+1)) = 0)) ∧
  ∀ u v, u < v → eval u (p (n+1)) = 0 → eval v (p (n+1)) = 0 →
    (∀ w, u < w → w < v → eval w (p (n+1)) ≠ 0) →
    ∃! z, (u < z ∧ z < v) ∧ eval z (p n) = 0

lemma Desc.anti {x : ℕ → ℝ} {n : ℕ} (h : Desc x n) {i j : ℕ} (ij : i ≤ j) (hj : j < n) :
    x j ≤ x i := by
  rcases eq_or_lt_of_le ij with rfl | l
  · exact le_rfl
  · exact (h i j l hj).le

/-- The alternating lists of zeros give part (b) in words. -/
lemma alternate_of_interlaces {p : ℕ → ℝ[X]} (h : ∀ n, Interlaces (p n) (p (n+1)) n) :
    Alternate p := by
  intro n
  obtain ⟨x, y, ⟨dx, hx⟩, ⟨dy, hy⟩, btw⟩ := h n
  have setEq : {z | eval z (p n) = 0} = ↑((Finset.range n).image x) := by
    ext z; simp [hx]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [setEq, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    rcases lt_trichotomy i j with l | l | l
    · exact absurd e (dx i j l (by simpa using hj)).ne'
    · exact l
    · exact absurd e (dx j i l (by simpa using hi)).ne
  · rw [setEq]; exact Finset.finite_toSet _
  · rintro z ⟨h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := (hx z).1 h1
    obtain ⟨j, hj, e⟩ := (hy _).1 h2
    rcases Nat.lt_or_ge i j with l | l
    · exact absurd e ((Desc.anti dy l hj).trans_lt (btw i hi).1).ne
    · exact absurd e ((btw i hi).2.trans_le (Desc.anti dy l (by omega))).ne'
  · intro u v uv hu hv no
    obtain ⟨j, hj, rfl⟩ := (hy _).1 hu
    obtain ⟨i, hi, rfl⟩ := (hy _).1 hv
    have ij : i < j := by
      by_contra! l
      exact absurd uv (Desc.anti dy l hi).not_gt
    obtain rfl : j = i+1 := by
      by_contra ne
      exact no (y (i+1)) (dy _ _ (by omega) hj) (dy _ _ (by omega) (by omega))
        ((hy _).2 ⟨i+1, by omega, rfl⟩)
    refine ⟨x i, ⟨btw i (by omega), (hx _).2 ⟨i, by omega, rfl⟩⟩, ?_⟩
    rintro z ⟨⟨l1, l2⟩, hz⟩
    obtain ⟨k, hk, rfl⟩ := (hx _).1 hz
    rcases lt_trichotomy k i with l | rfl | l
    · exact absurd l2 ((Desc.anti dy (show k+1 ≤ i from l) hi).trans_lt (btw k hk).1).not_gt
    · rfl
    · exact absurd l1 ((btw k hk).2.trans_le (Desc.anti dy (show i+1 ≤ k from l) (by omega))).not_gt

variable {μ : Measure ℝ} (moments : ∀ k : ℕ, Integrable (fun x : ℝ => x^k) μ)

include moments in
lemma integrable_eval (f : ℝ[X]) : Integrable (fun x => eval x f) μ := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [eval_add]; exact hf.add hg
  | monomial n a => simpa [eval_monomial] using (moments n).const_mul a

/-- The functional `f ↦ ∫ f dμ` on polynomials. -/
def functional : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := ∫ x, eval x f ∂μ
  map_add' f g := by
    simp only [eval_add]
    exact integral_add (integrable_eval moments f) (integrable_eval moments g)
  map_smul' c f := by simp [integral_const_mul]

/-- As `μ` is not concentrated on finitely many points, `⟨f,f⟩ > 0` for `f ≠ 0`. -/
lemma functional_pos (infinite : ∀ s : Finset ℝ, 0 < μ (↑s : Set ℝ)ᶜ) (f : ℝ[X]) (hf : f ≠ 0) :
    0 < functional moments (f*f) := by
  change 0 < ∫ x, eval x (f*f) ∂μ
  refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => ?_)
    (integrable_eval moments _)).2 ?_
  · simpa using mul_self_nonneg (eval x f)
  apply lt_of_lt_of_le (infinite f.roots.toFinset)
  apply measure_mono
  intro x
  simp [Function.mem_support, mem_roots hf, IsRoot]

lemma family_iff (p : ℕ → ℝ[X]) : Family μ p ↔ Ortho (functional moments) p := by
  simp only [Family, Ortho, functional, LinearMap.coe_mk, AddHom.coe_mk, eval_mul]

/-- ana.orthogonal.recurrence.proof, the whole statement. For a measure with finite moments that is
not concentrated on a finite set the monic orthogonal polynomials exist and are unique, they satisfy
the recurrence with `b n = h n / h (n-1) > 0`, and their zeros alternate. The last clause is part (b)
for every sequence with such a recurrence. -/
theorem recurrence :
    (∀ μ : Measure ℝ, (∀ k : ℕ, Integrable (fun x : ℝ => x^k) μ) →
      (∀ s : Finset ℝ, 0 < μ (↑s : Set ℝ)ᶜ) →
      (∃! p, Family μ p) ∧ ∀ p, Family μ p →
        (∀ n, 0 < ∫ x, eval x (p n) * eval x (p n) ∂μ) ∧
        (∃ a b : ℕ → ℝ, p 0 = 1 ∧ p 1 = X - C (a 0) ∧ ∀ n ≥ 1, 0 < b n ∧
          p (n+1) = (X - C (a n)) * p n - C (b n) * p (n-1) ∧
          b n = (∫ x, eval x (p n) * eval x (p n) ∂μ) /
            ∫ x, eval x (p (n-1)) * eval x (p (n-1)) ∂μ) ∧
        Alternate p) ∧
    ∀ (p : ℕ → ℝ[X]) (a b : ℕ → ℝ), (∀ n ≥ 1, 0 < b n) → p 0 = 1 → p 1 = X - C (a 0) →
      (∀ n ≥ 1, p (n+1) = (X - C (a n)) * p n - C (b n) * p (n-1)) → Alternate p := by
  constructor
  · intro μ moments infinite
    have pos := functional_pos moments infinite
    obtain ⟨p, hp⟩ := exists_ortho pos
    refine ⟨⟨p, (family_iff moments p).2 hp, fun q hq =>
      ortho_unique pos ((family_iff moments q).1 hq) hp⟩, ?_⟩
    intro q hq
    have o := (family_iff moments q).1 hq
    let d : Data := {
      μ := μ
      moments := moments
      infinite := infinite
      p := ⟨q, fun n => (o.degree n).2⟩
      monic := fun n => (hq n).1
      orth := fun n f hf => (hq n).2.2 f hf }
    refine ⟨fun n => d.pos n, ⟨d.a, fun n => d.h n / d.h (n-1), (result d 0).1, (result d 0).2.1,
      ?_⟩, alternate_of_interlaces fun n => (result d n).2.2.2⟩
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    exact ⟨(result d k).2.2.1.2, (result d k).2.2.1.1, rfl⟩
  · intro p a b hb h0 h1 hr
    let c : Chain := ⟨p, a, b, h0, h1, fun n => hb _ (by omega), fun n => hr (n+1) (by omega)⟩
    exact alternate_of_interlaces c.interlace

end Arche.Lessons.Orthogonal.RecurrenceFull
