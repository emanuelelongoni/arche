import Arche.Lessons.Astra.AnaLineariseSecondOrder1.Second
import Arche.Lessons.Astra.AnaLineariseSecondOrder1.Margin
open Filter Topology
namespace Arche.Lessons.Astra.AnaLineariseSecondOrder1.Critical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E} {f : E → ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}

def Approx (f : E → ℝ) (a : E) (B : E →L[ℝ] E →L[ℝ] ℝ) :=
  Tendsto (fun h : E => |f (a+h) - f a - (1/2:ℝ) * B h h| / ‖h‖^2) (𝓝[≠] 0) (𝓝 0)

lemma opposite (e : Approx f a B) : Approx (-f) a (-B) := by
  unfold Approx at *
  convert e using 1
  funext h
  simp only [Pi.neg_apply, show ((-B) h) h = -B h h from rfl]
  rw [show -f (a+h) - -f a - 1/2 * -B h h = -(f (a+h) - f a - 1/2 * B h h) by ring, abs_neg]

lemma rise (e : Approx f a B) {m : ℝ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, h ≠ 0 → ‖h‖ < δ → m * ‖h‖^2 ≤ B h h → f a < f (a+h) := by
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhdsWithin_iff.mp (e.eventually (gt_mem_nhds (show 0 < m/4 by positivity)))
  refine ⟨δ,hδ,?_⟩
  intro h hn hs hb
  have c : |f (a+h) - f a - 1/2 * B h h| / ‖h‖^2 < m/4 :=
    H ⟨by simpa using hs,hn⟩
  have p : 0 < ‖h‖^2 := by positivity
  linarith [neg_le_abs (f (a+h) - f a - 1/2 * B h h), (div_lt_iff₀ p).mp c, mul_pos hm p]

lemma direction (e : Approx f a B) {u : E} (hu : 0 < B u u) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, f a < f (a+t • u) := by
  have hn : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨δ,hδ,H⟩ := rise e (show 0 < B u u / ‖u‖^2 by positivity)
  have lim : Tendsto (fun t : ℝ => ‖t • u‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_id.smul (continuous_const (y := u))).norm.continuousWithinAt
      (x := (0:ℝ)) (s := {(0:ℝ)}ᶜ)).tendsto
  filter_upwards [lim.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin] with t ht nt
  apply H _ (smul_ne_zero (show t ≠ 0 from nt) hn) ht
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, map_smul,
    show (t • B u) u = t * B u u from rfl, smul_eq_mul]
  apply le_of_eq
  field_simp

lemma higher (e : Approx f a B) {u : E} (hu : 0 < B u u) {S : Set E} (hs : S ∈ 𝓝 a) :
    ∃ x ∈ S, f a < f x := by
  have lim : Tendsto (fun t : ℝ => a+t • u) (𝓝[≠] 0) (𝓝 a) := by
    simpa [Pi.add_def,Pi.smul_def] using ((continuous_const (y := a) |>.add (continuous_id.smul (continuous_const (y := u)))).continuousWithinAt
      (x := (0:ℝ)) (s := {(0:ℝ)}ᶜ)).tendsto
  obtain ⟨t,ht,gt⟩ := ((lim.eventually (eventually_mem_set.mpr hs)).and (direction e hu)).exists
  exact ⟨_,ht,gt⟩

variable [FiniteDimensional ℝ E] [Nontrivial E]

lemma strict (e : Approx f a B) (p : ∀ h : E, h ≠ 0 → 0 < B h h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, 0 < ‖x-a‖ → ‖x-a‖ < δ → f a < f x := by
  obtain ⟨m,hm,lower⟩ := Margin.margin B p
  obtain ⟨δ,hδ,H⟩ := rise e hm
  refine ⟨δ,hδ,fun x hx hs => ?_⟩
  simpa using H (x-a) (norm_pos_iff.mp hx) hs (lower _)

theorem certificate {U : Set E} (o : IsOpen U) (ha : a ∈ U)
    (d : ∀ x ∈ U, DifferentiableAt ℝ f x) (dd : DifferentiableAt ℝ (fderiv ℝ f) a)
    (z : fderiv ℝ f a = 0) :
    let Q := fun h : E => fderiv ℝ (fderiv ℝ f) a h h
    ((∀ h, h ≠ 0 → 0 < Q h) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, 0 < ‖x-a‖ → ‖x-a‖ < δ → f a < f x) ∧
    ((∀ h, h ≠ 0 → Q h < 0) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, 0 < ‖x-a‖ → ‖x-a‖ < δ → f x < f a) ∧
    ((∃ u, 0 < Q u) → (∃ v, Q v < 0) → ∀ S ∈ 𝓝 a,
      (∃ x ∈ S ∩ U, f a < f x) ∧ (∃ y ∈ S ∩ U, f y < f a)) ∧
    (IsLocalMin f a → ∀ h, 0 ≤ Q h) ∧ (IsLocalMax f a → ∀ h, Q h ≤ 0) := by
  let B := fderiv ℝ (fderiv ℝ f) a
  have e : Approx f a B := by
    simpa [Approx,B,z,Real.norm_eq_abs,smul_eq_mul] using Second.certificate o ha d dd
  dsimp only
  refine ⟨strict e,?_,?_,?_,?_⟩
  · intro p
    have hn : ∀ h : E, h ≠ 0 → 0 < (-B) h h := fun h hh => neg_pos.mpr (p h hh)
    simpa using strict (opposite e) hn
  · rintro ⟨u,hu⟩ ⟨v,hv⟩ S hs
    have hS := inter_mem hs (o.mem_nhds ha)
    refine ⟨higher e hu hS,?_⟩
    obtain ⟨y,hy,lt⟩ := higher (opposite e) (show 0 < (-B) v v from neg_pos.mpr hv) hS
    exact ⟨y,hy,neg_lt_neg_iff.mp lt⟩
  · intro low h
    by_contra! neg
    obtain ⟨y,hy,lt⟩ := higher (opposite e) (show 0 < (-B) h h from neg_pos.mpr neg)
      (S := {y | f a ≤ f y}) low
    exact (neg_lt_neg_iff.mp lt).not_ge hy
  · intro high h
    by_contra! pos
    obtain ⟨y,hy,lt⟩ := higher e pos (S := {y | f y ≤ f a}) high
    exact lt.not_ge hy
end Arche.Lessons.Astra.AnaLineariseSecondOrder1.Critical
