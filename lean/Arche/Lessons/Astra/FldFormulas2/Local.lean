import Arche.Lessons.Astra.FldFormulas2.Slices

/-! Restriction of expressions to the polynomial slices. The common disc
is allowed to shrink each time a denominator or branch is chosen. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Local

open Set Metric Filter Topology
open scoped unitInterval
open Motion Shared FldFormulas2.Language Polynomial
open Arche.Lessons.MissingAlgebra.Parameters Arche.Lessons.Next.N3Radicals.Star

def Built (t : ℂ) (f : Fn) := ∃ D ∈ 𝓝 t, ∃ ℓ, Formula D f ℓ

variable {t : ℂ} {f g : Fn}

lemma Built.hol (h : Built t f) : AnalyticAt ℂ f t := by
  obtain ⟨D, m, ℓ, fs, p⟩ := h
  exact (p.hol f List.mem_cons_self).analyticAt m

lemma Built.const (z : ℂ) : Built t (fun _ => z) :=
  ⟨univ, univ_mem, _, _, .more .start (.const z)⟩

lemma Built.var : Built t id := ⟨univ, univ_mem, _, _, .more .start .var⟩

lemma Built.pair (hf : Built t f) (hg : Built t g) {v : Fn}
    {P : ℂ → Prop} (hp : ∀ᶠ z in 𝓝 t, P z)
    (step : ∀ {D : Set ℂ} {fs : List Fn}, f ∈ fs → g ∈ fs →
      (∀ z ∈ D, P z) → Step D fs v 0) : Built t v := by
  obtain ⟨D, m, ℓ, fs, p⟩ := hf
  obtain ⟨U, u, k, gs, q⟩ := hg
  let V := (D ∩ U) ∩ {z | P z}
  have d : V ⊆ D := fun _ h => h.1.1
  have e : V ⊆ U := fun _ h => h.1.2
  exact ⟨V, inter_mem (inter_mem m u) hp, _, _,
    .more ((p.restrict d).append (q.restrict e))
      (step (List.mem_append.mpr (.inr List.mem_cons_self))
        (List.mem_append.mpr (.inl List.mem_cons_self)) (fun _ h => h.2))⟩

lemma Built.add (hf : Built t f) (hg : Built t g) : Built t (fun z => f z + g z) :=
  hf.pair hg (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    fun x y _ => .add x y

lemma Built.sub (hf : Built t f) (hg : Built t g) : Built t (fun z => f z - g z) :=
  hf.pair hg (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    fun x y _ => .sub x y

lemma Built.mul (hf : Built t f) (hg : Built t g) : Built t (fun z => f z * g z) :=
  hf.pair hg (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    fun x y _ => .mul x y

lemma Built.div (hf : Built t f) (hg : Built t g) (nz : g t ≠ 0) :
    Built t (fun z => f z / g z) :=
  hf.pair hg (hg.hol.continuousAt.eventually_ne nz) fun x y z => .div x y z

lemma Built.entire (hf : Built t f) {p : Fn} (hp : Differentiable ℂ p) :
    Built t (fun z => p (f z)) := by
  obtain ⟨D, m, ℓ, fs, q⟩ := hf
  exact ⟨D, m, _, _, .more q (.entire List.mem_cons_self hp)⟩

lemma Built.log (hf : Built t f) (hg : AnalyticAt ℂ g t)
    (h : ∀ᶠ z in 𝓝 t, Complex.exp (g z) = f z) : Built t g := by
  obtain ⟨D, m, ℓ, fs, p⟩ := hf
  let V := D ∩ {z | AnalyticAt ℂ g z} ∩ {z | Complex.exp (g z) = f z}
  have sub : V ⊆ D := fun _ e => e.1.1
  exact ⟨V, inter_mem (inter_mem m hg.eventually_analyticAt) h, _, _,
    .more (p.restrict sub) (.logarithm List.mem_cons_self
      (fun z e => (show AnalyticAt ℂ g z from e.1.2).differentiableAt.differentiableWithinAt)
      (fun _ e => e.2))⟩

lemma Built.line {n : ℕ} (a : Vec n) (h t : ℂ) (i : Fin n) :
    Built t (fun z => Slices.line a h z i) := by
  have st : Built t (fun z => Slices.starVec n z i) := by
    simp only [Slices.starVec, fam, coeff_add, coeff_C]
    split
    · exact (Built.const _).add .var
    · exact .const _
  simp only [Slices.line, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact st.add (((Built.const h).mul .var).mul ((Built.const _).sub st))

lemma Built.exclude {n : ℕ} (hn : 5 ≤ n) (a : Vec n) :
    ∃ h : ℂ, h ≠ 0 ∧ ∀ g : Fn, Built h⁻¹ g →
      ¬ ∀ᶠ z in 𝓝 h⁻¹, (gen (Slices.line a h z)).IsRoot (g z) := by
  obtain ⟨h, nz, e⟩ := Slices.obstruction hn a
  refine ⟨h, nz, fun g b sol => ?_⟩
  obtain ⟨D, m, ℓ, fs, p⟩ := b
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (inter_mem m sol)
  exact e r hr g ℓ ⟨fs, p.restrict fun _ v => (sub v).1⟩ fun _ v => (sub v).2

end Arche.Lessons.Astra.FldFormulas2.Local
