import Mathlib.Algebra.Group.End
import Arche.Lessons.GroupSeries.Defs

/-! What normal endomorphisms preserve. -/

namespace Arche.Lessons.GroupSeries.NormalEndomorphisms

open Arche.Lessons.GroupSeries.Defs

variable {G : Type*} [Group G]

theorem comp {f h : G →* G} (hf : NormalEnd f) (hh : NormalEnd h) : NormalEnd (f.comp h) :=
  fun g x => by rw [MonoidHom.comp_apply, hh, hf, MonoidHom.comp_apply]

/-- The power `f^k` in the monoid of endomorphisms, `f⁰` being the identity. -/
def power (f : G →* G) : ℕ → G →* G
  | 0 => MonoidHom.id G
  | k + 1 => f.comp (power f k)

theorem power_apply (f : G →* G) (k : ℕ) (x : G) : power f k x = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem power_normal {f : G →* G} (hf : NormalEnd f) : ∀ k, NormalEnd (power f k)
  | 0 => fun _ _ => rfl
  | k + 1 => comp hf (power_normal hf k)

theorem inverse {f : G →* G} (hf : NormalEnd f) (hb : Function.Bijective f) :
    NormalEnd (MulEquiv.ofBijective f hb).symm.toMonoidHom := by
  intro g y
  let e := MulEquiv.ofBijective f hb
  change e.symm (g * y * g⁻¹) = g * e.symm y * g⁻¹
  have hx : f (e.symm y) = y := e.apply_symm_apply y
  have h : f (g * e.symm y * g⁻¹) = g * y * g⁻¹ := by rw [hf, hx]
  exact (e.symm_apply_eq).2 h.symm

theorem map_normal {f : G →* G} (hf : NormalEnd f) {N : Subgroup G} (hN : N.Normal) :
    (N.map f).Normal := ⟨by
  rintro _ ⟨x, hx, rfl⟩ g
  exact ⟨g * x * g⁻¹, hN.conj_mem x hx g, hf g x⟩⟩

/-- Part 3: the element `f(g x g⁻¹)` computed in two ways. -/
theorem normalEnd_iff (f : G →* G) :
    NormalEnd f ↔ ∀ g, g⁻¹ * f g ∈ Subgroup.centralizer (f.range : Set G) := by
  have h1 : ∀ g x, f (g * x * g⁻¹) = f g * f x * (f g)⁻¹ := fun g x => by simp
  have h2 : ∀ g x, f g * f x * (f g)⁻¹ = g * f x * g⁻¹ ↔ f x * (g⁻¹ * f g) = g⁻¹ * f g * f x :=
    fun g x => by
      constructor <;> intro h
      · have := congrArg (fun z => g⁻¹ * z * f g) h
        simpa [mul_assoc] using this.symm
      · have := congrArg (fun z => g * z * (f g)⁻¹) h
        simpa [mul_assoc] using this.symm
  simp only [NormalEnd, h1, h2, Subgroup.mem_centralizer_iff, SetLike.mem_coe,
    MonoidHom.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- grp.series.normal-endomorphism-properties.proof-conjugate-and-compare -/
theorem normal_endomorphisms (G : Type*) [Group G] :
    ((∀ f h : G →* G, NormalEnd f → NormalEnd h → NormalEnd (f.comp h)) ∧
      (∀ f : G →* G, NormalEnd f → ∀ (k : ℕ) (φ : G →* G), (∀ x, φ x = f^[k] x) → NormalEnd φ) ∧
      ∀ f : G →* G, NormalEnd f → ∀ hb : Function.Bijective f,
        NormalEnd (MulEquiv.ofBijective f hb).symm.toMonoidHom) ∧
    (∀ f : G →* G, NormalEnd f → (∀ N : Subgroup G, N.Normal → (N.map f).Normal) ∧
      ∀ k : ℕ, ∃ φ : G →* G, (∀ x, φ x = f^[k] x) ∧ φ.range.Normal) ∧
    (∀ f : G →* G, (NormalEnd f ↔
        ∀ g, g⁻¹ * f g ∈ Subgroup.centralizer (f.range : Set G)) ∧
      (NormalEnd f → Function.Surjective f → ∀ g, g⁻¹ * f g ∈ Subgroup.center G)) := by
  refine ⟨⟨fun f h => comp, fun f hf k φ hφ => ?_, fun f => inverse⟩, fun f hf =>
    ⟨fun N => map_normal hf, fun k => ⟨power f k, power_apply f k, ?_⟩⟩,
    fun f => ⟨normalEnd_iff f, fun hf hs g => ?_⟩⟩
  · obtain rfl : φ = power f k := MonoidHom.ext fun x => (hφ x).trans (power_apply f k x).symm
    exact power_normal hf k
  · rw [MonoidHom.range_eq_map]
    exact map_normal (power_normal hf k) inferInstance
  · have := (normalEnd_iff f).1 hf g
    rwa [MonoidHom.range_eq_top.2 hs, Subgroup.coe_top, Subgroup.centralizer_univ] at this

end Arche.Lessons.GroupSeries.NormalEndomorphisms
