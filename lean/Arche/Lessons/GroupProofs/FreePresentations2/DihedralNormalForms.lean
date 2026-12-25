import Arche.Lessons.GroupProofs.FreePresentations2.DihedralModel
import Arche.Lessons.GroupProofs.FreePresentations2.DihedralWords

/-!
# The two dihedral presentations, by normal forms and the symmetries of the polygon
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations2.DihedralNormalForms

open Shared DihedralWords DihedralForms DihedralModel

/-- Recognition: if `f` carries `a` to `ρ` and `c` to `σ`, and each element of `K` is one of the `2n`
elements `c^j a^k`, then `f` is bijective. -/
lemma recognise {K : Type*} [Group K] {n : ℕ} (hn : 1 ≤ n) (f : K →* D n) {a c : K}
    (fa : f a = ρD hn) (fc : f c = σD hn) (forms : ∀ g : K, ∃ j < 2, ∃ k < n, g = c ^ j * a ^ k) :
    Function.Bijective f := by
  have value (j k : ℕ) : (f (c ^ j * a ^ k) : ℂ ≃ᵢ ℂ) = σ ^ j * ρ n ^ k := by
    rw [map_mul, map_pow, map_pow, fa, fc]; rfl
  constructor
  · intro g h e
    obtain ⟨j, hj, k, hk, rfl⟩ := forms g
    obtain ⟨j', hj', k', hk', rfl⟩ := forms h
    have e := congrArg Subtype.val e
    rw [value, value] at e
    obtain ⟨rfl, rfl⟩ := different hn hj hj' hk hk' e
    rfl
  · rintro ⟨g, hg⟩
    obtain ⟨j, -, k, -, rfl⟩ := (mem_D hn g).1 hg
    exact ⟨c ^ j * a ^ k, Subtype.ext (value j k)⟩

/-- The two generators generate. -/
lemma pair_generates (R : Set (Word (Fin 2))) (g : Pres R) :
    g ∈ Subgroup.closure ({gen R 0, gen R 1} : Set (Pres R)) := by
  have h := PresentedGroup.closure_range_of (FreeGroup.mk '' R)
  have e : Set.range (PresentedGroup.of (rels := FreeGroup.mk '' R)) = {gen R 0, gen R 1} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      revert i
      exact Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩
    · rintro (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [e] at h
  rw [h]; trivial

/-- grp.free.dihedral-presentation.proof-normal-forms-and-symmetries.
For `n ≥ 1`: (1) `⟨r, s | rⁿ, s², srsr⟩ ≅ D_n` by `r ↦ ρ`, `s ↦ σ`; (2) `⟨u, v | u², v², (uv)ⁿ⟩ ≅ D_n`
by `u ↦ σ`, `v ↦ σρ`, and `uv` has order `n`; the isomorphism of (2) followed by the inverse of that
of (1) sends `u ↦ s`, `v ↦ sr`, and its inverse sends `r ↦ uv`, `s ↦ u`. -/
theorem dihedral_presentations {n : ℕ} (hn : 1 ≤ n) :
    ∃ (e₁ : Pres (turnMirror n) ≃* D n) (e₂ : Pres (mirrors n) ≃* D n),
      (e₁ (gen _ 0) = ρD hn ∧ e₁ (gen _ 1) = σD hn) ∧
      (e₂ (gen _ 0) = σD hn ∧ e₂ (gen _ 1) = σD hn * ρD hn) ∧
      orderOf (gen (mirrors n) 0 * gen (mirrors n) 1) = n ∧
      ((e₂.trans e₁.symm) (gen _ 0) = gen _ 1 ∧
        (e₂.trans e₁.symm) (gen _ 1) = gen _ 1 * gen _ 0) ∧
      (e₂.trans e₁.symm).symm (gen _ 0) = gen _ 0 * gen _ 1 ∧
      (e₂.trans e₁.symm).symm (gen _ 1) = gen _ 0 := by
  obtain ⟨m1, m2, m3⟩ := relations hn
  have M1 : ρD hn ^ n = 1 := Subtype.ext m1
  have M2 : σD hn * σD hn = 1 := Subtype.ext m2
  have M3 : σD hn * ρD hn * σD hn * ρD hn = 1 := Subtype.ext m3
  -- statement 1
  obtain ⟨rn, ss, srsr⟩ := (relators_turnMirror (gen (turnMirror n))).1 fun _ h => bar_relator h
  let f₁ : Pres (turnMirror n) →* D n := dyck ![ρD hn, σD hn]
    ((relators_turnMirror _).2 ⟨M1, M2, M3⟩)
  have r1 : f₁ (gen _ 0) = ρD hn := dyck_gen _ _ 0
  have s1 : f₁ (gen _ 1) = σD hn := dyck_gen _ _ 1
  have b1 := recognise hn f₁ r1 s1 fun g => normal_forms hn rn ss srsr (pair_generates _ g)
  -- statement 2, with `c = uv`
  obtain ⟨uu, vv, uvn⟩ := (relators_mirrors (gen (mirrors n))).1 fun _ h => bar_relator h
  set u := gen (mirrors n) 0
  set v := gen (mirrors n) 1
  have ucuc : u * (u * v) * u * (u * v) = 1 := by
    calc u * (u * v) * u * (u * v) = (u * u) * v * (u * u) * v := by simp only [mul_assoc]
      _ = 1 := by rw [uu, one_mul, mul_one, vv]
  have gens (g : Pres (mirrors n)) : g ∈ Subgroup.closure ({u * v, u} : Set (Pres (mirrors n))) := by
    have mu : u ∈ Subgroup.closure ({u * v, u} : Set (Pres (mirrors n))) :=
      Subgroup.subset_closure (by simp)
    have mc : u * v ∈ Subgroup.closure ({u * v, u} : Set (Pres (mirrors n))) :=
      Subgroup.subset_closure (by simp)
    refine (Subgroup.closure_le _).2 ?_ (pair_generates _ g)
    rintro _ (rfl | rfl)
    · exact mu
    · -- `v = u c`
      have : u * (u * v) = v := by rw [← mul_assoc, uu, one_mul]
      have k := mul_mem mu mc
      rw [this] at k
      exact k
  let f₂ : Pres (mirrors n) →* D n := dyck ![σD hn, σD hn * ρD hn]
    ((relators_mirrors _).2 ⟨M2, by simpa [mul_assoc] using M3, by
      change (σD hn * (σD hn * ρD hn)) ^ n = 1
      rw [← mul_assoc, M2, one_mul, M1]⟩)
  have u2 : f₂ u = σD hn := dyck_gen _ _ 0
  have v2 : f₂ v = σD hn * ρD hn := dyck_gen _ _ 1
  have c2 : f₂ (u * v) = ρD hn := by rw [map_mul, u2, v2, ← mul_assoc, M2, one_mul]
  have b2 := recognise hn f₂ c2 u2 fun g => normal_forms hn uvn uu ucuc (gens g)
  let e₁ := MulEquiv.ofBijective f₁ b1
  let e₂ := MulEquiv.ofBijective f₂ b2
  refine ⟨e₁, e₂, ⟨r1, s1⟩, ⟨u2, v2⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← orderOf_injective f₂ b2.1, c2, order_ρD]
  · exact e₁.symm_apply_eq.2 (u2.trans s1.symm)
  · exact e₁.symm_apply_eq.2 (v2.trans (by rw [← s1, ← r1, ← map_mul]; rfl))
  · exact e₂.symm_apply_eq.2 (r1.trans c2.symm)
  · exact e₂.symm_apply_eq.2 (s1.trans u2.symm)

end Arche.Lessons.GroupProofs.FreePresentations2.DihedralNormalForms
