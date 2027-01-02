import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-! Two coset actions are isomorphic exactly when the subgroups are conjugate: the proof by maps in
both directions. -/

namespace Arche.Lessons.Catalogue.Actions.CosetSpacesMapsBothWays

variable {G : Type*} [Group G]

/-- An isomorphism between the actions of `G` on `G/H` and on `G/K` by left multiplication. -/
def Isomorphic (H K : Subgroup G) : Prop :=
  ∃ f : (G ⧸ H) ≃ (G ⧸ K), ∀ (u : G) (q : G ⧸ H), f (u • q) = u • f q

/-- `K = a⁻¹ H a`, as an equality of sets. -/
def ConjugateBy (H K : Subgroup G) (a : G) : Prop :=
  (K : Set G) = {x | ∃ h ∈ H, x = a⁻¹ * h * a}

/-- An equivariant map `G/H → G/K` sending `H` to `aK` is `gH ↦ gaK`. -/
theorem formula {H K : Subgroup G} (f : G ⧸ H → G ⧸ K) (hf : ∀ (u : G) q, f (u • q) = u • f q)
    {a : G} (ha : f ((1 : G) : G ⧸ H) = (a : G ⧸ K)) (g : G) :
    f (g : G ⧸ H) = ((g * a : G) : G ⧸ K) := by
  have h := hf g ((1 : G) : G ⧸ H)
  rw [ha] at h
  simpa using h

/-- Such a map gives the inclusion `a⁻¹ H a ≤ K`. -/
theorem inclusion {H K : Subgroup G} (f : G ⧸ H → G ⧸ K) (hf : ∀ (u : G) q, f (u • q) = u • f q)
    {a : G} (ha : f ((1 : G) : G ⧸ H) = (a : G ⧸ K)) {h : G} (hh : h ∈ H) :
    a⁻¹ * h * a ∈ K := by
  have e : ((h : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := QuotientGroup.eq.mpr (by simpa using hh)
  have e' : ((a : G) : G ⧸ K) = ((h * a : G) : G ⧸ K) := by
    rw [← formula f hf ha h, e, ha]
  simpa [mul_assoc] using QuotientGroup.eq.mp e'

/-- Conversely the inclusion `a⁻¹ H a ≤ K` makes `gH ↦ gaK` well defined. -/
def rightMul {H K : Subgroup G} (a : G) (hle : ∀ h ∈ H, a⁻¹ * h * a ∈ K) : G ⧸ H → G ⧸ K :=
  fun q => Quotient.liftOn' q (fun g => ((g * a : G) : G ⧸ K)) (by
    intro x y hxy
    refine QuotientGroup.eq.mpr ?_
    have := hle _ (QuotientGroup.leftRel_apply.mp hxy)
    convert this using 1
    group)

theorem rightMul_mk {H K : Subgroup G} (a : G) (hle : ∀ h ∈ H, a⁻¹ * h * a ∈ K) (g : G) :
    rightMul a hle (g : G ⧸ H) = ((g * a : G) : G ⧸ K) := rfl

/-- An isomorphism gives an inclusion each way, and together they give `K = a⁻¹ H a`. -/
theorem conjugate_of_isomorphic {H K : Subgroup G} (hiso : Isomorphic H K) :
    ∃ a, ConjugateBy H K a := by
  obtain ⟨f, hf⟩ := hiso
  have hf' : ∀ (u : G) q, f.symm (u • q) = u • f.symm q := fun u q => by
    apply f.injective
    rw [hf, f.apply_symm_apply, f.apply_symm_apply]
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (f ((1 : G) : G ⧸ H))
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (f.symm ((1 : G) : G ⧸ K))
  have ha : f ((1 : G) : G ⧸ H) = (a : G ⧸ K) := ha.symm
  have hb : f.symm ((1 : G) : G ⧸ K) = (b : G ⧸ H) := hb.symm
  -- `H = f⁻¹(aK) = abH`, so `c = ab` lies in `H`
  have hc : a * b ∈ H := by
    have e : ((1 : G) : G ⧸ H) = ((a * b : G) : G ⧸ H) := by
      rw [← formula f.symm hf' hb a, ← ha, f.symm_apply_apply]
    simpa using QuotientGroup.eq.mp e
  refine ⟨a, Set.ext fun k => ⟨fun hk => ?_, ?_⟩⟩
  · -- `b⁻¹ K b ≤ H` with `b = a⁻¹ c`
    have h1 : b⁻¹ * k * b ∈ H := inclusion f.symm hf' hb hk
    refine ⟨(a * b) * (b⁻¹ * k * b) * (a * b)⁻¹,
      H.mul_mem (H.mul_mem hc h1) (H.inv_mem hc), by group⟩
  · rintro ⟨h, hh, rfl⟩
    exact inclusion f hf ha hh

/-- If `K = a⁻¹ H a`, then `gH ↦ gaK` and `gK ↦ ga⁻¹H` are inverse equivariant maps. -/
theorem isomorphism_of_conjugate {H K : Subgroup G} {a : G} (h : ConjugateBy H K a) :
    ∃ f : (G ⧸ H) ≃ (G ⧸ K), (∀ (u : G) q, f (u • q) = u • f q) ∧
      ∀ g : G, f (g : G ⧸ H) = ((g * a : G) : G ⧸ K) := by
  have h1 : ∀ x ∈ H, a⁻¹ * x * a ∈ K := fun x hx => by
    have : a⁻¹ * x * a ∈ (K : Set G) := by rw [h]; exact ⟨x, hx, rfl⟩
    exact this
  have h2 : ∀ y ∈ K, (a⁻¹)⁻¹ * y * a⁻¹ ∈ H := fun y hy => by
    have hy' : y ∈ (K : Set G) := hy
    rw [h] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    convert hx using 1
    group
  refine ⟨⟨rightMul a h1, rightMul a⁻¹ h2, ?_, ?_⟩, ?_, fun g => rfl⟩
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg (fun z : G => (z : G ⧸ H)) (mul_inv_cancel_right g a)
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg (fun z : G => (z : G ⧸ K)) (inv_mul_cancel_right g a)
  · intro u q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg (fun z : G => (z : G ⧸ K)) (mul_assoc u g a)

/-- Isomorphic subgroups need not give isomorphic actions: the two factors of a product of two
groups of order `2`. -/
theorem isomorphic_not_enough :
    ∃ H K : Subgroup (ℤˣ × ℤˣ), Nonempty (H ≃* K) ∧ ¬ Isomorphic H K := by
  let s : (ℤˣ × ℤˣ) ≃* (ℤˣ × ℤˣ) := MulEquiv.prodComm
  let H : Subgroup (ℤˣ × ℤˣ) := Subgroup.prod ⊤ ⊥
  refine ⟨H, H.map s.toMonoidHom, ⟨s.subgroupMap H⟩, fun hiso => ?_⟩
  obtain ⟨a, ha⟩ := conjugate_of_isomorphic hiso
  have hm : ((-1, 1) : ℤˣ × ℤˣ) ∈ H := by simp [H, Subgroup.mem_prod]
  have h1 : ((1, -1) : ℤˣ × ℤˣ) ∈ ((H.map s.toMonoidHom : Subgroup _) : Set (ℤˣ × ℤˣ)) :=
    ⟨(-1, 1), hm, rfl⟩
  rw [ha] at h1
  obtain ⟨h, hh, e⟩ := h1
  have e' : ((1, -1) : ℤˣ × ℤˣ) = h := by rw [e, mul_comm a⁻¹ h, inv_mul_cancel_right]
  rw [← e'] at hh
  simp [H, Subgroup.mem_prod] at hh

/-- `G/H` and `G/K` are isomorphic actions exactly when `K = a⁻¹Ha` for some `a`; for each such `a`
the rule `gH ↦ gaK` is an isomorphism; and an isomorphism of groups `H ≅ K` is not enough.

Atom: `grp.actions.coset-actions-isomorphic-iff-conjugate.proof-maps-both-ways`. -/
theorem certificate :
    (∀ {G : Type*} [Group G] (H K : Subgroup G),
      (Isomorphic H K ↔ ∃ a, ConjugateBy H K a) ∧
      ∀ a, ConjugateBy H K a → ∃ f : (G ⧸ H) ≃ (G ⧸ K),
        (∀ (u : G) q, f (u • q) = u • f q) ∧ ∀ g : G, f (g : G ⧸ H) = ((g * a : G) : G ⧸ K)) ∧
    ∃ H K : Subgroup (ℤˣ × ℤˣ), Nonempty (H ≃* K) ∧ ¬ Isomorphic H K := by
  refine ⟨fun H K => ⟨⟨conjugate_of_isomorphic, ?_⟩, fun a ha => isomorphism_of_conjugate ha⟩,
    isomorphic_not_enough⟩
  rintro ⟨a, ha⟩
  obtain ⟨f, hf, -⟩ := isomorphism_of_conjugate ha
  exact ⟨f, hf⟩

end Arche.Lessons.Catalogue.Actions.CosetSpacesMapsBothWays
