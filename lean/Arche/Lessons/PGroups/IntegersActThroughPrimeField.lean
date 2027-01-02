import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-!
# Elementary abelian groups are vector spaces

If `p x = 0` for every `x` in an abelian group, then the multiple `k x` depends only on `k` modulo
`p`. This makes the group a vector space over the field with `p` elements, in one way only.
-/

namespace Arche.Lessons.PGroups.IntegersActThroughPrimeField

variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [AddCommGroup E]

/-- The multiple `k x` depends only on the residue of `k`. -/
theorem zsmul_eq_of_residue (h : ∀ x : E, p • x = 0) {k l : ℤ} (hkl : (k : ZMod p) = l) (x : E) :
    k • x = l • x := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub l k p).1 hkl.symm
  rw [← sub_eq_zero, ← sub_smul, hm, mul_comm, mul_smul, natCast_zsmul, h, smul_zero]

/-- The multiplication by scalars: a residue acts as any integer that represents it. The rules
needed are the laws of multiples read modulo `p`. -/
@[reducible] def structureOf (h : ∀ x : E, p • x = 0) : Module (ZMod p) E where
  smul a x := (a.cast : ℤ) • x
  one_smul x := by
    change ((1 : ZMod p).cast : ℤ) • x = x
    rw [zsmul_eq_of_residue h (l := 1) (by simp), one_smul]
  mul_smul a b x := by
    change ((a * b).cast : ℤ) • x = (a.cast : ℤ) • (b.cast : ℤ) • x
    rw [zsmul_eq_of_residue h (l := (a.cast : ℤ) * (b.cast : ℤ)) (by simp), mul_smul]
  smul_zero a := zsmul_zero _
  smul_add a x y := zsmul_add x y _
  add_smul a b x := by
    change ((a + b).cast : ℤ) • x = (a.cast : ℤ) • x + (b.cast : ℤ) • x
    rw [zsmul_eq_of_residue h (l := (a.cast : ℤ) + (b.cast : ℤ)) (by simp), add_smul]
  zero_smul x := by
    change ((0 : ZMod p).cast : ℤ) • x = 0
    rw [zsmul_eq_of_residue h (l := 0) (by simp), zero_smul]

/-- In every vector space structure with the given addition, `k̄ x = k x` for `k ≥ 0`: write `k̄` as
a sum of ones. -/
theorem natCast_smul_eq (M : Module (ZMod p) E) (k : ℕ) (x : E) : (k : ZMod p) • x = k • x := by
  induction k with
  | zero =>
    have e : (0 : ZMod p) • x = (0 : ZMod p) • x + (0 : ZMod p) • x := by
      rw [← add_smul, add_zero]
    rw [Nat.cast_zero, zero_nsmul]
    exact left_eq_add.1 e
  | succ k ih => rw [Nat.cast_succ, add_smul, ih, one_smul, succ_nsmul]

theorem smul_eq (M : Module (ZMod p) E) (h : ∀ x : E, p • x = 0) (k : ℤ) (x : E) :
    (k : ZMod p) • x = k • x := by
  have e : (k : ZMod p) = (((k : ZMod p).val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val _).symm
  rw [e, natCast_smul_eq, ← natCast_zsmul]
  exact zsmul_eq_of_residue h (by simp) x

/-- A homomorphism respects the scalars. -/
theorem map_smul {F : Type*} [AddCommGroup F] (h : ∀ x : E, p • x = 0) (hF : ∀ x : F, p • x = 0)
    (M : Module (ZMod p) E) (M' : Module (ZMod p) F) (g : E →+ F) (a : ZMod p) (x : E) :
    g (a • x) = a • g x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [smul_eq M h, smul_eq M' hF, map_zsmul]

/-- grp.pgroups.elementary-abelian.proof-integers-act-through-f-p. Let `p x = 0` for all `x` in the
abelian group `E`. The multiple `k x` depends only on `k` modulo `p`; there is exactly one structure
of a vector space over the field with `p` elements on `E` with the given addition, and in it `k̄ x`
is `k x`; the subgroups are the subspaces; the homomorphisms are the linear maps; the automorphisms
are the invertible linear maps. The last part is the converse: every vector space over the field
satisfies `p x = 0`. -/
theorem integers_act_through_f_p {E' : Type*} [AddCommGroup E'] (h : ∀ x : E, p • x = 0)
    (h' : ∀ x : E', p • x = 0) :
    (∀ k l : ℤ, k ≡ l [ZMOD p] → ∀ x : E, k • x = l • x) ∧
    (∃ M : Module (ZMod p) E, (∀ (k : ℤ) (x : E), (k : ZMod p) • x = k • x) ∧
      ∀ M' : Module (ZMod p) E, M' = M) ∧
    (∀ (_ : Module (ZMod p) E) (S : Set E),
      (∃ H : AddSubgroup E, (H : Set E) = S) ↔ ∃ U : Submodule (ZMod p) E, (U : Set E) = S) ∧
    (∀ (_ : Module (ZMod p) E) (_ : Module (ZMod p) E') (f : E → E'),
      (∃ g : E →+ E', ⇑g = f) ↔ ∃ g : E →ₗ[ZMod p] E', ⇑g = f) ∧
    (∀ (_ : Module (ZMod p) E) (f : E → E),
      (∃ g : E ≃+ E, ⇑g = f) ↔ ∃ g : E ≃ₗ[ZMod p] E, ⇑g = f) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module (ZMod p) V] (v : V), p • v = 0 := by
  refine ⟨fun k l hkl x => zsmul_eq_of_residue h ((ZMod.intCast_eq_intCast_iff _ _ _).2 hkl) x,
    ⟨structureOf h, smul_eq (structureOf h) h, fun M' => ?_⟩, fun M S => ⟨?_, ?_⟩,
    fun M M' f => ⟨?_, ?_⟩, fun M f => ⟨?_, ?_⟩, fun V _ _ v => ?_⟩
  · refine Module.ext' _ _ fun a x => ?_
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    exact (smul_eq M' h k x).trans (smul_eq (structureOf h) h k x).symm
  · rintro ⟨H, rfl⟩
    refine ⟨{ H with smul_mem' := fun a x hx => ?_ }, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    rw [smul_eq M h]
    exact H.zsmul_mem hx k
  · rintro ⟨U, rfl⟩
    refine ⟨{ U with neg_mem' := fun {x} hx => ?_ }, rfl⟩
    have := U.smul_mem (-1) hx
    rwa [neg_one_smul] at this
  · rintro ⟨g, rfl⟩
    exact ⟨{ g with map_smul' := map_smul h h' M M' g }, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.toAddMonoidHom, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨{ g with map_smul' := map_smul h h M M g.toAddMonoidHom }, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.toAddEquiv, rfl⟩
  · rw [← natCast_smul_eq (p := p) inferInstance, ZMod.natCast_self, zero_smul]

end Arche.Lessons.PGroups.IntegersActThroughPrimeField
