import Mathlib

/-! The algebra in top.surfaces.classification.proof, Step 2: the commutator quotient of a group with one
relation (`quotient`), and the quotient of a free abelian group by twice a member of a basis
(`quotient_twice`). -/

namespace Arche.Lessons.SurfaceWords.Commutators

/-- Let `π` be the quotient of `G` by the conjugates of `w`, and `Z` the commutator quotient of `G`. Then the
commutator quotient of `π` is the quotient of `Z` by the class of `w`. -/
theorem quotient {G π Z : Type*} [Group G] [Group π] [AddCommGroup Z] (p : G →* π) (w : G)
    (hp : Function.Surjective p) (kp : p.ker = Subgroup.normalClosure {w})
    (q : G →* Multiplicative Z) (hq : Function.Surjective q) (kq : ∀ a, q a = 1 → Group.Abelianization.of a = 1) :
    Nonempty (Group.Abelianization π ≃* Multiplicative (Z ⧸ AddSubgroup.zmultiples (Multiplicative.toAdd (q w)))) := by
  let S := AddSubgroup.zmultiples (Multiplicative.toAdd (q w))
  let r : Multiplicative Z →* Multiplicative (Z ⧸ S) := (QuotientAddGroup.mk' S).toMultiplicative
  have r0 (z : Multiplicative Z) : r z = 1 ↔ Multiplicative.toAdd z ∈ S := QuotientAddGroup.eq_zero_iff _
  let a : G →* Group.Abelianization π := Group.Abelianization.of.comp p
  let b : G →* Multiplicative (Z ⧸ S) := r.comp q
  have ha : Function.Surjective a := (QuotientGroup.mk'_surjective (commutator π)).comp hp
  have hb : Function.Surjective b := (QuotientAddGroup.mk'_surjective S).comp hq
  have le : a.ker ≤ b.ker := by
    -- `b` is a homomorphism of `π` to a commutative group
    have k : p.ker ≤ b.ker := by
      rw [kp]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ rfl
      exact (r0 _).mpr (AddSubgroup.mem_zmultiples _)
    let b' : π →* Multiplicative (Z ⧸ S) := p.liftOfSurjective hp ⟨b, k⟩
    have e (g) : b' (p g) = b g := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
    intro g hg
    have := congrArg (Group.Abelianization.lift b') hg
    rw [map_one] at this
    exact (e g).symm.trans ((Group.Abelianization.lift_apply_of _ _).symm.trans this)
  have ge : b.ker ≤ a.ker := by
    intro g hg
    obtain ⟨n, hn⟩ := (r0 _).mp hg
    have h1 : q (g * (w ^ n)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_zpow]
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (q g) + -(n • Multiplicative.toAdd (q w)) = 0
      rw [← hn]; exact add_neg_cancel _
    have h2 : a (g * (w ^ n)⁻¹) = 1 := by
      have := congrArg (Group.Abelianization.map p) (kq _ h1)
      rwa [map_one, Group.Abelianization.map_of] at this
    have h3 : a w = 1 := by
      have : w ∈ p.ker := kp ▸ Subgroup.subset_normalClosure rfl
      change Group.Abelianization.of (p w) = 1
      rw [show p w = 1 from this, map_one]
    rw [map_mul, map_inv, map_zpow, h3, one_zpow, inv_one, mul_one] at h2
    exact h2
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective a ha).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (le_antisymm le ge)).trans
      (QuotientGroup.quotientKerEquivOfSurjective b hb))⟩

/-- If a linear function has the value 1 on `s`, then `s` is a member of a basis, and the quotient by `2s`
is free of rank one less, plus `ℤ/2`. -/
theorem quotient_twice {Z : Type*} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
    (s : Z) (f : Z →+ ℤ) (hs : f s = 1) :
    ∃ m : ℕ, m + 1 = Module.finrank ℤ Z ∧
      Nonempty (Z ⧸ AddSubgroup.zmultiples (2 • s) ≃+ (Fin m → ℤ) × ZMod 2) := by
  let F : Z →ₗ[ℤ] ℤ := f.toIntLinearMap
  let K := LinearMap.ker F
  have F1 : F s = 1 := hs
  have rank : Module.finrank ℤ K + 1 = Module.finrank ℤ Z := by
    have h := LinearMap.finrank_range_add_finrank_ker F
    have : LinearMap.range F = ⊤ := LinearMap.range_eq_top.mpr fun n => ⟨n • s, by rw [map_smul, F1]; simp⟩
    rw [this, finrank_top, Module.finrank_self] at h
    change Module.finrank ℤ (LinearMap.ker F) + 1 = _
    omega
  refine ⟨_, rank, ?_⟩
  -- the parts of an element in the kernel and in the multiples of `s`
  let P : Z →ₗ[ℤ] K := (LinearMap.id - F.smulRight s).codRestrict K fun z => by
    simp [K, F1]
  let g : Z →+ K × ZMod 2 := P.toAddMonoidHom.prod ((Int.castAddHom (ZMod 2)).comp f)
  have hP (z) : (P z : Z) = z - f z • s := rfl
  have surj : Function.Surjective g := by
    rintro ⟨k, c⟩
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
    have fk : f k = 0 := k.2
    refine ⟨k + n • s, Prod.ext (Subtype.ext ?_) ?_⟩
    · change (P _ : Z) = k
      rw [hP, map_add, map_zsmul, fk, hs]; simp
    · change ((f _ : ℤ) : ZMod 2) = _
      rw [map_add, map_zsmul, fk, hs]; simp
  have ker : g.ker = AddSubgroup.zmultiples (2 • s) := by
    ext z
    constructor
    · intro h
      have h1 : z - f z • s = 0 := congrArg (fun x : K × ZMod 2 => (x.1 : Z)) h
      have h2 : ((f z : ℤ) : ZMod 2) = 0 := congrArg Prod.snd h
      obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2
      refine ⟨n, ?_⟩
      change n • 2 • s = z
      rw [sub_eq_zero.mp h1, hn, ← natCast_zsmul, smul_smul, mul_comm]
    · rintro ⟨n, rfl⟩
      refine Prod.ext (Subtype.ext ?_) ?_
      · change (P (n • 2 • s) : Z) = 0
        rw [hP, map_zsmul, map_nsmul, hs, ← natCast_zsmul, smul_smul]; simp
      · change ((f (n • 2 • s) : ℤ) : ZMod 2) = 0
        rw [map_zsmul, map_nsmul, hs]
        simp [show (2 : ZMod 2) = 0 from rfl]
  let b := Module.finBasis ℤ K
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
    ((QuotientAddGroup.quotientKerEquivOfSurjective g surj).trans
      (AddEquiv.prodCongr b.equivFun.toAddEquiv (AddEquiv.refl _)))⟩

end Arche.Lessons.SurfaceWords.Commutators
