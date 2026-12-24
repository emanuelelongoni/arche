import Mathlib

namespace Arche.Lessons.Free.DirectlyIndecomposable

/-- grp.free.free-group-directly-indecomposable, by the four steps of
grp.free.free-group-directly-indecomposable.proof-commuting-elements-share-a-root. -/
theorem directlyIndecomposable {F A B : Type*} [Group F] [IsFreeGroup F] [Group A] [Group B]
    (θ : F ≃* A × B) : Subsingleton A ∨ Subsingleton B := by
  by_contra! h
  obtain ⟨a, ha⟩ := @exists_ne _ h.1 (1 : A)
  obtain ⟨b, hb⟩ := @exists_ne _ h.2 (1 : B)
  -- transfer: IsFreeGroup.commute_iff_exists_zpow and the torsion-free instance
  -- FreeGroup.instHasUniqueRoots via IsMulTorsionFree.zpow_eq_one_iff_right.
  have C (u v : A × B) (hc : Commute u v) :
      ∃ t, ∃ i j : ℤ, u = t ^ i ∧ v = t ^ j := by
    obtain ⟨s, i, j, hi, hj⟩ := IsFreeGroup.commute_iff_exists_zpow.mp (hc.map θ.symm)
    exact ⟨θ s, i, j, by simpa using congrArg θ hi, by simpa using congrArg θ hj⟩
  have T (u : A × B) (hu : u ≠ 1) (m : ℤ) (hm : u ^ m = 1) : m = 0 := by
    have hn : θ.symm u ≠ 1 := by simpa
    have hp : θ.symm u ^ m = 1 := by rw [← map_zpow, hm, map_one]
    let e := (IsFreeGroup.mulEquiv F).symm
    apply (IsMulTorsionFree.zpow_eq_one_iff_right (show e (θ.symm u) ≠ 1 by simpa)).mp
    rw [← map_zpow, hp, map_one]
  -- common-root
  let u : A × B := (a, 1)
  let v : A × B := (1, b)
  have hc : Commute u v := by
    show u * v = v * u
    ext <;> simp [u, v]
  obtain ⟨t, i, j, hi, hj⟩ := C u v hc
  -- common-power
  have hp : u ^ j = v ^ i := calc
    u ^ j = t ^ (i * j) := by rw [hi, zpow_mul]
    _ = v ^ i := by rw [mul_comm, zpow_mul, hj]
  have haj : a ^ j = 1 := by simpa [u, v] using congrArg Prod.fst hp
  have hu : u ^ j = 1 := by ext <;> simp [u, haj]
  -- no-torsion
  have hj0 := T u (by simp [u, ha]) j hu
  rw [hj0, zpow_zero] at hj
  exact hb (congrArg Prod.snd hj)

/-- grp.free.abelian-normal-subgroups-trivial, by the four steps of
grp.free.abelian-normal-subgroups-trivial.proof-a-generator-of-the-subgroup-is-central. -/
theorem abelianNormalTrivial {X : Type*} [Nontrivial X] (N : Subgroup (FreeGroup X)) [N.Normal]
    (hN : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) : N = ⊥ := by
  by_contra hn
  -- cyclic: Subgroup.isFreeGroupOfIsFreeGroup and IsFreeGroup.isCyclic_iff_isMulCommutative.
  have : IsCyclic N := IsFreeGroup.isCyclic_iff_isMulCommutative.mpr
    ⟨⟨fun a b => Subtype.ext (hN a a.property b b.property)⟩⟩
  obtain ⟨d, hd⟩ := IsCyclic.exists_generator (α := N)
  let c : FreeGroup X := d
  have gen (x) (hx : x ∈ N) : ∃ k : ℤ, x = c ^ k := by
    obtain ⟨k, hk⟩ := hd ⟨x, hx⟩
    exact ⟨k, congrArg Subtype.val hk.symm⟩
  have hc : c ≠ 1 := by
    intro he
    apply hn
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨k, hk⟩ := gen x hx
    simp [hk, he]
  -- conjugates: FreeGroup.instHasUniqueRoots via IsMulTorsionFree.zpow_eq_one_iff_right.
  have conjugates (g : FreeGroup X) : ∃ k : ℤ, MulAut.conj g c = c ^ k ∧ k ^ 2 = 1 := by
    obtain ⟨k, hk⟩ := gen _ (Subgroup.Normal.conj_mem c d.property g)
    obtain ⟨l, hl⟩ := gen _ (Subgroup.Normal.conj_mem c d.property g⁻¹)
    change MulAut.conj g c = c ^ k at hk
    change MulAut.conj g⁻¹ c = c ^ l at hl
    have hp : c = c ^ (l * k) := calc
      c = MulAut.conj g⁻¹ (MulAut.conj g c) := by simp [mul_assoc]
      _ = c ^ (l * k) := by rw [hk, map_zpow, hl, zpow_mul]
    have hpow : c ^ (l * k - 1) = 1 := by rw [zpow_sub, zpow_one, ← hp, mul_inv_cancel]
    have hlk : l * k = 1 := sub_eq_zero.mp
      ((IsMulTorsionFree.zpow_eq_one_iff_right hc).mp hpow)
    refine ⟨k, hk, ?_⟩
    rcases Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm k l).trans hlk : k * l = 1) with rfl | rfl <;> norm_num
  -- square-commutes: torsion-freeness and IsFreeGroup.commute_trans.
  have comm (g : FreeGroup X) : Commute g c := by
    obtain ⟨k, hk, hs⟩ := conjugates g
    have hsq : MulAut.conj (g ^ 2) c = c := calc
      _ = MulAut.conj g (MulAut.conj g c) := by rw [sq, map_mul]; rfl
      _ = c ^ (k ^ 2) := by rw [hk, map_zpow, hk, sq, zpow_mul]
      _ = c := by rw [hs, zpow_one]
    have hcomm : Commute (g ^ 2) c := mul_inv_eq_iff_eq_mul.mp hsq
    by_cases hg : g = 1
    · simp [hg]
    have hg2 : g ^ 2 ≠ 1 := by simp [hg]
    exact IsFreeGroup.commute_trans ((Commute.refl g).pow_right 2) hcomm hg2
  -- central: FreeGroup.center_eq_bot_of_nontrivial.
  have hcen : c ∈ Subgroup.center (FreeGroup X) := Subgroup.mem_center_iff.mpr fun g => (comm g).eq
  rw [FreeGroup.center_eq_bot_of_nontrivial] at hcen
  exact hc hcen

end Arche.Lessons.Free.DirectlyIndecomposable
