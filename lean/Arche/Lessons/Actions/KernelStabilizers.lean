import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Lessons.Actions.KernelStabilizers
open MulAction
variable {G : Type*} [Group G]

variable {X : Type*} [MulAction G X]

lemma member (g : G) : g ∈ (toPermHom G X).ker ↔ ∀ y : X, g • y = y := by
  rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff]
  rfl

lemma onOrbit (x : X) (g : G) :
    g ∈ (stabilizer G x).normalCore ↔ ∀ a : G, g • (a • x) = a • x := by
  constructor
  · intro h a
    have e : (a⁻¹*g*(a⁻¹)⁻¹) • x = x := h a⁻¹
    simpa [mul_smul] using congrArg (a • ·) e
  · intro h b
    change (b*g*b⁻¹) • x = x
    rw [mul_smul, mul_smul, h, smul_inv_smul]

lemma transCore (x : X) (tr : ∀ y : X, ∃ a : G, a • x = y) :
    (toPermHom G X).ker = (stabilizer G x).normalCore := by
  ext g
  rw [member, onOrbit]
  exact ⟨fun h a => h _, fun h y => by obtain ⟨a,rfl⟩ := tr y; exact h a⟩

theorem unwind (G X : Type*) [Group G] [MulAction G X] :
    (toPermHom G X).ker = ⨅ x : X, stabilizer G x ∧ (toPermHom G X).ker.Normal := by
  -- s2 uses the kernel instance.
  refine ⟨?_, inferInstance⟩
  ext g
  rw [member, Subgroup.mem_iInf] -- s1
  rfl

theorem direct (G X : Type*) [Group G] [MulAction G X] :
    (toPermHom G X).ker = ⨅ x : X, stabilizer G x ∧ (toPermHom G X).ker.Normal := by
  have s1 : (toPermHom G X).ker = ⨅ x : X, stabilizer G x := by
    ext g
    rw [member, Subgroup.mem_iInf]
    rfl
  let s2 : Subgroup G := {
    carrier := {g | ∀ x : X, g • x = x}
    one_mem' := one_smul G
    mul_mem' := fun {g h} hg hh x => by rw [mul_smul, hh x, hg x]
    inv_mem' := fun {g} hg x => by
      exact (congrArg (g⁻¹ • ·) (hg x).symm).trans (inv_smul_smul g x) }
  have eq : (toPermHom G X).ker = s2 := Subgroup.ext fun g => member g
  refine ⟨s1, eq.symm ▸ (show s2.Normal from ?_)⟩
  constructor
  intro k hk g x -- s3
  rw [mul_smul, mul_smul, hk _, smul_inv_smul]

abbrev S := Equiv.Perm (Fin 3)
local instance four : MulAction S (Option (Fin 3)) where
  smul g := Option.map g
  one_smul x := by cases x <;> rfl
  mul_smul g h x := by cases x <;> rfl

theorem transitive (G X : Type*) [Group G] [MulAction G X] :
    let K := (toPermHom G X).ker
    K.Normal ∧ (∀ y : X, K ≤ stabilizer G y) ∧
    (∀ N : Subgroup G, N.Normal → (∀ y : X, N ≤ stabilizer G y) → N ≤ K) ∧
    (∀ x : X, K ≤ (stabilizer G x).normalCore) ∧
    (∀ x : X, (∀ y : X, ∃ a : G, a • x = y) →
      K = (stabilizer G x).normalCore ∧
      (∀ N : Subgroup G, N.Normal → N ≤ stabilizer G x → N ≤ K) ∧
      (K = ⊥ ↔ ∀ N : Subgroup G, N.Normal → N ≤ stabilizer G x → N = ⊥)) ∧
    (toPermHom S (Option (Fin 3))).ker = ⊥ ∧
    (stabilizer S (none : Option (Fin 3))).normalCore = ⊤ ∧ (⊥ : Subgroup S) ≠ ⊤ := by
  intro K
  obtain ⟨s1,hn⟩ := unwind G X
  have le : ∀ y : X, K ≤ stabilizer G y := fun y => s1.le.trans (iInf_le _ y)
  -- s2 onOrbit, s5 intersection inclusions
  refine ⟨hn, le, fun N _ h => (le_iInf h).trans s1.ge,
    fun x g hg => (onOrbit x g).mpr fun _ => (member g).mp hg _, ?_, ?_, ?_, bot_ne_top⟩
  · intro x tr
    have s3 := transCore x tr
    have largest (N : Subgroup G) (_hn : N.Normal) (sub : N ≤ stabilizer G x) : N ≤ K :=
      (Subgroup.normal_le_normalCore.mpr sub).trans s3.ge
    refine ⟨s3, largest, ?_, fun h => h K hn (le x)⟩
    intro h N hn' sub -- s4
    exact bot_unique ((largest N hn' sub).trans h.le)
  · apply bot_unique -- s6
    intro g hg
    exact Equiv.ext fun i => Option.some.inj ((member g).mp hg (some i))
  · exact top_unique fun _ _ _ => rfl

end Arche.Lessons.Actions.KernelStabilizers
