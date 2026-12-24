import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Fintype.Pigeonhole

namespace Arche.Developments.ActionsNFactorialSmallIndex.Check03
open MulAction Subgroup Equiv
variable {G : Type*} [Group G]

def TransitiveImage {X : Type*} (f : G →* Perm X) :=
  ∀ x y : X, ∃ g : G, f g x = y

theorem arbitrary (H : Subgroup G) :
    let f := toPermHom G (G ⧸ H)
    (∀ g : G, g ∈ H.normalCore ↔ ∀ x : G ⧸ H, g • x = x) ∧
    f.ker = H.normalCore ∧ H.normalCore.Normal ∧ H.normalCore ≤ H ∧
    Nonempty ((G ⧸ H.normalCore) ≃* f.range) ∧ TransitiveImage f := by
  intro f
  have s1 (g : G) : g ∈ H.normalCore ↔ ∀ x : G ⧸ H, g • x = x := by
    rw [QuotientGroup.forall_mk]
    have fix (a : G) : g • (a : G ⧸ H) = ↑a ↔ a⁻¹ * g * a ∈ H := by
      change ((↑(g*a) : G ⧸ H) = ↑a) ↔ _
      rw [eq_comm, QuotientGroup.eq, mul_assoc]
    simp only [fix]
    exact ⟨fun h a => by simpa using h a⁻¹, fun h a => by simpa using h a⁻¹⟩
  have s2 : f.ker = H.normalCore := by
    ext g
    rw [MonoidHom.mem_ker, Perm.ext_iff, s1]
    rfl
  have s3 : H.normalCore.Normal := s2 ▸ f.normal_ker
  refine ⟨s1, s2, s3, H.normalCore_le, ?_, ?_⟩
  · -- s4
    exact ⟨(QuotientGroup.quotientMulEquivOfEq s2.symm).trans
      (QuotientGroup.quotientKerEquivRange f)⟩
  · intro x y
    exact exists_smul_eq G x y

def Numbered (H : Subgroup G) (n : ℕ) :=
  ∃ (b : (G ⧸ H) ≃ Fin n) (ψ : G →* Perm (Fin n)),
    (∀ g x, ψ g (b x) = b (g • x)) ∧ ψ.ker = H.normalCore ∧ TransitiveImage ψ ∧
    Nonempty ((G ⧸ H.normalCore) ≃* ψ.range) ∧ H.normalCore.index = Nat.card ψ.range

theorem numbered (H : Subgroup G) [H.FiniteIndex] {n : ℕ} (hn : H.index = n) :
    Numbered H n := by
  -- s5
  classical
  obtain ⟨_, hk, _, _, _, ht⟩ := arbitrary H
  let f := toPermHom G (G ⧸ H)
  let _ := Fintype.ofFinite (G ⧸ H)
  let b := Fintype.equivFinOfCardEq (α := G ⧸ H) (show Fintype.card (G ⧸ H) = n by
    rw [← Nat.card_eq_fintype_card]; exact hn)
  let ψ : G →* Perm (Fin n) :=
    { toFun := fun g => b.permCongr (f g)
      map_one' := by ext i; simp
      map_mul' := by intros; ext i; simp }
  have eq (g : G) (x : G ⧸ H) : ψ g (b x) = b (g • x) := by
    change b (f g (b.symm (b x))) = _
    rw [b.symm_apply_apply]; rfl
  have ker : ψ.ker = H.normalCore := by
    rw [← hk]
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← map_one ψ, ← map_one (toPermHom G (G ⧸ H))]
    exact b.permCongr.injective.eq_iff
  refine ⟨b, ψ, eq, ker, ?_, ?_, by rw [← ker, index_ker]⟩
  · intro i j
    obtain ⟨x,rfl⟩ := b.surjective i
    obtain ⟨y,rfl⟩ := b.surjective j
    obtain ⟨g,hg⟩ := ht x y
    exact ⟨g, (eq g x).trans (congrArg b hg)⟩
  · exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivRange ψ)⟩

theorem certificate (H : Subgroup G) :
    let f := toPermHom G (G ⧸ H)
    (∀ g : G, g ∈ H.normalCore ↔ ∀ x : G ⧸ H, g • x = x) ∧
    f.ker = H.normalCore ∧ H.normalCore.Normal ∧ H.normalCore ≤ H ∧
    Nonempty ((G ⧸ H.normalCore) ≃* f.range) ∧ TransitiveImage f ∧
    (H.FiniteIndex → Numbered H H.index ∧ H.normalCore.FiniteIndex ∧
      H.index ∣ H.normalCore.index ∧ H.normalCore.index ∣ H.index.factorial ∧
      H.normalCore.relIndex H ∣ (H.index - 1).factorial) := by
  obtain ⟨a,b,c,d,e,t⟩ := arbitrary H
  refine ⟨a,b,c,d,e,t,fun hi => ?_⟩
  have s5 := numbered H rfl
  obtain ⟨_, ψ, _, _, _, _, h⟩ := numbered H rfl
  have s6 : H.normalCore.index ∣ H.index.factorial := by
    rw [h]
    simpa only [Nat.card_perm, Nat.card_fin] using card_subgroup_dvd_card ψ.range
  have s7 := relIndex_mul_index d
  refine ⟨s5, ⟨ne_zero_of_dvd_ne_zero (Nat.factorial_pos _).ne' s6⟩,
    dvd_of_mul_left_eq _ s7, s6, ?_⟩
  -- s8
  apply Nat.dvd_of_mul_dvd_mul_left H.index_pos
  rwa [mul_comm H.index, s7, Nat.mul_factorial_pred H.index_pos.ne']

#print axioms certificate
end Arche.Developments.ActionsNFactorialSmallIndex.Check03
