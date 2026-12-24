import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.ProductsComplementTransversalSubgroup.Check03

set_option maxHeartbeats 2000000

variable {G : Type*} [Group G] (N H : Subgroup G)

def prodMem (g : G) := ∃ n ∈ N, ∃ h ∈ H, n * h = g
def cos (g h : G) := h * g⁻¹ ∈ N
def meets (g : G) := ∃ h ∈ H, cos N g h
def once := ∀ g h k : G, h ∈ H → k ∈ H → cos N g h → cos N g k → h = k
def trivialMeet := ∀ m ∈ N, m ∈ H → m = (1 : G)

theorem step1 (g : G) : prodMem N H g ↔ meets N H g := by
  constructor
  · rintro ⟨n, hn, h, hh, rfl⟩
    exact ⟨h, hh, by simpa [cos, mul_assoc] using N.inv_mem hn⟩
  · rintro ⟨h, hh, hm⟩
    exact ⟨_, N.inv_mem hm, h, hh, by simp [mul_assoc]⟩

theorem same (h k : G) : (∃ g, cos N g h ∧ cos N g k) ↔ k * h⁻¹ ∈ N := by
  constructor
  · rintro ⟨g, a, b⟩
    simpa [mul_assoc] using N.mul_mem b (N.inv_mem a)
  · exact fun a => ⟨h, by simp [cos], a⟩

theorem step2 : trivialMeet N H ↔ once N H := by
  constructor
  · intro ht g h k hh hk a b
    exact (mul_inv_eq_one.mp (ht _ ((same N h k).mp ⟨g,a,b⟩)
      (H.mul_mem hk (H.inv_mem hh)))).symm
  · intro hu m mn mh
    exact hu 1 m 1 mh H.one_mem (by simpa [cos] using mn) (by simp [cos])

-- Additive counterexamples. A and B are complementary in Z/6.
abbrev Z := ZMod 6
def A : Finset Z := {0,3}
def B : Finset Z := {0,2,4}
def fibre (g : Z) := Finset.univ.filter fun h => h - g ∈ A

theorem certificate [N.Normal] :
    (∀ g, prodMem N H g ↔ meets N H g) ∧
    ((∀ g, meets N H g) ↔ ∀ g, prodMem N H g) ∧
    (∀ h k, (∃ g, cos N g h ∧ cos N g k) ↔ k * h⁻¹ ∈ N) ∧
    (once N H ↔ trivialMeet N H) ∧
    (0 ∈ A ∧ 0 ∈ B ∧ (∀ x ∈ A, ∀ y ∈ A, x-y ∈ A) ∧
      (∀ x ∈ B, ∀ y ∈ B, x-y ∈ B)) ∧
    (2 ∈ B ∧ fibre 2 ∩ A = ∅ ∧ 0 ∈ B ∧ 0 ∉ fibre 2) ∧
    (∀ g, (fibre g ∩ B).card = 1) ∧ B ≠ Finset.univ ∧ B ≠ A ∧
    (4 ∈ B ∧ 0 ∉ fibre 2 ∧ 4 ∉ fibre 2 ∧ 2 + 4 ∈ A ∧ 0 ∈ A) ∧
    (A ×ˢ B).image (fun p => p.1+p.2) = Finset.univ ∧
    (A ∩ ({0} : Finset Z) = {0} ∧ 0 ∉ fibre 2 ∧ 2 ∉ A ∧
      ∀ g, (fibre g ∩ {0}).card ≤ 1) := by
  refine ⟨step1 N H, (forall_congr' (step1 N H)).symm, same N, (step2 N H).symm, ?_⟩
  decide

#print axioms certificate
end Arche.Developments.ProductsComplementTransversalSubgroup.Check03
