import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Lessons.Products.ComplementIsTransversalSubgroup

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

theorem certificate [N.Normal] :
    ((∀ g, prodMem N H g) ↔ ∀ g, meets N H g) ∧
    (trivialMeet N H ↔ once N H) ∧
    (( (∀ g, prodMem N H g) ∧ trivialMeet N H) ↔
      ∀ g, ∃! h, h ∈ H ∧ cos N g h) := by
  have cover := forall_congr' (step1 N H)
  refine ⟨cover, step2 N H, ?_⟩
  rw [cover, step2]
  constructor
  · rintro ⟨a,b⟩ g
    obtain ⟨h,hh,c⟩ := a g
    exact ⟨h, ⟨hh,c⟩, fun k hk => b g k h hk.1 hh hk.2 c⟩
  · intro u
    exact ⟨fun g => (u g).exists, fun g _ _ a b c d => (u g).unique ⟨a,c⟩ ⟨b,d⟩⟩

#print axioms certificate
end Arche.Lessons.Products.ComplementIsTransversalSubgroup
