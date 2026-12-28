import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue2.Torsion
open MeasureTheory Set Real Filter Topology
noncomputable section

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def RightExact (f : A →+ B) (g : B →+ C) :=
  (∀ b, g b = 0 ↔ ∃ a, f a = b) ∧ Function.Surjective g

def K (a : A) := (5:ℕ) • a = 0

-- Exactness and surjectivity on the subgroups killed by five, in ambient coordinates.
def Restricted (f : A →+ B) (g : B →+ C) :=
  (∀ b, K b → (g b = 0 ↔ ∃ a, K a ∧ f a = b)) ∧
  (∀ c, K c → ∃ b, K b ∧ g b = c)

def times (n : ℕ) := n • AddMonoidHom.id ℤ
def red (n : ℕ) := (Int.castRingHom (ZMod n)).toAddMonoidHom

lemma seq (n : ℕ) : RightExact (times n) (red n) := by
  refine ⟨fun b => ?_, ZMod.intCast_surjective⟩
  change (b : ZMod n) = 0 ↔ ∃ a : ℤ, n • a = b
  rw [CharP.intCast_eq_zero_iff (ZMod n) n]
  simp only [nsmul_eq_mul, dvd_def, eq_comm]

lemma kz (x : ℤ) : K x ↔ x = 0 := by simp [K]
lemma k2 : ∀ x : ZMod 2, K x ↔ x = 0 := by unfold K; decide
lemma k5 : ∀ x : ZMod 5, K x := by unfold K; decide

theorem certificate :
    (∀ (f : A →+ B) (x : A), K x → K (f x)) ∧
    (RightExact (times 2) (red 2) ∧ Restricted (times 2) (red 2)) ∧
    (RightExact (times 1) (0 : ℤ →+ Unit) ∧ Restricted (times 1) (0 : ℤ →+ Unit)) ∧
    (RightExact (times 5) (red 5) ∧ ¬ Restricted (times 5) (red 5)) ∧
    (RightExact (0 : Unit →+ ZMod 5) (AddMonoidHom.id _) ∧
      Restricted (0 : Unit →+ ZMod 5) (AddMonoidHom.id _)) := by
  refine ⟨?_, ⟨seq 2, ?_⟩, ⟨?_, ?_⟩, ⟨seq 5, ?_⟩, ?_, ?_⟩
  · intro f x hx
    unfold K at *
    rw [← map_nsmul, hx, map_zero]
  · simp [Restricted,kz,k2]
  · simp [RightExact, times, Function.Surjective]
  · simp [Restricted, kz]
  · intro h
    obtain ⟨x,hx,e⟩ := h.2 1 (k5 1)
    rw [(kz x).mp hx, map_zero] at e
    exact (by decide : (0:ZMod 5) ≠ 1) e
  · simp [RightExact, Function.Surjective,eq_comm]
  · simp [Restricted, K,eq_comm]

end
end Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue2.Torsion
