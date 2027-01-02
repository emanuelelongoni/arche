import Mathlib

namespace Arche.Lessons.Astra.NilpotentStabilityGroups1.Shared

structure Chain (G : Type*) [Group G] (n : ℕ) where
  term : ℕ → Subgroup G
  start : term 0 = ⊤
  stop : ∀ i, n ≤ i → term i = ⊥
  desc : Antitone term

namespace Chain
variable {G : Type*} [Group G] {n : ℕ} (C : Chain G n)

def moves (a : MulAut G) : Prop := ∀ i, ∀ x ∈ C.term i, x⁻¹ * a x ∈ C.term (i+1)

lemma into {a : MulAut G} (h : C.moves a) (i : ℕ) {x : G} (hx : x ∈ C.term i) :
    a x ∈ C.term i := by
  simpa using (C.term i).mul_mem hx (C.desc (Nat.le_succ i) (h i x hx))

lemma onto {a : MulAut G} (h : C.moves a) (i : ℕ) (x : G) (hx : x ∈ C.term i) :
    ∃ y ∈ C.term i, a y = x := by
  by_cases hi : n ≤ i
  · rw [C.stop i hi,Subgroup.mem_bot] at hx
    exact ⟨1,(C.term i).one_mem,(map_one a).trans hx.symm⟩
  obtain ⟨w,hw,e⟩ := onto h (i+1) _ (h i x hx)
  exact ⟨x*w⁻¹,(C.term i).mul_mem hx ((C.term i).inv_mem (C.desc (Nat.le_succ i) hw)),
    by rw [map_mul,map_inv,e]; group⟩
termination_by n-i
decreasing_by omega

def stab : Subgroup (MulAut G) where
  carrier := {a | C.moves a}
  one_mem' := by intro i x _; change x⁻¹*x ∈ _; simp
  mul_mem' := by
    intro a b ha hb i x hx
    have m := (C.term (i+1)).mul_mem (hb i x hx) (ha i (b x) (C.into hb i hx))
    rw [← mul_assoc, mul_inv_cancel_right] at m
    exact m
  inv_mem' := by
    intro a ha i x hx
    obtain ⟨y,hy,rfl⟩ := C.onto ha i x hx
    simpa using (C.term (i+1)).inv_mem (ha i y hy)

lemma preserve {a : MulAut G} (ha : a ∈ C.stab) (i : ℕ) {x : G} (hx : x ∈ C.term i) :
    a x ∈ C.term i := C.into ha i hx

end Chain
end Arche.Lessons.Astra.NilpotentStabilityGroups1.Shared
