import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand1.Counting
noncomputable section

def Depends {X Y : Type*} (f : X → Y) (r : X → Bool) :=
  ∀ x y, f x = f y → r x = r y

theorem ways {X Y : Type*} [Finite X] (f : X → Y) :
    Nat.card {r : X → Bool // Depends f r} = 2 ^ Nat.card (Set.range f) := by
  classical
  let g : X → Set.range f := Set.rangeFactorization f
  have hg : Function.Surjective g := Set.rangeFactorization_surjective
  let e : (Set.range f → Bool) → {r : X → Bool // Depends f r} :=
    fun h => ⟨h ∘ g, fun _ _ he => congrArg h (Subtype.ext he)⟩
  have bij : Function.Bijective e := by
    constructor
    · intro a b he
      funext y
      obtain ⟨x,rfl⟩ := hg y
      exact congrFun (congrArg Subtype.val he) x
    · intro r
      refine ⟨fun y => r.val (Function.surjInv hg y), Subtype.ext (funext fun x => ?_)⟩
      exact r.property _ _ (congrArg Subtype.val (Function.surjInv_eq hg (g x)))
  rw [← Nat.card_congr (Equiv.ofBijective e bij), Nat.card_fun]
  simp

abbrev Triple := (ℕ × ℕ) × ℕ
def triples (n : ℕ) :=
  let s := Finset.range (n+1)
  ((s ×ˢ s) ×ˢ s).filter fun x => x.1.1 + x.1.2 + x.2 ≤ n

lemma mem (q : Triple) (n : ℕ) :
    q ∈ triples n ↔ q.1.1 + q.1.2 + q.2 ≤ n := by
  simp [triples]
  omega

lemma small : (triples 2).card = 10 ∧ (triples 3).card = 20 := by decide

def extra (n : ℕ) := (triples n).filter fun q => q.2 ≠ 0

lemma mono : Monotone extra := by
  intro a b h q hq
  simp only [extra, Finset.mem_filter, mem] at hq ⊢
  exact ⟨hq.1.trans h,hq.2⟩

lemma ten : (extra 3).card = 10 := by decide

end
end Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand1.Counting
