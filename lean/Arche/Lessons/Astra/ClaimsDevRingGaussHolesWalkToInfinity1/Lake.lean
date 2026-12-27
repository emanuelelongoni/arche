import Arche.Lessons.Rings.GaussianAxes

namespace Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity1.Lake
open Arche.Gauss

def congruences (w : G) : Prop := 1+i ∣ w ∧ 2+i ∣ w+1 ∧ 3 ∣ w+i

lemma composite (x y : G) (h : N x ≠ 1) (k : N y ≠ 1) : ¬ Prime (x*y) :=
  fun p => (p.irreducible.isUnit_or_isUnit rfl).elim (fun u => h (unit.mpr u))
    (fun u => k (unit.mpr u))

theorem second :
    let w := -3-i
    let v := 8*i
    congruences w ∧ ¬ Prime w ∧ Prime (w+1) ∧ Prime (w+i) ∧
    congruences v ∧ ¬ Prime v ∧ ¬ Prime (v+1) ∧ ¬ Prime (v+i) := by
  refine ⟨⟨⟨⟨-2,1⟩,rfl⟩,⟨-1,rfl⟩,⟨-1,rfl⟩⟩,?_,?_,?_,
    ⟨⟨⟨4,4⟩,rfl⟩,⟨⟨2,3⟩,rfl⟩,⟨⟨0,3⟩,rfl⟩⟩,?_,?_,?_⟩
  · exact composite (1+i) ⟨-2,1⟩ (by decide) (by decide)
  · exact normPrime (by decide : Nat.Prime 5)
  · have h : Prime (3:G) := (castPrime 3).mpr (by decide)
    exact (unitPrime (-1) 3 (by simp)).mpr h
  · exact composite (1+i) ⟨4,4⟩ (by decide) (by decide)
  · exact composite (2+i) ⟨2,3⟩ (by decide) (by decide)
  · exact composite 3 ⟨0,3⟩ (by decide) (by decide)

def away (z : G) : Prop := z ≠ 1+i ∧ z ≠ 1-i ∧ z ≠ -1+i ∧ z ≠ -1-i

lemma parity (z : G) : Even (N z) ↔ Even (z.re+z.im) := by
  rw [normFormula,Nat.even_add,Int.even_add]
  simp [Nat.even_pow]

lemma odd_sum (z : G) (h : Prime z) (a : away z) : ¬ Even (z.re + z.im) := by
  by_cases x : Axis z
  · obtain ⟨p,_,m,t⟩ := (axes z x).mp h
    rcases (onAxis p z).mp t with rfl|rfl|rfl|rfl <;> simp only [Int.even_iff] <;>
      omega
  rw [← parity]
  intro e
  have p := (offAxis x).mp h
  have eq := p.eq_two_or_odd.resolve_right (by simpa using Nat.even_iff.mp e)
  rw [normFormula] at eq
  have s : z.re.natAbs ≤ 1 := by nlinarith
  have t : z.im.natAbs ≤ 1 := by nlinarith
  obtain ⟨u,v⟩ := z
  change u.natAbs ≤ 1 at s
  change v.natAbs ≤ 1 at t
  change ¬ (u = 0 ∨ v = 0) at x
  change (⟨u,v⟩:G) ≠ ⟨1,1⟩ ∧ (⟨u,v⟩:G) ≠ ⟨1,-1⟩ ∧
    (⟨u,v⟩:G) ≠ ⟨-1,1⟩ ∧ (⟨u,v⟩:G) ≠ ⟨-1,-1⟩ at a
  simp only [ne_eq,Zsqrtd.mk.injEq] at a
  omega

theorem third :
    ¬ Prime (⟨20,5⟩ : G) ∧ ¬ Prime (⟨21,5⟩ : G) ∧ ¬ Prime (⟨19,5⟩ : G) ∧
    ¬ Prime (⟨20,6⟩ : G) ∧ ¬ Prime (⟨20,4⟩ : G) ∧
    (∀ z : G, Prime z → away z → (Odd z.re ↔ ¬ Odd z.im)) ∧
    ∀ z w : G, Prime z → away z → Prime w → away w → Even (N (z-w)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [offAxis (by unfold Axis; decide)]; norm_num [normFormula]
  · rw [offAxis (by unfold Axis; decide)]; norm_num [normFormula]
  · rw [offAxis (by unfold Axis; decide)]; norm_num [normFormula]
  · rw [offAxis (by unfold Axis; decide)]; norm_num [normFormula]
  · rw [offAxis (by unfold Axis; decide)]; norm_num [normFormula]
  · intro z hz a
    have g := odd_sum z hz a
    rw [Int.even_add] at g
    simp only [← Int.not_even_iff_odd]
    tauto
  · intro z w hz a hw b
    rw [parity]
    change Even (z.re-w.re+(z.im-w.im))
    rw [sub_add_sub_comm,Int.even_sub]
    exact iff_of_false (odd_sum z hz a) (odd_sum w hw b)

end Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity1.Lake
