import Arche.Lessons.Rings.GaussianAxes

namespace Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity2.Norms
open Arche.Gauss

def signs (a b : ℤ) : Finset GaussianInt :=
  {⟨a,b⟩,⟨-a,b⟩,⟨a,-b⟩,⟨-a,-b⟩}

def axesAt (a : ℤ) : Finset GaussianInt :=
  {⟨a,0⟩,⟨-a,0⟩,⟨0,a⟩,⟨0,-a⟩}

def shell (n : ℕ) : Finset GaussianInt :=
  let t := Finset.Icc (-5 : ℤ) 5
  ((t ×ˢ t).image fun q => (⟨q.1,q.2⟩ : GaussianInt)).filter fun z => N z = n

lemma exhaustive {n : ℕ} (hn : n ≤ 25) : (shell n : Set GaussianInt) = {z | N z = n} := by
  ext z
  simp only [Finset.mem_coe, shell, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq]
  refine ⟨And.right,fun h => ⟨⟨(z.re,z.im),?_,rfl⟩,h⟩⟩
  rw [normFormula] at h
  have a : z.re.natAbs < 6 := by nlinarith
  have b : z.im.natAbs < 6 := by nlinarith
  dsimp only
  omega

set_option maxHeartbeats 1000000 in
private lemma list :
    shell 2 = signs 1 1 ∧ shell 5 = signs 2 1 ∪ signs 1 2 ∧ shell 9 = axesAt 3 ∧
    shell 25 = axesAt 5 ∪ signs 3 4 ∪ signs 4 3 := by
  decide +kernel

private lemma on {n : ℕ} {z : GaussianInt} (h : z ∈ axesAt n) :
    Prime z ↔ n.Prime ∧ n % 4 = 3 := by
  have e : Associated (n : GaussianInt) z := by
    rw [onAxis]
    simpa [axesAt] using h
  exact ⟨fun hz => (castPrime n).mp (e.symm.prime hz), fun hn => e.prime ((castPrime n).mpr hn)⟩

def stones (n : ℕ) : Set GaussianInt := {z | N z = n ∧ Prime z}

private lemma good {n : ℕ} (hn : n ≤ 25) (hp : n.Prime) :
    stones n = (shell n : Set GaussianInt) := by
  rw [exhaustive hn]
  exact Set.ext fun z => ⟨And.left, fun h => ⟨h,normPrime ((show N z = n from h).symm ▸ hp)⟩⟩

theorem primes_of_a_norm :
    (stones 2).ncard = 4 ∧ (stones 5).ncard = 8 ∧
    (stones 9).ncard = 4 ∧ (stones 25).ncard = 0 ∧
    stones 2 = ↑(signs 1 1) ∧ stones 5 = ↑(signs 2 1 ∪ signs 1 2) ∧
    stones 9 = ↑(axesAt 3) ∧ {z : GaussianInt | N z = 9} = ↑(axesAt 3) ∧
    {z : GaussianInt | N z = 25} = ↑(axesAt 5 ∪ signs 3 4 ∪ signs 4 3) ∧
    stones 25 = ∅ ∧ 5 % 4 = 1 ∧ ¬ Nat.Prime 25 := by
  have e₂ := (good (by decide) Nat.prime_two).trans (congrArg (fun s : Finset GaussianInt => (s : Set GaussianInt)) list.1)
  have e₅ := (good (by decide) Nat.prime_five).trans (congrArg (fun s : Finset GaussianInt => (s : Set GaussianInt)) list.2.1)
  have e₉ : {z : GaussianInt | N z = 9} = ↑(axesAt 3) := by
    rw [← exhaustive (by decide), list.2.2.1]
  have e₂₅ : {z : GaussianInt | N z = 25} = ↑(axesAt 5 ∪ signs 3 4 ∪ signs 4 3) := by
    rw [← exhaustive (by decide), list.2.2.2]
  have p₉ : stones 9 = ↑(axesAt 3) := by
    rw [← e₉]
    exact Set.ext fun z => ⟨And.left,fun h => ⟨h,(on (n := 3)
      (show z ∈ (↑(axesAt 3) : Set GaussianInt) from by rw [← e₉]; exact h)).mpr (by decide)⟩⟩
  have p₂₅ : stones 25 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz,hp⟩
    by_cases ax : Axis z
    · have m : z ∈ axesAt 5 ∪ signs 3 4 ∪ signs 4 3 := by
        change z ∈ (↑(axesAt 5 ∪ signs 3 4 ∪ signs 4 3) : Set GaussianInt)
        rw [← e₂₅]; exact hz
      have a : z ∈ axesAt 5 := by
        simp only [Finset.mem_union] at m
        rcases m with (m|m)|m
        · exact m
        all_goals simp only [signs, Finset.mem_insert, Finset.mem_singleton] at m
        all_goals rcases m with rfl|rfl|rfl|rfl <;> norm_num [Axis] at ax
      exact (by decide : ¬ (Nat.Prime 5 ∧ 5 % 4 = 3)) ((on (n := 5) a).mp hp)
    have := (offAxis ax).mp hp
    rw [hz] at this
    exact (by decide : ¬ Nat.Prime 25) this
  refine ⟨?_,?_,?_,?_,e₂,e₅,p₉,e₉,e₂₅,p₂₅,by decide,by decide⟩
  · rw [e₂,Set.ncard_coe_finset]; decide
  · rw [e₅,Set.ncard_coe_finset]; decide
  · rw [p₉,Set.ncard_coe_finset]; decide
  · rw [p₂₅,Set.ncard_empty]

end Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity2.Norms
