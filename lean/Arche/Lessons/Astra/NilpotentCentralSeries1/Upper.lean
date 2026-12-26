import Mathlib
import Arche.Lessons.Nilpotent.CentralModuloN


namespace Arche.Lessons.Astra.NilpotentCentralSeries1.Upper

open Subgroup Arche.Lessons.Nilpotent.CentralModuloN
open QuotientGroup
local notation "Z" => upperCentralSeries
variable {G : Type*} [Group G]

lemma pre (i : ℕ) : Z G (i+1) =
    (center (G ⧸ Z G i)).comap (mk' (Z G i)) :=
  upperCentralSeriesStep_eq_comap_center (Z G i)

/-- Use the reading's commutator convention. -/
lemma test (i : ℕ) (x : G) : x ∈ Z G (i+1) ↔
    ∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ Z G i := by
  rw [pre,mem_comap]
  exact coset_central_iff _ _

lemma shift (k i : ℕ) (x : G) :
    mk' (Z G k) x ∈ Z (G ⧸ Z G k) i ↔ x ∈ Z G (i+k) := by
  induction i generalizing x with
  | zero =>
    rw [upperCentralSeries_zero, mem_bot, zero_add]
    exact QuotientGroup.eq_one_iff _
  | succ i ih =>
    rw [Nat.succ_add, test, test]
    constructor
    · intro h g
      apply (ih _).mp
      simpa only [map_mul,map_inv] using h (mk' (Z G k) g)
    · intro h y
      obtain ⟨g,rfl⟩ := mk'_surjective (Z G k) y
      simpa only [map_mul,map_inv] using (ih _).mpr (h g)

theorem certificate (G : Type*) [Group G] :
    Z G 0 = ⊥ ∧ Z G 1 = center G ∧
    (∀ i, (Z G i).Normal ∧ Z G i ≤ Z G (i+1) ∧
      Z G (i+1) = (center (G ⧸ Z G i)).comap (mk' (Z G i)) ∧
      (Z G (i+1)).map (mk' (Z G i)) = center (G ⧸ Z G i) ∧
      (∀ x : G, x ∈ Z G (i+1) ↔ ∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ Z G i) ∧
      ⁅Z G (i+1), (⊤ : Subgroup G)⁆ ≤ Z G i) ∧
    (∀ i k, Z (G ⧸ Z G k) i = (Z G (i+k)).map (mk' (Z G k))) ∧
    (∀ k, Z G k = Z G (k+1) → ∀ i ≥ k, Z G i = Z G k) := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · ext x
    rw [show 1 = 0+1 from rfl, test, mem_center_iff]
    refine forall_congr' fun g => ?_
    rw [upperCentralSeries_zero,mem_bot,
      show x⁻¹ * g⁻¹ * x * g = (g*x)⁻¹ * (x*g) by group, inv_mul_eq_one]
  · intro i
    have normal (n : ℕ) : (Z G n).Normal := by
      cases n with
      | zero => rw [upperCentralSeries_zero]; infer_instance
      | succ n => rw [pre]; infer_instance
    refine ⟨normal i,?_,pre i,?_,test i,(commutator_top_le_iff _ _).mpr
      (fun x hx => (test i x).mp hx)⟩
    · intro x hx
      rw [pre,mem_comap,coe_mk',(QuotientGroup.eq_one_iff _).mpr hx]
      exact one_mem _
    · rw [pre]
      ext y
      obtain ⟨x,rfl⟩ := mk'_surjective (Z G i) y
      exact ⟨fun ⟨a,ha,e⟩ => e ▸ (mem_comap.mp ha),fun h => ⟨x,h,rfl⟩⟩
  · intro i k
    ext y
    constructor
    · obtain ⟨x,rfl⟩ := mk'_surjective (Z G k) y
      exact fun h => ⟨x,(shift k i x).mp h,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact (shift k i x).mpr hx
  · intro k h i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i _ ih =>
      calc
        Z G (i+1) = Z G (k+1) := by ext x; rw [test,test,ih]
        _ = Z G k := h.symm

end Arche.Lessons.Astra.NilpotentCentralSeries1.Upper
