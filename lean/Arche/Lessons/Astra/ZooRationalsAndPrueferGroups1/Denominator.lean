import Mathlib

namespace Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Denominator

open AddSubgroup
noncomputable section


variable {ι : Type*} [Fintype ι]

lemma integers (a : ι → ℤ) :
    AddSubgroup.closure (Set.range a) = zmultiples (Finset.univ.gcd a) := by
  apply le_antisymm
  · rw [closure_le]
    rintro _ ⟨i,rfl⟩
    exact Int.mem_zmultiples_iff.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  · rw [zmultiples_le]
    obtain ⟨z,hz⟩ := Finset.gcd_eq_sum_mul Finset.univ a
    rw [hz]
    apply AddSubgroup.sum_mem
    intro i _
    simpa [zsmul_eq_mul,mul_comm] using (AddSubgroup.closure (Set.range a)).zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) (z i)

def divide (b : ℕ) : ℤ →+ ℚ where
  toFun n := (n : ℚ) / b
  map_zero' := by simp
  map_add' := by intros; simp [add_div]

lemma scale (b : ℕ) (hb : 0 < b) :
    Function.Injective (divide b) ∧ (divide b).range = zmultiples (1/(b : ℚ)) := by
  constructor
  · intro i j h
    change (i : ℚ)/b = (j : ℚ)/b at h
    exact_mod_cast div_left_inj₀ (by exact_mod_cast hb.ne' : (b : ℚ) ≠ 0) |>.mp h
  · ext r
    rw [AddMonoidHom.mem_range,mem_zmultiples_iff]
    apply exists_congr
    intro z
    rw [zsmul_eq_mul,mul_one_div]
    rfl

lemma common (a : ι → ℤ) (b : ℕ) (hb : 0 < b) :
    let H := AddSubgroup.closure (Set.range fun i => (a i : ℚ)/b)
    H ≤ zmultiples (1/(b : ℚ)) ∧ IsAddCyclic H ∧
      H = zmultiples ((Finset.univ.gcd a : ℤ) / (b : ℚ)) := by
  intro H
  have sub : H ≤ zmultiples (1/(b : ℚ)) := by
    rw [← (scale b hb).2]
    rw [closure_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨a i,rfl⟩
  refine ⟨sub,isAddCyclic_of_le sub,?_⟩
  change AddSubgroup.closure (Set.range (divide b ∘ a)) = _
  rw [Set.range_comp,← AddMonoidHom.map_closure,integers,AddMonoidHom.map_zmultiples]
  rfl

def num (a : ι → ℤ) (b : ι → ℕ) (i : ι) := a i * (((∏ j, b j) / b i : ℕ) : ℤ)

theorem many (a : ι → ℤ) (b : ι → ℕ) (hb : ∀ i, 0 < b i) :
    let B := ∏ i, b i
    let H := AddSubgroup.closure (Set.range fun i => (a i : ℚ) / b i)
    H ≤ zmultiples (1/(B : ℚ)) ∧ IsAddCyclic H ∧
      H = zmultiples ((Finset.univ.gcd (num a b) : ℤ) / (B : ℚ)) := by
  have hB : 0 < ∏ i, b i := Finset.prod_pos (fun i _ => hb i)
  have eq : (fun i => (a i : ℚ) / b i) =
      fun i => (num a b i : ℚ) / (↑(∏ j, b j) : ℚ) := by
    funext i
    have hi : (b i : ℚ) ≠ 0 := by exact_mod_cast (hb i).ne'
    rw [num,Int.cast_mul,Int.cast_natCast,Nat.cast_div (Finset.dvd_prod_of_mem b
      (Finset.mem_univ i)) hi]
    have ne : (↑(∏ j, b j) : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
    field_simp
  rw [eq]
  exact common _ _ hB

theorem two (a c : ℤ) (b d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    AddSubgroup.closure ({(a : ℚ)/b,(c : ℚ)/d} : Set ℚ) =
      zmultiples ((gcd (a*(d : ℤ)) ((b : ℤ)*c) : ℤ) / ((b : ℚ)*d)) := by
  let z : Fin 2 → ℤ := ![a*d,b*c]
  have h := (common z (b*d) (Nat.mul_pos hb hd)).2.2
  have hg : Finset.univ.gcd z = gcd (a*(d : ℤ)) ((b : ℤ)*c) := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0,1} by decide,Finset.gcd_insert,
      Finset.gcd_singleton,← gcd_zero_right,← gcd_assoc,gcd_zero_right,normalize_gcd]
    rfl
  have hr : Set.range (fun i => (z i : ℚ) / (↑(b*d) : ℚ)) =
      {(a : ℚ)/b,(c : ℚ)/d} := by
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    ext x; rw [Set.mem_range,Fin.exists_fin_two]
    simp [z,eq_comm,mul_div_mul_right _ _ hd',mul_div_mul_left _ _ hb']
  rw [hr,hg,Nat.cast_mul] at h
  exact h


theorem certificate :
    (∀ {ι : Type*} [Fintype ι] (a : ι → ℤ) (b : ι → ℕ), (∀ i, 0 < b i) →
      let B := ∏ i, b i
      let H := AddSubgroup.closure (Set.range fun i => (a i : ℚ) / b i)
      H ≤ zmultiples (1/(B : ℚ)) ∧ IsAddCyclic H ∧
        H = zmultiples ((Finset.univ.gcd (num a b) : ℤ) / (B : ℚ))) ∧
    (∀ (a c : ℤ) (b d : ℕ), 0 < b → 0 < d →
      AddSubgroup.closure ({(a : ℚ)/b,(c : ℚ)/d} : Set ℚ) =
        zmultiples ((gcd (a*(d : ℤ)) ((b : ℤ)*c) : ℤ) / ((b : ℚ)*d))) ∧
    (∀ {ι : Type*} [Fintype ι] (b : ι → ℕ),
      Finset.univ.gcd (num (fun _ => 0) b) = 0) :=
  ⟨@many,two,fun _ => Finset.gcd_eq_zero_iff.mpr (by simp [num])⟩

end
end Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Denominator
