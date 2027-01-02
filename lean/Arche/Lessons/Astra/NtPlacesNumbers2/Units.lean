import Arche.Lessons.Astra.NtPlacesNumbers2.Invariants
import Arche.Lessons.Astra.NtPlacesNumbers2.Epsilon

/-! Dirichlet's theorem in rank one. The explicit noncube represents a generator of the units modulo cubes. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Units

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared


open Epsilon
variable {K : Type*} [Field K] [NumberField K] (m : Model K)

include m in
theorem generate : ∃ u : (𝓞 K)ˣ, ∀ x : (𝓞 K)ˣ, ∃ (v : (𝓞 K)ˣ) (n : ℤ),
    x = v^3 * u^n := by
  have rank := Invariants.rank m
  let i : Fin (NumberField.Units.rank K) := ⟨0,by omega⟩
  refine ⟨NumberField.Units.fundSystem K i,fun x => ?_⟩
  obtain ⟨⟨ζ,f⟩,h,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  have cube : (ζ.val)^3 = ζ.val := by
    rcases NumberField.Units.torsion_eq_one_or_neg_one_of_nrRealPlaces_pos
      (show 0 < InfinitePlace.nrRealPlaces K by rw [(Invariants.signature m).1]; decide) ζ
      with e | e <;> rw [e] <;> simp [pow_succ]
  refine ⟨ζ.val,f i,?_⟩
  dsimp only at h
  rw [h,cube,Finset.prod_eq_single i]
  · intro j _ ne
    exact (ne (Fin.ext (by omega))).elim
  · simp

theorem residues (k l : ℤ) (hk : ¬3 ∣ k) : ∃ (i : ℕ) (n : ℤ), i < 3 ∧ l = i*k + 3*n := by
  have steps : (3:ℤ) ∣ l ∨ 3 ∣ l-k ∨ 3 ∣ l-2*k := by
    have key : ∀ a b : ZMod 3, a ≠ 0 → b = 0 ∨ b-a = 0 ∨ b-2*a = 0 := by decide
    have eq (z : ℤ) : 3 ∣ z ↔ (z : ZMod 3) = 0 := by
      simpa using (CharP.intCast_eq_zero_iff (ZMod 3) 3 z).symm
    rw [eq,eq,eq]; push_cast
    exact key _ _ (mt (eq k).mpr hk)
  rcases steps with ⟨n,h⟩|⟨n,h⟩|⟨n,h⟩
  · exact ⟨0,n,by decide,by simpa using h⟩
  · exact ⟨1,n,by decide,by push_cast; omega⟩
  · exact ⟨2,n,by decide,by push_cast; omega⟩

theorem modulo_cubes (x : (𝓞 K)ˣ) :
    ∃ (i : ℕ) (y : 𝓞 K), i < 3 ∧ (x : 𝓞 K) = eps m ^ i * y^3 := by
  let E := (Epsilon.unit m).unit
  have val : (E : 𝓞 K) = eps m := (Epsilon.unit m).unit_spec
  obtain ⟨u,gen⟩ := generate m
  obtain ⟨v,k,hk⟩ := gen E
  obtain ⟨w,l,hl⟩ := gen x
  have nz : ¬3 ∣ k := by
    rintro ⟨n,rfl⟩
    have e : (v*u^n)^3 = E := by rw [hk,mul_pow,zpow_mul']; rfl
    exact not_cube m (v*u^n : (𝓞 K)ˣ).val ((congrArg Units.val e).trans val)
  obtain ⟨i,n,hi,rfl⟩ := residues k l nz
  let y := w * u^n * (v^i)⁻¹
  have eq : x = E^i*y^3 := by
    rw [hl,hk,zpow_add,zpow_mul',zpow_natCast,zpow_mul']
    change w^3*((u^k)^i*(u^n)^3) = (v^3*u^k)^i*y^3
    unfold y
    rw [mul_pow,mul_pow,inv_pow,mul_pow,← pow_mul,mul_comm 3 i,pow_mul]
    symm
    calc
      _ = ((v^i)^3 * ((v^i)^3)⁻¹) * (w^3*((u^k)^i*(u^n)^3)) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel,one_mul]; rfl
  exact ⟨i,y,hi,by rw [eq,← val]; rfl⟩

end Arche.Lessons.Astra.NtPlacesNumbers2.Units
