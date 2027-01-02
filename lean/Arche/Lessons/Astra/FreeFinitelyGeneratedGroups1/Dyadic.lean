import Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Shared
import Arche.Lessons.GroupProofs.Cosets.NormalityTests
import Mathlib
import Arche.Lessons.GroupProofs.FreeUniversal2.Rationals

namespace Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Dyadic
open Arche.Lessons.GroupProofs.FreeUniversal2.Rationals
def D : AddSubgroup ℚ where
  carrier := {r | ∃ (m : ℤ) (j : ℕ), r = m / (2 : ℚ)^j}
  zero_mem' := ⟨0,0,by norm_num⟩
  neg_mem' := by
    rintro _ ⟨m,j,rfl⟩
    exact ⟨-m,j,by simp [neg_div]⟩
  add_mem' := by
    rintro _ _ ⟨m,j,rfl⟩ ⟨n,k,rfl⟩
    refine ⟨m*2^k+n*2^j,j+k,?_⟩
    push_cast
    rw [pow_add]
    field_simp

lemma scale {r : ℚ} (hr : r ∈ D) (k : ℤ) : (2:ℚ)^k * r ∈ D := by
  obtain ⟨m,j,rfl⟩ := hr
  cases k with
  | ofNat n =>
    refine ⟨2^n*m,j,?_⟩
    push_cast
    simp [mul_div_assoc]
  | negSucc n =>
    refine ⟨m,n+1+j,?_⟩
    rw [zpow_negSucc,pow_add _ (n+1) j]
    field_simp

lemma notFG : ¬ D.FG := by
  intro h
  obtain ⟨q,hq⟩ := fg_cyclic D h
  have hn : q ≠ 0 := by
    rintro rfl
    have ho : (1 : ℚ) ∈ D := ⟨1,0,by norm_num⟩
    simp [hq] at ho
  have hq' : q ∈ D := by rw [hq]; exact AddSubgroup.mem_zmultiples q
  have half : q/2 ∈ AddSubgroup.zmultiples q := by
    rw [← hq]
    simpa [div_eq_mul_inv,mul_comm] using scale hq' (-1)
  obtain ⟨c,hc⟩ := AddSubgroup.mem_zmultiples_iff.mp half
  rw [zsmul_eq_mul] at hc
  have h3 : (c : ℚ) * 2 = 1 := by
    apply mul_right_cancel₀ hn
    linear_combination 2 * hc
  have h4 : c * 2 = 1 := by exact_mod_cast h3
  omega

open Arche.Lessons.GroupProofs.Cosets.NormalityTests
open Subgroup
abbrev Aff := Arche.Lessons.GroupProofs.Cosets.NormalityTests.Dyadic

def act (x : Aff) (u : ℚ) := 2^x.n * u + x.a
lemma compose (x y : Aff) (u : ℚ) : act (x*y) u = act x (act y u) := by
  simp [act,zpow_add₀ (two_ne_zero : (2:ℚ) ≠ 0)]
  ring
lemma faithful : Function.Injective act := by
  intro x y e
  have hr : x.a = y.a := by simpa [act] using congrFun e 0
  have hk : (2:ℚ)^x.n = 2^y.n := by simpa [act,hr] using congrFun e 1
  exact Dyadic.ext hr ((zpow_right_strictMono₀ (show (1:ℚ)<2 by norm_num)).injective hk)

def A : Aff := ⟨0,1⟩
def B : Aff := ⟨1,0⟩
def G := closure ({A,B} : Set Aff)
def a : G := ⟨A,subset_closure (by simp)⟩
def b : G := ⟨B,subset_closure (by simp)⟩

lemma generated : closure ({a,b} : Set G) = ⊤ := by
  apply map_injective G.subtype_injective
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, G.range_subtype]
  rw [Set.image_insert_eq,Set.image_singleton]
  rfl

lemma offset (x : G) : x.val.a ∈ D := by
  let L : Subgroup Aff := {
    carrier := {y | y.a ∈ D}
    one_mem' := D.zero_mem
    mul_mem' := fun {v w} hv hw => D.add_mem hv (scale hw v.n)
    inv_mem' := fun {v} hv => D.neg_mem (scale hv (-v.n)) }
  have h : G ≤ L := by
    rw [G,closure_le]
    rintro y (rfl|hy)
    · exact D.zero_mem
    · rw [Set.mem_singleton_iff] at hy
      subst y
      change (1:ℚ) ∈ D
      exact ⟨1,0,by norm_num⟩
  exact h x.2

lemma translate (r : ℚ) (h : r ∈ D) : (⟨r,0⟩ : Aff) ∈ G := by
  obtain ⟨m,j,rfl⟩ := h
  have hmem := G.mul_mem (G.mul_mem (G.zpow_mem a.2 (-(j:ℤ))) (G.zpow_mem b.2 m))
    (G.zpow_mem a.2 (j:ℤ))
  change A ^ (-(j:ℤ)) * B ^ m * A ^ (j:ℤ) ∈ G at hmem
  convert hmem using 1
  rw [A,B,Dyadic.dilation_zpow,Dyadic.translation_zpow,Dyadic.dilation_zpow]
  ext <;> simp [div_eq_mul_inv,mul_comm]

def k : G →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd x.val.n
  map_one' := rfl
  map_mul' _ _ := rfl

lemma onto : Function.Surjective k := by
  intro z
  refine ⟨a^z.toAdd,?_⟩
  change Multiplicative.ofAdd (A^z.toAdd).n = z
  rw [A,Dyadic.dilation_zpow]
  rfl

def tr : Multiplicative D ≃* k.ker where
  toFun r := ⟨⟨⟨r.toAdd.val,0⟩,translate _ r.toAdd.2⟩,rfl⟩
  invFun x := Multiplicative.ofAdd ⟨x.val.val.a,offset x.val⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Dyadic.ext rfl (show x.val.val.n = 0 from x.2).symm
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    apply Dyadic.ext
    · change x.toAdd.val + y.toAdd.val = x.toAdd.val + (2:ℚ)^(0:ℤ)*y.toAdd.val
      simp
    · rfl

theorem exampleGroup : Shared.exampleExists := by
  refine ⟨G,inferInstance,a,b,k.ker,inferInstance,generated,?_,
    ⟨QuotientGroup.quotientKerEquivOfSurjective k onto⟩⟩
  intro h
  have hD : Group.FG (Multiplicative D) :=
    Group.fg_of_surjective (f := tr.symm.toMonoidHom) tr.symm.surjective
  exact notFG ((AddGroup.fg_iff_addSubgroup_fg D).mp (AddGroup.fg_iff_mul_fg.mpr hD))

end Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Dyadic
