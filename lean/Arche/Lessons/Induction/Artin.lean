import Arche.Lessons.Induction.Monomial

/-!
# Artin's theorem on induced characters (`grp.induction.artin`)
-/
noncomputable section
namespace Arche.Lessons.Induction.Artin
open Representation Module Support Decomposition Monomial
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

universe u

/-- `ϑ_C`: the value `|C|` at the generators of `C`, and `0` at the other elements. -/
def gen (C : Type*) [Group C] (x : C) : ℂ := if Subgroup.zpowers x = ⊤ then (Nat.card C : ℂ) else 0

/-- The value of `Ind ϑ_C` at `x` is the number of `g` for which `g x g⁻¹` generates `C`. -/
lemma ind_gen {G : Type*} [Group G] [Finite G] (C : Subgroup G) (x : G) :
    ind C.subtype (gen C) x =
      ∑ g : G, if Subgroup.zpowers (g * x * g⁻¹) = C then (1 : ℂ) else 0 := by
  have hc : (Nat.card C : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [ind_subgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have key (m : g * x * g⁻¹ ∈ C) : Subgroup.zpowers (⟨g * x * g⁻¹, m⟩ : C) = ⊤ ↔
      Subgroup.zpowers (g * x * g⁻¹) = C := by
    have h1 : (Subgroup.zpowers (⟨g * x * g⁻¹, m⟩ : C)).map C.subtype =
        Subgroup.zpowers (g * x * g⁻¹) := MonoidHom.map_zpowers _ _
    constructor
    · intro h
      rw [← h1, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    · intro h
      apply Subgroup.map_injective C.subtype_injective
      rw [h1, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  by_cases m : g * x * g⁻¹ ∈ C
  · rw [dite_eq_left m, gen, if_congr (key m) rfl rfl]
    split_ifs
    · exact inv_mul_cancel₀ hc
    · exact mul_zero _
  · rw [dite_eq_right m, mul_zero, ite_eq_right]
    intro h
    exact m (h ▸ Subgroup.mem_zpowers _)

/-- The cyclic subgroups. -/
def cyclics (G : Type*) [Group G] [Finite G] : Finset (Subgroup G) :=
  Finset.univ.filter fun C => IsCyclic C

/-- Step 1. The sum of `Ind ϑ_C` over the cyclic subgroups is the constant `|G|`. -/
lemma sum_gen (G : Type*) [Group G] [Finite G] :
    ∑ C ∈ cyclics G, ind C.subtype (gen C) = fun _ => (Nat.card G : ℂ) := by
  ext x
  rw [Finset.sum_apply]
  simp_rw [ind_gen]
  rw [Finset.sum_comm]
  have (g : G) : (∑ C ∈ cyclics G,
      if Subgroup.zpowers (g * x * g⁻¹) = C then (1 : ℂ) else 0) = 1 := by
    rw [Finset.sum_ite_eq, ite_eq_left]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance⟩
  simp_rw [this]
  simp [Nat.card_eq_fintype_card]

/-- Step 2. `ϑ_C` is a sum with integer coefficients of characters of degree `1`. -/
lemma gen_mem (n : ℕ) : ∀ (C : Type u) [Group C] [Finite C] [IsCyclic C], Nat.card C = n →
    gen C ∈ AddSubgroup.closure (Lin C) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C _ _ _ hn
  have : IsMulCommutative C := ⟨⟨(IsCyclic.commGroup (α := C)).mul_comm⟩⟩
  have top : (⊤ : Subgroup C) ∈ cyclics C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance⟩
  have h1 := sum_gen C
  rw [← Finset.add_sum_erase _ _ top] at h1
  have h2 : ind (⊤ : Subgroup C).subtype (gen (⊤ : Subgroup C)) = gen C := by
    ext x
    rw [ind_gen, gen]
    have (g : C) : g * x * g⁻¹ = x := by rw [this.is_comm.comm g x, mul_inv_cancel_right]
    simp_rw [this]
    split_ifs <;> simp [Nat.card_eq_fintype_card]
  rw [h2] at h1
  rw [eq_sub_of_add_eq h1]
  refine sub_mem ?_ (sum_mem fun D hD => ?_)
  · have : (fun _ : C => (Nat.card C : ℂ)) = Nat.card C • (1 : C → ℂ) := by ext; simp
    rw [this]
    exact nsmul_mem (virt_abelian (AddSubgroup.subset_closure chars_one)) _
  · obtain ⟨hD1, hD2⟩ := Finset.mem_erase.mp hD
    have : IsCyclic D := (Finset.mem_filter.mp hD2).2
    have lt : Nat.card D < n := by
      rw [← hn]
      exact lt_of_le_of_ne (Subgroup.card_le_card_group D) fun h => hD1 (D.card_eq_iff_eq_top.mp h)
    exact virt_abelian (ind_closure D.subtype
      (fun s hs => AddSubgroup.subset_closure (chars_ind D.subtype (lin_sub hs))) (ih _ lt D rfl))

/-- `grp.induction.artin.proof`. For a character `χ` of a finite group `G`, the function `|G| χ` is
a sum with integer coefficients of characters induced from characters of degree `1` of cyclic
subgroups. -/
theorem artin {G : Type u} [Group G] [Finite G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    Nat.card G • ρ.character ∈ AddSubgroup.closure (LinInd fun C : Subgroup G => IsCyclic C) := by
  -- Step 3: multiply the first equation by `χ`
  have h1 : Nat.card G • ρ.character = ∑ C ∈ cyclics G,
      ind C.subtype (fun c => ρ.character c.1 * gen C c) := by
    have : Nat.card G • ρ.character = ρ.character * fun _ => (Nat.card G : ℂ) := by
      ext; simp [mul_comm]
    rw [this, ← sum_gen, Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ => mul_ind _ _ _ fun g x => ρ.char_conj x g
  rw [h1]
  refine sum_mem fun C hC => ?_
  have cyc : IsCyclic C := (Finset.mem_filter.mp hC).2
  have : IsMulCommutative C := ⟨⟨(IsCyclic.commGroup (α := C)).mul_comm⟩⟩
  have h2 : (fun c : C => ρ.character c.1 * gen C c) ∈ AddSubgroup.closure (Lin C) :=
    virt_abelian (virt_mul (AddSubgroup.subset_closure (char_mem (ρ.comp C.subtype)))
      (AddSubgroup.closure_mono lin_sub (gen_mem _ C rfl)))
  refine ind_closure C.subtype (fun s hs => ?_) h2
  obtain ⟨L, rfl⟩ := hs
  exact AddSubgroup.subset_closure ⟨C, cyc, L, coind_character _ _⟩
end Arche.Lessons.Induction.Artin
