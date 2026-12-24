import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.Presentations.Relations
open MonoidAlgebra Module
open scoped commutatorElement

section augmentation
variable (k : Type*) [Field k] {H : Type*} [Group H]

/-- A group element in the group algebra. -/
abbrev el (h : H) : MonoidAlgebra k H := single h 1

lemma el_mul (g h : H) : el k (g * h) = el k g * el k h := by simp [single_mul_single]
lemma el_one : el k (1 : H) = 1 := rfl

variable (H) in
/-- The sum of the coefficients. -/
def ε : MonoidAlgebra k H →ₐ[k] k := MonoidAlgebra.lift k k H 1

@[simp] lemma ε_single (h : H) (c : k) : ε k H (single h c) = c := by simp [ε]

/-- The elements `s_i - 1` for generators `s_i`. -/
abbrev dif {d : ℕ} (s : Fin d → H) (i : Fin d) : MonoidAlgebra k H := el k (s i) - 1

/-- Step 1, first half. For generators `s_i` of a group the elements `s_i - 1` generate the ideal of
the elements with the sum of coefficients `0`. -/
lemma generate {d : ℕ} (s : Fin d → H) (hs : Subgroup.closure (Set.range s) = ⊤)
    (x : MonoidAlgebra k H) (hx : ε k H x = 0) : x ∈ Ideal.span (Set.range (dif k s)) := by
  set S := Ideal.span (Set.range (dif k s))
  have grp (h : H) : el k h - 1 ∈ S := by
    have hh : h ∈ Subgroup.closure (Set.range s) := hs ▸ Subgroup.mem_top h
    induction hh using Subgroup.closure_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact Ideal.subset_span ⟨i, rfl⟩
    | one => rw [el_one, sub_self]; exact zero_mem _
    | mul x y _ _ hx hy =>
      have : el k (x * y) - 1 = el k x * (el k y - 1) + (el k x - 1) := by
        rw [el_mul]; noncomm_ring
      rw [this]
      exact add_mem (S.mul_mem_left _ hy) hx
    | inv x _ hx =>
      have : el k x⁻¹ - 1 = -(el k x⁻¹) * (el k x - 1) := by
        have : el k x⁻¹ * el k x = 1 := by rw [← el_mul, inv_mul_cancel]; rfl
        rw [mul_sub, neg_mul, this]; noncomm_ring
      rw [this]
      exact S.mul_mem_left _ hx
  have all (y : MonoidAlgebra k H) : y - algebraMap k _ (ε k H y) ∈ S := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      have := add_mem ha hb
      rw [map_add, map_add]
      convert this using 1; abel
    | single h c =>
      have : single h c - algebraMap k _ (ε k H (single h c)) =
          algebraMap k (MonoidAlgebra k H) c * (el k h - 1) := by
        rw [ε_single, mul_sub, mul_one, ← Algebra.smul_def, smul_single, smul_eq_mul, mul_one]
      rw [this]
      exact S.mul_mem_left _ (grp h)
  simpa [hx] using all x

end augmentation

section fox
variable (k : Type*) [Field k] {d : ℕ}

/-- The pairs `(a, u)` with `(a, u)(b, v) = (a + u b, u v)`. -/
@[ext] structure Pair (k : Type*) [Field k] (d : ℕ) where
  /-- The first entry. -/
  a : MonoidAlgebra k (FreeGroup (Fin d))
  /-- The second entry. -/
  u : FreeGroup (Fin d)

instance : Mul (Pair k d) := ⟨fun x y => ⟨x.a + el k x.u * y.a, x.u * y.u⟩⟩
instance : One (Pair k d) := ⟨⟨0, 1⟩⟩
instance : Inv (Pair k d) := ⟨fun x => ⟨-(el k x.u⁻¹ * x.a), x.u⁻¹⟩⟩

lemma pair_mul (x y : Pair k d) : x * y = ⟨x.a + el k x.u * y.a, x.u * y.u⟩ := rfl

instance : Group (Pair k d) := Group.ofLeftAxioms
  (fun x y z => by
    ext1
    · simp only [pair_mul, el_mul, mul_add, mul_assoc, add_assoc]
    · exact mul_assoc _ _ _)
  (fun x => by
    ext1
    · change 0 + el k 1 * x.a = x.a
      rw [el_one, one_mul, zero_add]
    · exact one_mul _)
  (fun x => by
    ext1
    · exact neg_add_cancel _
    · exact inv_mul_cancel _)

/-- The homomorphism to the pairs that is chosen on the basis. -/
def pairHom (i : Fin d) : FreeGroup (Fin d) →* Pair k d :=
  FreeGroup.lift fun j => ⟨if j = i then 1 else 0, .of j⟩

lemma pairHom_u (i : Fin d) (w : FreeGroup (Fin d)) : (pairHom k i w).u = w := by
  let q : Pair k d →* FreeGroup (Fin d) := { toFun := Pair.u, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have : q.comp (pairHom k i) = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun j => ?_
    simp [q, pairHom]
  exact DFunLike.congr_fun this w

/-- The derivations `D_i` on the group algebra of the free group. -/
def D (i : Fin d) : MonoidAlgebra k (FreeGroup (Fin d)) →ₗ[k] MonoidAlgebra k (FreeGroup (Fin d)) :=
  (Finsupp.linearCombination k fun w => (pairHom k i w).a) ∘ₗ (coeffLinearEquiv k).toLinearMap

lemma D_single (i : Fin d) (w : FreeGroup (Fin d)) (c : k) :
    D k i (single w c) = c • (pairHom k i w).a := by
  change Finsupp.linearCombination k _ (Finsupp.single w c) = _
  rw [Finsupp.linearCombination_single]

lemma D_one (i : Fin d) : D k i 1 = 0 := by
  rw [← el_one, D_single, map_one]; simp [show (1 : Pair k d).a = 0 from rfl]

lemma D_of (i j : Fin d) : D k i (el k (.of j)) = if j = i then 1 else 0 := by
  rw [D_single]; simp [pairHom]

/-- The product rule `D (u v) = D u ε(v) + u D v`. -/
lemma D_mul (i : Fin d) (x y : MonoidAlgebra k (FreeGroup (Fin d))) :
    D k i (x * y) = ε k _ y • D k i x + x * D k i y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, smul_add, add_mul]; abel
  | single u c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, map_add, add_smul, mul_add]; abel
    | single v e =>
      rw [single_mul_single, D_single, D_single, D_single, ε_single, map_mul, pair_mul, pairHom_u]
      have : (single u c : MonoidAlgebra k (FreeGroup (Fin d))) = c • el k u := by simp
      rw [this, smul_add, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm e c]

lemma D_dif (i : Fin d) (u : Fin d → MonoidAlgebra k (FreeGroup (Fin d))) :
    D k i (∑ j, u j * dif k FreeGroup.of j) = u i := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [D_mul, map_sub, map_sub, D_of, D_one]; simp
  · intro j _ hj
    rw [D_mul, map_sub, map_sub, D_of, D_one]; simp [hj]
  · simp

/-- Step 1. The left ideal of the elements with the sum of coefficients `0` is free with the basis
`x_1 - 1, …, x_d - 1`: each element is a combination in exactly one way. -/
theorem freeBasis (z : MonoidAlgebra k (FreeGroup (Fin d))) (hz : ε k _ z = 0) :
    ∃! u : Fin d → MonoidAlgebra k (FreeGroup (Fin d)), ∑ j, u j * dif k FreeGroup.of j = z := by
  obtain ⟨u, hu⟩ := (Ideal.mem_span_range_iff_exists_fun).mp
    (generate k FreeGroup.of (FreeGroup.closure_range_of _) z hz)
  exact ⟨u, hu, fun v hv => funext fun i => by rw [← D_dif k i v, ← D_dif k i u, hu]; exact congrArg _ hv⟩

/-- The formula `z = ∑ D_i(z) (x_i - 1)`. -/
lemma fox (z : MonoidAlgebra k (FreeGroup (Fin d))) (hz : ε k _ z = 0) :
    ∑ j, D k j z * dif k FreeGroup.of j = z := by
  obtain ⟨u, hu, -⟩ := freeBasis k z hz
  conv_rhs => rw [← hu]
  exact Finset.sum_congr rfl fun j _ => by rw [← hu, D_dif]

end fox

section sequence
variable (k : Type*) [Field k] {G : Type*} [Group G] {d r : ℕ} (π : FreeGroup (Fin d) →* G)
  (ρ : Fin r → FreeGroup (Fin d))

/-- The map from the group algebra `L` of the free group to the group algebra `R` of `G`. -/
def proj : MonoidAlgebra k (FreeGroup (Fin d)) →ₐ[k] MonoidAlgebra k G := mapDomainAlgHom k k π

@[simp] lemma proj_single (w : FreeGroup (Fin d)) (c : k) :
    proj k π (single w c) = single (π w) c := by simp [proj]

lemma ε_proj (x : MonoidAlgebra k (FreeGroup (Fin d))) : ε k G (proj k π x) = ε k _ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single w c => simp

variable {π}

lemma proj_surjective (sur : Function.Surjective π) : Function.Surjective (proj k π) := by
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ _ _⟩
  | single g c =>
    obtain ⟨w, rfl⟩ := sur g
    exact ⟨single w c, proj_single k π w c⟩

/-- The kernel `K` of `L → R` is spanned by the elements `u (n - 1)` with `n` in the kernel `N`. -/
lemma ker_span (sur : Function.Surjective π) (x : MonoidAlgebra k (FreeGroup (Fin d)))
    (hx : proj k π x = 0) :
    x ∈ Submodule.span k {y | ∃ u, ∃ n ∈ π.ker, y = el k u * (el k n - 1)} := by
  set S := Submodule.span k {y | ∃ u, ∃ n ∈ π.ker, y = el k u * (el k n - 1)}
  -- compare each word with a chosen word that has the same image
  let σ : G → FreeGroup (Fin d) := Function.surjInv sur
  let T : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k (FreeGroup (Fin d)) := mapDomainLinearMap k k σ
  have all (y : MonoidAlgebra k (FreeGroup (Fin d))) : y - T (proj k π y) ∈ S := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      have := add_mem ha hb
      rw [map_add, map_add]
      convert this using 1; abel
    | single w c =>
      have e : single w c - T (proj k π (single w c)) =
          c • (el k (σ (π w)) * (el k ((σ (π w))⁻¹ * w) - 1)) := by
        rw [mul_sub, ← el_mul, mul_inv_cancel_left, mul_one, smul_sub]
        simp [T]
      rw [e]
      refine S.smul_mem _ (Submodule.subset_span ⟨_, _, ?_, rfl⟩)
      rw [MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq sur, inv_mul_cancel]
  simpa [hx] using all x

/-- `K` and `I_Φ` as subspaces of `L`. -/
abbrev Ks (π : FreeGroup (Fin d) →* G) : Submodule k (MonoidAlgebra k (FreeGroup (Fin d))) :=
  LinearMap.ker (proj k π).toLinearMap

/-- See `Ks`. -/
abbrev Is (H : Type*) [Group H] : Submodule k (MonoidAlgebra k H) := LinearMap.ker (ε k H).toLinearMap

lemma mem_Ks {x : MonoidAlgebra k (FreeGroup (Fin d))} : x ∈ Ks k π ↔ proj k π x = 0 := Iff.rfl
lemma mem_Is {H : Type*} [Group H] {x : MonoidAlgebra k H} : x ∈ Is k H ↔ ε k H x = 0 := Iff.rfl

variable (π) in
/-- The combinations of the elements `ϱ_j - 1` modulo `K I_Φ`. -/
def M : Submodule k (MonoidAlgebra k (FreeGroup (Fin d))) :=
  (Ideal.span (Set.range (dif k ρ))).restrictScalars k ⊔ Ks k π * Is k _

variable {ρ}

lemma M_mul (a x : MonoidAlgebra k (FreeGroup (Fin d))) (hx : x ∈ M k π ρ) :
    a * x ∈ M k π ρ := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [mul_add]
  refine add_mem (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ hy)) (Submodule.mem_sup_right ?_)
  clear hx
  induction hz using Submodule.mul_induction_on' with
  | mem_mul_mem m hm n hn =>
    rw [← mul_assoc]
    refine Submodule.mul_mem_mul ?_ hn
    rw [mem_Ks, map_mul, (mem_Ks k).mp hm, mul_zero]
  | add x _ y _ hx hy => rw [mul_add]; exact add_mem hx hy

/-- As `N` is generated by the conjugates of the relators, the elements `ϱ_j - 1` generate `K` modulo
`K I_Φ`. -/
lemma K_le (sur : Function.Surjective π) (hker : π.ker = Subgroup.normalClosure (Set.range ρ)) :
    Ks k π ≤ M k π ρ := by
  have inK {n : FreeGroup (Fin d)} (hn : n ∈ π.ker) : el k n - 1 ∈ Ks k π := by
    rw [mem_Ks, map_sub, map_one, proj_single, MonoidHom.mem_ker.mp hn, ← el_one, sub_self]
  have inI (u : FreeGroup (Fin d)) : el k u - 1 ∈ Is k (FreeGroup (Fin d)) := by
    rw [mem_Is, map_sub, map_one, ε_single, sub_self]
  have prod {n : FreeGroup (Fin d)} (hn : n ∈ π.ker) (u a) :
      a * (el k n - 1) * (el k u - 1) ∈ M k π ρ := by
    rw [mul_assoc]
    exact M_mul k _ _ (Submodule.mem_sup_right (Submodule.mul_mem_mul (inK hn) (inI u)))
  have key : ∀ n ∈ Subgroup.normalClosure (Set.range ρ), el k n - 1 ∈ M k π ρ := by
    intro n hn
    induction hn using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨_, ⟨j, rfl⟩, h⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨u, rfl⟩ := isConj_iff.mp h
      have hj : ρ j ∈ π.ker := hker ▸ Subgroup.subset_normalClosure ⟨j, rfl⟩
      have e : el k (u * ρ j * u⁻¹) - 1 = el k u * (el k (ρ j) - 1) +
          el k u * (el k (ρ j) - 1) * (el k u⁻¹ - 1) := by
        have : el k u * el k u⁻¹ = 1 := by rw [← el_mul, mul_inv_cancel]; rfl
        rw [el_mul, el_mul]
        calc _ = el k u * el k (ρ j) * el k u⁻¹ - el k u * el k u⁻¹ := by rw [this]
          _ = _ := by noncomm_ring
      rw [e]
      exact add_mem (M_mul k _ _ (Submodule.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)))
        (prod hj _ _)
    | one => rw [el_one, sub_self]; exact zero_mem _
    | mul x y hx hy h1 h2 =>
      have e : el k (x * y) - 1 = (el k x - 1) + (el k y - 1) +
          1 * (el k x - 1) * (el k y - 1) := by rw [el_mul]; noncomm_ring
      rw [e]
      exact add_mem (add_mem h1 h2) (prod (hker ▸ hx) _ _)
    | inv x hx h =>
      have e : el k x⁻¹ - 1 = -(el k x - 1) - 1 * (el k x - 1) * (el k x⁻¹ - 1) := by
        have : el k x * el k x⁻¹ = 1 := by rw [← el_mul, mul_inv_cancel]; rfl
        calc _ = 1 - 1 + el k x⁻¹ - 1 := by noncomm_ring
          _ = el k x * el k x⁻¹ - 1 + el k x⁻¹ - 1 - (el k x * el k x⁻¹ - 1) := by rw [this]; noncomm_ring
          _ = _ := by rw [one_mul, sub_mul, mul_sub, mul_sub, this]; noncomm_ring
      rw [e]
      exact sub_mem (neg_mem h) (prod (hker ▸ hx) _ _)
  intro x hx
  have := ker_span k sur x hx
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨u, n, hn, rfl⟩
  exact M_mul k _ _ (key n (hker ▸ hn))

variable (ρ) in
/-- The images `y_j` in `R ^ d` of the basis of `R ^ r`. -/
def y (π : FreeGroup (Fin d) →* G) (j : Fin r) (i : Fin d) : MonoidAlgebra k G :=
  proj k π (D k i (dif k ρ j))

/-- Step 2. The sequence `R ^ r → R ^ d → I` is exact in the middle. -/
theorem exact (sur : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure (Set.range ρ)) (a : Fin d → MonoidAlgebra k G)
    (ha : ∑ i, a i * dif k (fun i => π (.of i)) i = 0) :
    ∃ c : Fin r → MonoidAlgebra k G, ∀ i, a i = ∑ j, c j * y k ρ π j i := by
  choose b hb using fun i => proj_surjective k sur (a i)
  let z := ∑ i, b i * dif k FreeGroup.of i
  have hz : z ∈ Ks k π := by
    rw [mem_Ks, map_sum, ← ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hb, map_sub, map_one, proj_single]
  obtain ⟨m, hm, w, hw, e⟩ := Submodule.mem_sup.mp (K_le k sur hker hz)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  have Dw (i) : proj k π (D k i w) = 0 := by
    clear e
    induction hw using Submodule.mul_induction_on' with
    | mem_mul_mem m hm n hn =>
      rw [D_mul, (mem_Is k).mp hn, zero_smul, zero_add, map_mul, (mem_Ks k).mp hm, zero_mul]
    | add x _ y _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  refine ⟨fun j => proj k π (c j), fun i => ?_⟩
  rw [← hb i, ← D_dif k i b, show ∑ j, b j * dif k FreeGroup.of j = z from rfl, ← e, map_add,
    map_add, Dw, add_zero, ← hc, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D_mul, map_sub, map_one, ε_single, sub_self, zero_smul, zero_add, map_mul]
  rfl

/-- Step 2. The elements `y_j` are sent to `0`. -/
lemma y_rel (hker : π.ker = Subgroup.normalClosure (Set.range ρ)) (j : Fin r) :
    ∑ i, y k ρ π j i * dif k (fun i => π (.of i)) i = 0 := by
  have h := congrArg (proj k π) (fox k (dif k ρ j) (by simp))
  have hj : ρ j ∈ π.ker := hker ▸ Subgroup.subset_normalClosure ⟨j, rfl⟩
  rw [map_sum, map_sub, map_one, proj_single, MonoidHom.mem_ker.mp hj, ← el_one, sub_self] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  refine congrArg₂ _ rfl ?_
  rw [map_sub, map_one, proj_single]

end sequence

section basis
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

variable (p G) in
/-- The subgroup `G' G ^ p`. -/
def Ψ : Subgroup G := Subgroup.normalClosure ({x | ∃ g h : G, x = ⁅g, h⁆} ∪ {x | ∃ g : G, x = g ^ p})

instance : (Ψ p G).Normal := Subgroup.normalClosure_normal

/-- The abelian group `G / G' G ^ p`. -/
instance : CommGroup (G ⧸ Ψ p G) :=
  { (inferInstance : Group (G ⧸ Ψ p G)) with
    mul_comm := by
      intro a b
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      have : (QuotientGroup.mk' (Ψ p G)) ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.subset_normalClosure (Or.inl ⟨a, b, rfl⟩))
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at this
      exact this }

variable (p G) in
/-- `G / G' G ^ p`, written additively. -/
abbrev V := Additive (G ⧸ Ψ p G)

instance : Module (ZMod p) (V p G) := AddCommGroup.zmodModule fun x => by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x.toMul
  have : (g : G ⧸ Ψ p G) ^ p = 1 := (QuotientGroup.eq_one_iff (g ^ p)).mpr
    (Subgroup.subset_normalClosure (Or.inr ⟨g, rfl⟩))
  rw [hg] at this
  exact this

/-- The map `g ↦ g` to `G / G' G ^ p`. -/
def θ (g : G) : V p G := Additive.ofMul (g : G ⧸ Ψ p G)

omit [Fact p.Prime] in
lemma θ_mul (g h : G) : (θ (g * h) : V p G) = θ g + θ h := rfl
omit [Fact p.Prime] in
lemma θ_one : (θ 1 : V p G) = 0 := rfl

/-- In a finite `p`-group `G' G ^ p` lies in each maximal subgroup, as this is normal of index `p`. -/
lemma Ψ_le [Finite G] (hG : IsPGroup p G) : Ψ p G ≤ frattini G := by
  have := hG.isNilpotent
  refine le_iInf₂ fun M hM => ?_
  have hi : M.index = p := hG.isCoatom_iff_index_eq_prime.mp hM
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ (⟨g, h, rfl⟩ | ⟨g, rfl⟩)
  · have : IsCyclic (G ⧸ M) := isCyclic_of_prime_card (p := p) hi
    refine (QuotientGroup.eq_one_iff _).mp (?_ : QuotientGroup.mk' M ⁅g, h⁆ = 1)
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm' _ _
  · exact hi ▸ M.pow_index_mem g

variable {d : ℕ} (s : Fin d → G) (hs : Subgroup.closure (Set.range s) = ⊤)

/-- The cited basis theorem of Burnside, in the form that is needed: the images of `d` generators, where
`d` is the least number of generators, are a basis of `G / G' G ^ p`. -/
lemma burnside [Finite G] (hG : IsPGroup p G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (hd : Group.rank G = d) : LinearIndependent (ZMod p) fun i => (θ (s i) : V p G) := by
  classical
  have : Finite (V p G) := inferInstanceAs (Finite (G ⧸ Ψ p G))
  -- the images span
  have span : ⊤ ≤ Submodule.span (ZMod p) (Set.range fun i => (θ (s i) : V p G)) := by
    have all (g : G) : (θ g : V p G) ∈ Submodule.span (ZMod p) (Set.range fun i => (θ (s i) : V p G)) := by
      have hg : g ∈ Subgroup.closure (Set.range s) := hs ▸ Subgroup.mem_top g
      induction hg using Subgroup.closure_induction with
      | mem _ h => obtain ⟨i, rfl⟩ := h; exact Submodule.subset_span ⟨i, rfl⟩
      | one => rw [θ_one]; exact zero_mem _
      | mul a b _ _ ha hb => rw [θ_mul]; exact add_mem ha hb
      | inv a _ ha => exact neg_mem ha
    intro x _
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x.toMul
    exact (show θ g = x from hg) ▸ all g
  -- a basis of the quotient lifts to generators of `G`
  let b := Module.finBasis (ZMod p) (V p G)
  choose t ht using fun i => QuotientGroup.mk_surjective (b i).toMul
  let K := Subgroup.closure (Set.range t)
  let W : AddSubgroup (V p G) := Subgroup.toAddSubgroup (K.map (QuotientGroup.mk' (Ψ p G)))
  have hW : ∀ x : V p G, x ∈ W := by
    intro x
    have : Submodule.span (ZMod p) (Set.range b) ≤ AddSubgroup.toZModSubmodule p W := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨t i, Subgroup.subset_closure ⟨i, rfl⟩, ht i⟩
    exact this (b.span_eq ▸ Submodule.mem_top)
  have top : K = ⊤ := by
    apply frattini_nongenerating
    refine (Subgroup.eq_top_iff' _).mpr fun g => ?_
    obtain ⟨h, hh, e⟩ := hW (θ g)
    have : h⁻¹ * g ∈ Ψ p G := QuotientGroup.eq.mp e
    rw [← mul_inv_cancel_left h g]
    exact Subgroup.mul_mem_sup hh (Ψ_le hG this)
  have le : d ≤ finrank (ZMod p) (V p G) := by
    rw [← hd]
    refine (Group.rank_le (S := Finset.univ.image t) (by simpa using top)).trans ?_
    exact Finset.card_image_le.trans (by simp)
  refine linearIndependent_of_top_le_span_of_card_eq_finrank span ?_
  rw [Fintype.card_fin]
  refine le.antisymm ?_
  have := finrank_range_le_card (R := ZMod p) fun i => (θ (s i) : V p G)
  rwa [Set.finrank, top_le_iff.mp span, finrank_top, Fintype.card_fin] at this

/-- The linear map with `g ↦ g` from the group algebra to `G / G' G ^ p`. -/
def Θ : MonoidAlgebra (ZMod p) G →ₗ[ZMod p] V p G :=
  (Finsupp.linearCombination (ZMod p) θ) ∘ₗ (coeffLinearEquiv (ZMod p)).toLinearMap

lemma Θ_single (g : G) (c : ZMod p) : Θ (single g c) = c • (θ g : V p G) := by
  change Finsupp.linearCombination (ZMod p) _ (Finsupp.single g c) = _
  rw [Finsupp.linearCombination_single]

lemma Θ_mul (x y : MonoidAlgebra (ZMod p) G) :
    (Θ (x * y) : V p G) = ε _ G x • Θ y + ε _ G y • Θ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, add_smul, smul_add]; abel
  | single u c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [mul_add, map_add, ha, hb, add_smul, smul_add]; abel
    | single v e =>
      rw [single_mul_single]
      simp only [Θ_single, ε_single, θ_mul, smul_add, smul_smul]
      rw [mul_comm e c, add_comm]

/-- The map `(R / I) ^ d → I / I ^ 2` is injective: a combination of the `s_i - 1` that lies in `I ^ 2`
has all coefficients in `I`. -/
lemma minimal [Finite G] (hG : IsPGroup p G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (hd : Group.rank G = d) (a : Fin d → MonoidAlgebra (ZMod p) G)
    (ha : ∑ i, a i * dif _ s i ∈ Is (ZMod p) G * Is (ZMod p) G) (i : Fin d) : ε _ G (a i) = 0 := by
  have z : ∀ x ∈ Is (ZMod p) G * Is (ZMod p) G, (Θ x : V p G) = 0 := by
    intro x hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem m hm n hn =>
      rw [Θ_mul, (mem_Is _).mp hm, (mem_Is _).mp hn, zero_smul, zero_smul, add_zero]
    | add x _ y _ hx hy => rw [map_add, hx, hy, add_zero]
  have h := z _ ha
  rw [map_sum] at h
  have e (j) : (Θ (a j * dif _ s j) : V p G) = ε _ G (a j) • θ (s j) := by
    rw [Θ_mul, map_sub, map_sub, map_one (ε _ G), ε_single, sub_self, zero_smul, add_zero, Θ_single,
      ← el_one, Θ_single, θ_one, smul_zero, sub_zero, one_smul]
  simp only [e] at h
  exact Fintype.linearIndependent_iff.mp (burnside s hG hs hd) _ h i

end basis

section layers
variable (k : Type*) [Field k] {G : Type*} [Group G] {d r : ℕ}

variable (G) in
/-- The powers `I ^ n` of the ideal `I`, as subspaces of `R`, with `I ^ 0 = R`. -/
def P : ℕ → Submodule k (MonoidAlgebra k G)
  | 0 => ⊤
  | n + 1 => P n * Is k G

lemma P_right (n : ℕ) (x a : MonoidAlgebra k G) (hx : x ∈ P k G n) : x * a ∈ P k G n := by
  cases n with
  | zero => trivial
  | succ n =>
    change x ∈ P k G n * Is k G at hx
    change x * a ∈ P k G n * Is k G
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem m hm n hn =>
      rw [mul_assoc]
      refine Submodule.mul_mem_mul hm ?_
      rw [mem_Is, map_mul, (mem_Is k).mp hn, zero_mul]
    | add x _ y _ hx hy => rw [add_mul]; exact add_mem hx hy

lemma P_one : P k G 1 = Is k G := by
  change ⊤ * Is k G = _
  apply le_antisymm
  · rw [Submodule.mul_le]
    intro a _ x hx
    rw [mem_Is, map_mul, (mem_Is k).mp hx, mul_zero]
  · intro x hx
    simpa using Submodule.mul_mem_mul (Submodule.mem_top (x := (1 : MonoidAlgebra k G))) hx

lemma P_le (n : ℕ) : P k G (n + 1) ≤ Is k G := by
  change P k G n * Is k G ≤ _
  rw [Submodule.mul_le]
  intro a _ x hx
  rw [mem_Is, map_mul, (mem_Is k).mp hx, mul_zero]

/-- The numbers `c_n = dim R / I ^ n`. -/
def c (k : Type*) [Field k] (G : Type*) [Group G] (n : ℕ) : ℕ :=
  finrank k (MonoidAlgebra k G ⧸ P k G n)

lemma c_zero : c k G 0 = 0 := by
  have : Subsingleton (MonoidAlgebra k G ⧸ P k G 0) :=
    inferInstanceAs (Subsingleton (MonoidAlgebra k G ⧸ (⊤ : Submodule k (MonoidAlgebra k G))))
  exact finrank_zero_of_subsingleton

lemma ε_onto : Function.Surjective (ε k G) := fun a => ⟨single 1 a, ε_single k _ a⟩

lemma c_one : c k G 1 = 1 := by
  rw [c, P_one, ((ε k G).toLinearMap.quotKerEquivOfSurjective (ε_onto k)).finrank_eq,
    finrank_self]

instance [Finite G] : FiniteDimensional k (MonoidAlgebra k G) :=
  Module.Finite.equiv (coeffLinearEquiv k).symm

lemma c_le [Finite G] (n : ℕ) : c k G n ≤ Nat.card G := by
  have := Fintype.ofFinite G
  refine (Submodule.finrank_quotient_le _).trans ?_
  rw [(coeffLinearEquiv k : MonoidAlgebra k G ≃ₗ[k] G →₀ k).finrank_eq, finrank_finsupp_self,
    Nat.card_eq_fintype_card]

variable {k}

/-- Elements of `I ^ (n + 1)` are combinations of the `s_i - 1` with coefficients in `I ^ n`. -/
lemma P_coeff {s : Fin d → G} (hs : Subgroup.closure (Set.range s) = ⊤) (n : ℕ)
    (x : MonoidAlgebra k G) (hx : x ∈ P k G (n + 1)) :
    ∃ b : Fin d → MonoidAlgebra k G, (∀ i, b i ∈ P k G n) ∧ ∑ i, b i * dif k s i = x := by
  change x ∈ P k G n * Is k G at hx
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm t ht =>
    obtain ⟨u, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp (generate k s hs t ht)
    refine ⟨fun i => m * u i, fun i => ?_, by simp only [Finset.mul_sum, mul_assoc]⟩
    exact P_right k n m (u i) hm
  | add x _ y _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨fun i => a i + b i, fun i => add_mem (ha i) (hb i), by
      simp only [add_mul, Finset.sum_add_distrib]⟩

/-- Right multiplication by an element of `I`, as a map from `R / I ^ n` to `R / I ^ (n + 1)`. -/
def step (n : ℕ) (t : MonoidAlgebra k G) (ht : t ∈ Is k G) :
    (MonoidAlgebra k G ⧸ P k G n) →ₗ[k] MonoidAlgebra k G ⧸ P k G (n + 1) :=
  Submodule.mapQ _ _ (LinearMap.mulRight k t) fun _ hx => Submodule.mul_mem_mul hx ht

/-- Step 3. `c_{n+1} - 1 ≥ d c_n - r c_{n-1}`, where `n = m + 1`. -/
theorem layers [Finite G] {s : Fin d → G} (hs : Subgroup.closure (Set.range s) = ⊤)
    (y : Fin r → Fin d → MonoidAlgebra k G) (hy : ∀ j i, y j i ∈ Is k G)
    (ex : ∀ a : Fin d → MonoidAlgebra k G, ∑ i, a i * dif k s i = 0 →
      ∃ c : Fin r → MonoidAlgebra k G, ∀ i, a i = ∑ j, c j * y j i) (m : ℕ) :
    d * c k G (m + 1) + 1 ≤ r * c k G m + c k G (m + 2) := by
  have hsI (i) : dif k s i ∈ Is k G := by rw [mem_Is, map_sub, map_one, ε_single, sub_self]
  -- `(R / I ^ n) ^ d → R / I ^ (n + 1)`
  let ψ : (Fin d → MonoidAlgebra k G ⧸ P k G (m + 1)) →ₗ[k] MonoidAlgebra k G ⧸ P k G (m + 2) :=
    ∑ i, (step (m + 1) _ (hsI i)).comp (LinearMap.proj i)
  -- `(R / I ^ (n - 1)) ^ r → (R / I ^ n) ^ d`
  let χ : (Fin r → MonoidAlgebra k G ⧸ P k G m) →ₗ[k] Fin d → MonoidAlgebra k G ⧸ P k G (m + 1) :=
    LinearMap.pi fun i => ∑ j, (step m _ (hy j i)).comp (LinearMap.proj j)
  have hψ (a : Fin d → MonoidAlgebra k G) : ψ (fun i => Submodule.Quotient.mk (a i)) =
      Submodule.Quotient.mk (∑ i, a i * dif k s i) := by
    simp only [ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    exact (map_sum (P k G (m + 2)).mkQ _ _).symm
  have hχ (b : Fin r → MonoidAlgebra k G) (i) : χ (fun j => Submodule.Quotient.mk (b j)) i =
      Submodule.Quotient.mk (∑ j, b j * y j i) := by
    simp only [χ, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    exact (map_sum (P k G (m + 1)).mkQ _ _).symm
  -- the kernel is the image of `R ^ r`
  have ker : LinearMap.ker ψ ≤ LinearMap.range χ := by
    intro a ha
    choose a' ha' using fun i => Submodule.Quotient.mk_surjective _ (a i)
    obtain rfl : (fun i => Submodule.Quotient.mk (a' i)) = a := funext ha'
    rw [LinearMap.mem_ker, hψ, Submodule.Quotient.mk_eq_zero] at ha
    obtain ⟨b, hb, e⟩ := P_coeff hs (m + 1) _ ha
    obtain ⟨u, hu⟩ := ex (fun i => a' i - b i) (by
      simp only [sub_mul, Finset.sum_sub_distrib, e, sub_self])
    refine ⟨fun j => Submodule.Quotient.mk (u j), funext fun i => ?_⟩
    rw [hχ, ← hu, Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero _).mpr (hb i), sub_zero]
  -- the image lies in `I / I ^ (n + 1)`, which has the dimension `c_{n+1} - 1`
  let e : (MonoidAlgebra k G ⧸ P k G (m + 2)) →ₗ[k] k :=
    (P k G (m + 2)).liftQ (ε k G).toLinearMap (P_le k (m + 1))
  have ran : LinearMap.range ψ ≤ LinearMap.ker e := by
    rintro _ ⟨a, rfl⟩
    choose a' ha' using fun i => Submodule.Quotient.mk_surjective _ (a i)
    obtain rfl : (fun i => Submodule.Quotient.mk (a' i)) = a := funext ha'
    rw [hψ, LinearMap.mem_ker]
    change ε k G _ = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_mul, (mem_Is k).mp (hsI i), mul_zero]
  have ke : finrank k (LinearMap.ker e) + 1 = c k G (m + 2) := by
    have h := e.finrank_range_add_finrank_ker
    have : LinearMap.range e = ⊤ := LinearMap.range_eq_top.mpr fun a => by
      obtain ⟨x, hx⟩ := ε_onto (G := G) k a
      exact ⟨Submodule.Quotient.mk x, hx⟩
    rw [this, finrank_top, finrank_self] at h
    rw [c, ← h, add_comm]
  have h1 := ψ.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_mono ran
  have h3 := (Submodule.finrank_mono ker).trans (LinearMap.finrank_range_le χ)
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1 h3
  change _ = d * c k G (m + 1) at h1
  change _ ≤ r * c k G m at h3
  omega

end layers

/-- Step 4. A bounded sequence with `c_0 = 0`, `c_1 = 1` and the inequality of step 3 forces
`1 - d t + r t ^ 2 > 0` for `0 < t < 1`. -/
theorem series (c : ℕ → ℕ) (d r B : ℕ) (c0 : c 0 = 0) (c1 : c 1 = 1) (hB : ∀ n, c n ≤ B)
    (h : ∀ m, d * c (m + 1) + 1 ≤ r * c m + c (m + 2)) (t : ℝ) (t0 : 0 < t) (t1 : t < 1) :
    0 < 1 - d * t + r * t ^ 2 := by
  have geo := summable_geometric_of_lt_one t0.le t1
  have sum : Summable fun n => (c n : ℝ) * t ^ n := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (geo.mul_left (B : ℝ))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB n) (by positivity)
  set C := ∑' n, (c n : ℝ) * t ^ n
  have s1 : Summable fun n => (c (n + 1) : ℝ) * t ^ (n + 1) := (summable_nat_add_iff 1).mpr sum
  have s2 : Summable fun n => (c (n + 2) : ℝ) * t ^ (n + 2) := (summable_nat_add_iff 2).mpr sum
  have e1 : ∑' n, (c (n + 1) : ℝ) * t ^ (n + 1) = C := by
    have := sum.sum_add_tsum_nat_add 1
    simpa [c0] using this
  have e2 : ∑' n, (c (n + 2) : ℝ) * t ^ (n + 2) = C - t := by
    have := sum.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, c0, c1] at this
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, pow_one, zero_add] at this
    linarith
  -- multiply the inequality by `t ^ (m + 2)` and add
  have le : ∑' m, ((d * t) * ((c (m + 1) : ℝ) * t ^ (m + 1)) + t ^ 2 * t ^ m) ≤
      ∑' m, ((r * t ^ 2) * ((c m : ℝ) * t ^ m) + (c (m + 2) : ℝ) * t ^ (m + 2)) := by
    refine Summable.tsum_le_tsum (fun m => ?_) ((s1.mul_left _).add (geo.mul_left _))
      ((sum.mul_left _).add s2)
    have hm : (d : ℝ) * c (m + 1) + 1 ≤ r * c m + c (m + 2) := by exact_mod_cast h m
    have := mul_le_mul_of_nonneg_right hm (pow_pos t0 (m + 2)).le
    calc _ = ((d : ℝ) * c (m + 1) + 1) * t ^ (m + 2) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  rw [(s1.mul_left _).tsum_add (geo.mul_left _), (sum.mul_left _).tsum_add s2, tsum_mul_left,
    tsum_mul_left, tsum_mul_left, e1, e2, tsum_geometric_of_lt_one t0.le t1] at le
  have pos : 0 < C * (1 - d * t + r * t ^ 2) := by
    have : 0 < t + t ^ 2 * (1 - t)⁻¹ := by
      have := inv_pos.mpr (sub_pos.mpr t1)
      positivity
    linarith
  exact pos_of_mul_pos_right pos (tsum_nonneg fun n => by positivity)

/-- Step 5, the inequality `r ≥ d`: a finite group with `d` generators has at least `d` relators. If
there are fewer, some nonzero rational vector is orthogonal to all exponent sums, and it gives a
homomorphism from `G` to `ℚ`. -/
lemma enough {G : Type*} [Group G] [Finite G] {d r : ℕ} (π : FreeGroup (Fin d) →* G)
    (ρ : Fin r → FreeGroup (Fin d))
    (hker : π.ker = Subgroup.normalClosure (Set.range ρ)) : d ≤ r := by
  by_contra! lt
  -- the exponent sum of `x_i` in the relator `ϱ_j`
  let E (v : Fin d → ℚ) : FreeGroup (Fin d) →* Multiplicative ℚ :=
    FreeGroup.lift fun i => Multiplicative.ofAdd (v i)
  have add (w : FreeGroup (Fin d)) (u v : Fin d → ℚ) :
      (E (u + v) w).toAdd = (E u w).toAdd + (E v w).toAdd := by
    have : E (u + v) = E u * E v := FreeGroup.ext_hom _ _ fun i => by simp [E]
    rw [this]; rfl
  have smul (w : FreeGroup (Fin d)) (q : ℚ) (v : Fin d → ℚ) :
      (E (q • v) w).toAdd = q • (E v w).toAdd := by
    have : E (q • v) = (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft q)).comp
        (E v) := FreeGroup.ext_hom _ _ fun i => by simp [E]
    rw [this]; rfl
  let T : (Fin d → ℚ) →ₗ[ℚ] Fin r → ℚ :=
    { toFun := fun v j => (E v (ρ j)).toAdd
      map_add' := fun u v => funext fun j => add _ _ _
      map_smul' := fun q v => funext fun j => smul _ _ _ }
  obtain ⟨v, hv, ne⟩ := (Submodule.ne_bot_iff _).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) (by simpa using lt))
  have kill : π.ker ≤ (E v).ker := by
    rw [hker]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact congrFun (LinearMap.mem_ker.mp hv) j
  -- the homomorphism `G → ℚ` is trivial, as `G` is finite
  apply ne
  funext i
  have fin : IsOfFinOrder (π (.of i)) := isOfFinOrder_of_finite _
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
  have : E v (.of i ^ n) = 1 := kill (by rw [MonoidHom.mem_ker, map_pow, hn])
  have h : n • v i = 0 := by
    have := congrArg Multiplicative.toAdd this
    simpa [E] using this
  simpa [n0.ne'] using h

/-- grp.presentations.relations.proof. A finite `p`-group `G ≠ 1` that needs `d` generators and has a
presentation with `d` generators and `r` relators satisfies `r > d ^ 2 / 4`. -/
theorem relations (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] [Nontrivial G]
    (hG : IsPGroup p G) (d r : ℕ) (hd : Group.rank G = d) (ρ : Fin r → FreeGroup (Fin d))
    (pres : PresentedGroup (Set.range ρ) ≃* G) : (r : ℝ) > (d : ℝ) ^ 2 / 4 := by
  let π : FreeGroup (Fin d) →* G := pres.toMonoidHom.comp (PresentedGroup.mk _)
  have sur : Function.Surjective π := pres.surjective.comp (PresentedGroup.mk_surjective _)
  have hker : π.ker = Subgroup.normalClosure (Set.range ρ) := by
    ext w
    rw [MonoidHom.mem_ker]
    change pres (PresentedGroup.mk _ w) = 1 ↔ _
    rw [map_eq_one_iff pres pres.injective]
    exact QuotientGroup.eq_one_iff w
  have hs : Subgroup.closure (Set.range fun i => π (.of i)) = ⊤ := by
    have := congrArg (Subgroup.map π) (FreeGroup.closure_range_of (Fin d))
    rwa [MonoidHom.map_closure, ← Set.range_comp, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.mpr sur] at this
  have hy (j i) : y (ZMod p) ρ π j i ∈ Is (ZMod p) G :=
    minimal _ hG hs hd _ (by rw [y_rel (ZMod p) hker]; exact zero_mem _) i
  have key := series (c (ZMod p) G) d r (Nat.card G) (c_zero _) (c_one _) (c_le _)
    (layers hs _ hy (exact (ZMod p) sur hker))
  have dr := enough π ρ hker
  have d0 : 0 < d := by
    rw [Nat.pos_iff_ne_zero]
    rintro rfl
    have : (⊥ : Subgroup G) = ⊤ := by simp at hs
    exact bot_ne_top this
  have d0' : (0 : ℝ) < d := by exact_mod_cast d0
  have r0 : (0 : ℝ) < r := by exact_mod_cast d0.trans_le dr
  have dr' : (d : ℝ) ≤ r := by exact_mod_cast dr
  have h := key (d / (2 * r)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  have e : (1 : ℝ) - d * (d / (2 * r)) + r * (d / (2 * r)) ^ 2 = (r - d ^ 2 / 4) / r := by
    field_simp; ring
  rw [e, div_pos_iff_of_pos_right r0] at h
  linarith

end Arche.Lessons.Presentations.Relations
