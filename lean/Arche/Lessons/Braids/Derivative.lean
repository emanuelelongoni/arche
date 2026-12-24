import Arche.Lessons.Braids.Burau
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The module of differentials of a group with weights (`grp.braids.derivative`)

`Λ = ℤ[t, t⁻¹]` is the ring of `Burau.lean`. A homomorphism `φ` from `G` to the powers of `t` is given by
its exponents: `φ : G →* Multiplicative ℤ`, and `wt φ g = t^{φ(g)}` is its value in `Λ`.
-/

namespace Arche.Lessons.Braids.Derivative
open LaurentPolynomial Burau

section Module
variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)

/-- The power of `t` that belongs to `g`. -/
noncomputable def wt (g : G) : Λ := T (φ g).toAdd

@[simp] lemma wt_one : wt φ 1 = 1 := by simp [wt]
lemma wt_mul (g h : G) : wt φ (g * h) = wt φ g * wt φ h := by
  rw [wt, map_mul, toAdd_mul, T_add]; rfl
lemma wt_mul_inv (g : G) : wt φ g * wt φ g⁻¹ = 1 := by rw [← wt_mul, mul_inv_cancel, wt_one]

/-- The relations `d(gh) = dg + φ(g) dh` in the free module on `G`. -/
noncomputable def relations : Submodule Λ (G →₀ Λ) :=
  Submodule.span Λ (Set.range fun q : G × G =>
    Finsupp.single (q.1 * q.2) 1 - (Finsupp.single q.1 1 + wt φ q.1 • Finsupp.single q.2 1))

/-- The module `M(G,φ)`: one generator for each element of `G`, and the relations above. -/
abbrev M : Type _ := (G →₀ Λ) ⧸ relations φ

/-- The generator `dg`. -/
noncomputable def d (g : G) : M φ := Submodule.Quotient.mk (Finsupp.single g 1)

lemma d_mul (g h : G) : d φ (g * h) = d φ g + wt φ g • d φ h := by
  have := (Submodule.Quotient.mk_eq_zero (relations φ)).2 (Submodule.subset_span ⟨(g, h), rfl⟩)
  rwa [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
    sub_eq_zero] at this

@[simp] lemma d_one : d φ 1 = 0 := by simpa using d_mul φ 1 1

lemma d_inv (g : G) : d φ g⁻¹ = -(wt φ g⁻¹ • d φ g) := by
  have := d_mul φ g⁻¹ g
  rw [inv_mul_cancel, d_one] at this
  exact eq_neg_of_add_eq_zero_left this.symm

variable {φ}

/-- A map with the product rule gives a linear map on `M(G,φ)`. -/
noncomputable def ofRule {V : Type*} [AddCommGroup V] [Module Λ V] (D : G → V)
    (h : ∀ a b, D (a * b) = D a + wt φ a • D b) : M φ →ₗ[Λ] V :=
  (relations φ).liftQ (Finsupp.linearCombination Λ D) (by
    rw [relations, Submodule.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    simp [h])

@[simp] lemma ofRule_d {V : Type*} [AddCommGroup V] [Module Λ V] (D : G → V) (h) (g : G) :
    ofRule (φ := φ) D h (d φ g) = D g := by
  change Finsupp.linearCombination Λ D (Finsupp.single g 1) = _
  simp

lemma hom_ext {V : Type*} [AddCommGroup V] [Module Λ V] {f f' : M φ →ₗ[Λ] V}
    (h : ∀ g, f (d φ g) = f' (d φ g)) : f = f' := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext'
  intro g
  apply LinearMap.ext_ring
  exact h g

lemma span_d : Submodule.span Λ (Set.range (d φ)) = ⊤ := by
  have : (Submodule.span Λ (Set.range (d φ))).mkQ = 0 := hom_ext fun g => by
    rw [Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨g, rfl⟩
  rw [← Submodule.ker_mkQ (Submodule.span Λ (Set.range (d φ))), this, LinearMap.ker_zero]

end Module

/-! ### Step 1: the free group -/

/-- The pairs of a vector `v ∈ Λ^n` and a power `t^k`. -/
@[ext] structure Pair (n : ℕ) where
  v : Fin n → Λ
  k : Multiplicative ℤ

namespace Pair
variable {n : ℕ}

noncomputable instance : Mul (Pair n) := ⟨fun a b => ⟨a.v + (T a.k.toAdd : Λ) • b.v, a.k * b.k⟩⟩
noncomputable instance : One (Pair n) := ⟨⟨0, 1⟩⟩
noncomputable instance : Inv (Pair n) := ⟨fun a => ⟨-((T (-a.k.toAdd) : Λ) • a.v), a.k⁻¹⟩⟩

@[simp] lemma mul_v (a b : Pair n) : (a * b).v = a.v + (T a.k.toAdd : Λ) • b.v := rfl
@[simp] lemma mul_k (a b : Pair n) : (a * b).k = a.k * b.k := rfl
@[simp] lemma one_v : (1 : Pair n).v = 0 := rfl
@[simp] lemma one_k : (1 : Pair n).k = 1 := rfl

/-- The product `(v,t^k)(v',t^l) = (v + t^k v', t^{k+l})` makes the pairs a group. -/
noncomputable instance : Group (Pair n) := Group.ofLeftAxioms
  (fun a b c => Pair.ext (by
    rw [mul_v, mul_v, mul_v, mul_v, mul_k, toAdd_mul, T_add, smul_add, smul_smul, add_assoc])
    (mul_assoc _ _ _))
  (fun a => Pair.ext (by simp) (one_mul _))
  (fun a => Pair.ext (by
    change -((T (-a.k.toAdd) : Λ) • a.v) + (T (a.k⁻¹).toAdd : Λ) • a.v = 0
    simp) (inv_mul_cancel a.k))

/-- The second component is a homomorphism. -/
noncomputable def snd (n : ℕ) : Pair n →* Multiplicative ℤ where
  toFun := k
  map_one' := rfl
  map_mul' _ _ := rfl
end Pair

variable {n : ℕ}

/-- The homomorphism from the free group with `x_i ↦ (e_i, φ(x_i))`. -/
noncomputable def toPair (φ : FreeGroup (Fin n) →* Multiplicative ℤ) :
    FreeGroup (Fin n) →* Pair n :=
  FreeGroup.lift fun i => ⟨Pi.single i 1, φ (.of i)⟩

lemma toPair_k (φ : FreeGroup (Fin n) →* Multiplicative ℤ) (g) : (toPair φ g).k = φ g := by
  have : (Pair.snd n).comp (toPair φ) = φ := FreeGroup.ext_hom _ _ fun i => by simp [toPair, Pair.snd]
  exact DFunLike.congr_fun this g

/-- The first component gives a linear map `M(F,φ) → Λ^n`. -/
noncomputable def coords (φ : FreeGroup (Fin n) →* Multiplicative ℤ) : M φ →ₗ[Λ] (Fin n → Λ) :=
  ofRule (fun g => (toPair φ g).v) fun a b => by rw [map_mul, Pair.mul_v, toPair_k, wt]

@[simp] lemma coords_x (φ : FreeGroup (Fin n) →* Multiplicative ℤ) (i : Fin n) :
    coords φ (d φ (.of i)) = Pi.single i 1 := by simp [coords, toPair]

/-- The `dx_i` generate, by the rules for products and inverses. -/
lemma span_x (φ : FreeGroup (Fin n) →* Multiplicative ℤ) :
    Submodule.span Λ (Set.range fun i => d φ (.of i)) = ⊤ := by
  rw [eq_top_iff, ← span_d, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  rw [SetLike.mem_coe]
  induction g using FreeGroup.induction_on with
  | one => simp
  | of i => exact Submodule.subset_span ⟨i, rfl⟩
  | inv_of i h => rw [d_inv]; exact neg_mem (Submodule.smul_mem _ _ h)
  | mul a b ha hb => rw [d_mul]; exact add_mem ha (Submodule.smul_mem _ _ hb)

/-- Step 1. The basis `dx_1, …, dx_n` of `M(F,φ)`. -/
noncomputable def basis (φ : FreeGroup (Fin n) →* Multiplicative ℤ) : Module.Basis (Fin n) Λ (M φ) :=
  Module.Basis.mk (v := fun i => d φ (.of i))
    (LinearIndependent.of_comp (coords φ) (by
      have : (coords φ ∘ fun i => d φ (.of i)) = Pi.basisFun Λ (Fin n) := by
        funext i; simp
      rw [this]; exact (Pi.basisFun Λ (Fin n)).linearIndependent))
    (span_x φ).ge

@[simp] lemma basis_apply (φ : FreeGroup (Fin n) →* Multiplicative ℤ) (i : Fin n) :
    basis φ i = d φ (.of i) := by simp [basis]

/-! ### Steps 2 and 3: relators -/

section Quotient
variable (R : Set (FreeGroup (Fin n))) (φ : PresentedGroup R →* Multiplicative ℤ)

/-- The composition of `φ` with `F → G`. -/
abbrev up : FreeGroup (Fin n) →* Multiplicative ℤ := φ.comp (PresentedGroup.mk R)

/-- The submodule generated by all `dr` with `r ∈ R`. -/
noncomputable def U : Submodule Λ (M (up R φ)) := Submodule.span Λ (d (up R φ) '' R)

/-- Step 2. `du ∈ U` for all `u` in the normal subgroup generated by `R`. -/
lemma d_mem_U {u : FreeGroup (Fin n)} (hu : u ∈ Subgroup.normalClosure R) :
    d (up R φ) u ∈ U R φ := by
  have w1 : ∀ u ∈ Subgroup.normalClosure R, wt (up R φ) u = 1 := fun u hu => by
    have : PresentedGroup.mk R u = 1 := (QuotientGroup.eq_one_iff u).2 hu
    simp [wt, this]
  rw [Subgroup.normalClosure] at hu
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨r, hr, hx⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨g, rfl⟩ := isConj_iff.1 hx
    have e : d (up R φ) (g * r * g⁻¹) = wt (up R φ) g • d (up R φ) r := by
      rw [d_mul, d_mul, d_inv, wt_mul, w1 r (Subgroup.subset_normalClosure hr), mul_one, smul_neg,
        smul_smul, wt_mul_inv, one_smul]
      abel
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩)
  | one => simp
  | mul a b ha _ iha ihb =>
    rw [d_mul, w1 a ha, one_smul]; exact add_mem iha ihb
  | inv a ha iha =>
    rw [d_inv, w1 a⁻¹ (inv_mem ha), one_smul]; exact neg_mem iha

/-- The map `dg ↦ dḡ`. -/
noncomputable def down : (M (up R φ) ⧸ U R φ) →ₗ[Λ] M φ :=
  (U R φ).liftQ (ofRule (fun g => d φ (PresentedGroup.mk R g)) fun a b => by
    rw [map_mul, d_mul]; rfl) (by
    rw [U, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    simp [PresentedGroup.one_of_mem hr])

lemma down_d (g : FreeGroup (Fin n)) :
    down R φ (Submodule.Quotient.mk (d _ g)) = d φ (PresentedGroup.mk R g) := by
  rw [down, Submodule.liftQ_apply, ofRule_d]

/-- The class of `dg` modulo `U` depends only on `ḡ`. -/
lemma class_eq {g h : FreeGroup (Fin n)} (e : PresentedGroup.mk R g = PresentedGroup.mk R h) :
    (Submodule.Quotient.mk (d (up R φ) g) : M (up R φ) ⧸ U R φ) =
      Submodule.Quotient.mk (d _ h) := by
  have hu : g⁻¹ * h ∈ Subgroup.normalClosure R := QuotientGroup.eq.1 e
  have := d_mul (up R φ) g (g⁻¹ * h)
  rw [mul_inv_cancel_left] at this
  rw [this, eq_comm, Submodule.Quotient.eq, add_sub_cancel_left]
  exact Submodule.smul_mem _ _ (d_mem_U R φ hu)

/-- The map `dḡ ↦ dg + U`. -/
noncomputable def back : M φ →ₗ[Λ] (M (up R φ) ⧸ U R φ) :=
  ofRule (fun g => Submodule.Quotient.mk (d _ (PresentedGroup.mk_surjective R g).choose))
    fun a b => by
      have ha := (PresentedGroup.mk_surjective R a).choose_spec
      have hb := (PresentedGroup.mk_surjective R b).choose_spec
      have hab := (PresentedGroup.mk_surjective R (a * b)).choose_spec
      have e : wt φ a = wt (up R φ) (PresentedGroup.mk_surjective R a).choose := by
        rw [wt, wt, MonoidHom.comp_apply, ha]
      rw [e, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, ← d_mul]
      exact class_eq R φ (by rw [hab, map_mul, ha, hb])

lemma back_d (g : FreeGroup (Fin n)) :
    back R φ (d φ (PresentedGroup.mk R g)) = Submodule.Quotient.mk (d _ g) := by
  rw [back, ofRule_d]
  exact class_eq R φ (PresentedGroup.mk_surjective R _).choose_spec

/-- Step 3. `M(F,φ)/U` is isomorphic to `M(G,φ)`. -/
noncomputable def quotEquiv : (M (up R φ) ⧸ U R φ) ≃ₗ[Λ] M φ :=
  LinearEquiv.ofLinearMap (down R φ) (back R φ)
    (hom_ext fun g => by
      obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective R g
      rw [LinearMap.comp_apply, back_d, down_d]; rfl)
    (Submodule.linearMap_qext _ (hom_ext fun g => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, down_d, back_d]; rfl))

lemma quotEquiv_d (g : FreeGroup (Fin n)) :
    quotEquiv R φ (Submodule.Quotient.mk (d _ g)) = d φ (PresentedGroup.mk R g) := down_d R φ g

end Quotient

/-! ### Step 4: isomorphisms -/

/-- The map `dg ↦ dψ(g)` for a homomorphism `ψ` that respects the weights. -/
noncomputable def push {G G' : Type*} [Group G] [Group G'] {φ : G →* Multiplicative ℤ}
    {φ' : G' →* Multiplicative ℤ} (ψ : G →* G') (h : ∀ g, φ' (ψ g) = φ g) : M φ →ₗ[Λ] M φ' :=
  ofRule (fun g => d φ' (ψ g)) fun a b => by rw [map_mul, d_mul, wt, h, wt]

@[simp] lemma push_d {G G' : Type*} [Group G] [Group G'] {φ : G →* Multiplicative ℤ}
    {φ' : G' →* Multiplicative ℤ} (ψ : G →* G') (h : ∀ g, φ' (ψ g) = φ g) (g : G) :
    push ψ h (d φ g) = d φ' (ψ g) := ofRule_d _ _ g

/-- Step 4. -/
noncomputable def isoEquiv {G G' : Type*} [Group G] [Group G'] {φ : G →* Multiplicative ℤ}
    {φ' : G' →* Multiplicative ℤ} (ψ : G ≃* G') (h : ∀ g, φ' (ψ g) = φ g) : M φ ≃ₗ[Λ] M φ' :=
  LinearEquiv.ofLinearMap (push ψ.toMonoidHom h)
    (push ψ.symm.toMonoidHom fun g => by
      have := h (ψ.symm g); rw [ψ.apply_symm_apply] at this; exact this.symm)
    (hom_ext fun g => by simp) (hom_ext fun g => by simp)

/-- `grp.braids.derivative.proof`. -/
theorem derivative :
    -- the rules for `1` and for inverses, and the value on a conjugate
    (∀ (G : Type*) [Group G] (φ : G →* Multiplicative ℤ),
      (∀ g h, d φ (g * h) = d φ g + wt φ g • d φ h) ∧ d φ 1 = 0 ∧
      (∀ g, d φ g⁻¹ = -((T (-(φ g).toAdd) : Λ) • d φ g)) ∧
      ∀ m l, φ m = .ofAdd 1 → φ l = .ofAdd 1 →
        d φ (m * l * m⁻¹) = (1 - t) • d φ m + t • d φ l) ∧
    -- (a)
    (∀ (n : ℕ) (φ : FreeGroup (Fin n) →* Multiplicative ℤ),
      ∃ b : Module.Basis (Fin n) Λ (M φ), ∀ i, b i = d φ (.of i)) ∧
    -- (b)
    (∀ (n : ℕ) (R : Set (FreeGroup (Fin n))) (φ : PresentedGroup R →* Multiplicative ℤ),
      ∃ e : (M (φ.comp (PresentedGroup.mk R)) ⧸
          Submodule.span Λ (d (φ.comp (PresentedGroup.mk R)) '' R)) ≃ₗ[Λ] M φ,
        ∀ g, e (Submodule.Quotient.mk (d _ g)) = d φ (PresentedGroup.mk R g)) ∧
    -- (c)
    ∀ (G G' : Type*) [Group G] [Group G'] (φ : G →* Multiplicative ℤ) (φ' : G' →* Multiplicative ℤ)
      (ψ : G ≃* G'), φ'.comp ψ.toMonoidHom = φ →
        ∃ e : M φ ≃ₗ[Λ] M φ', ∀ g, e (d φ g) = d φ' (ψ g) := by
  refine ⟨fun G _ φ => ⟨d_mul φ, d_one φ, fun g => ?_, fun m l hm hl => ?_⟩,
    fun n φ => ⟨basis φ, basis_apply φ⟩, fun n R φ => ⟨quotEquiv R φ, quotEquiv_d R φ⟩,
    fun G G' _ _ φ φ' ψ h => ⟨isoEquiv ψ (DFunLike.congr_fun h), push_d ψ.toMonoidHom (DFunLike.congr_fun h)⟩⟩
  · rw [d_inv, wt, map_inv, toAdd_inv]
  · have h1 : wt φ (m * l) * wt φ m⁻¹ = t := by
      have : φ (m * l * m⁻¹) = .ofAdd 1 := by
        rw [map_mul, map_mul, map_inv, hm, hl, mul_inv_cancel_comm]
      rw [← wt_mul, wt, this]; rfl
    have h2 : wt φ m = t := by rw [wt, hm]; rfl
    rw [d_mul, d_mul, d_inv, smul_neg, smul_smul, h1, h2, sub_smul, one_smul]; abel

end Arche.Lessons.Braids.Derivative
