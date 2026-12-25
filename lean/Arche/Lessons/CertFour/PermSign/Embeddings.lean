import Arche.Lessons.CertFour.PermSign.ParityReduces
import Arche.Lessons.Permutations.Cayley

set_option autoImplicit false

/-! `grp.permutations.embeds-in-alternating-and-linear-groups` and
`grp.permutations.finite-group-embeds-in-alternating-of-double-degree`. -/

namespace Arche.Lessons.CertFour.PermSign.Embeddings

open Equiv Equiv.Perm Shared ParityReduces

/-- `G` is isomorphic to a subgroup of `K`. -/
def EmbedsIn (G K : Type*) [Group G] [Group K] : Prop := ∃ H : Subgroup K, Nonempty (G ≃* H)

lemma embeds_of_injective {G K : Type*} [Group G] [Group K] (f : G →* K)
    (h : Function.Injective f) : EmbedsIn G K := ⟨f.range, ⟨MonoidHom.ofInjective h⟩⟩

/-- Cayley's theorem, as an injective homomorphism. -/
lemma cayley (G : Type*) [Group G] [Finite G] {n : ℕ} (hn : Nat.card G = n) :
    ∃ c : G →* Perm (Fin n), Function.Injective c := by
  obtain ⟨H, ⟨e⟩⟩ := (Permutations.Cayley.left_multiplication G).2.2.2 n inferInstance hn
  exact ⟨H.subtype.comp e.toMonoidHom, H.subtype_injective.comp e.injective⟩

/-! ### Two copies of the points -/

variable {n : ℕ}

/-- `δ(σ)` acts on both copies of the points, `i` and `i' = i + n`. -/
def double (n : ℕ) : Perm (Fin n) →* Perm (Fin n ⊕ Fin n) where
  toFun σ := Perm.sumCongr σ σ
  map_one' := by ext (x | x) <;> rfl
  map_mul' σ τ := by ext (x | x) <;> rfl

/-- `δ(σ) = σ σ'`, and the two factors have the sign of `σ`. -/
lemma sign_double (σ : Perm (Fin n)) : sign (double n σ) = 1 := by
  change sign (Perm.sumCongr σ σ) = 1
  have split : Perm.sumCongr σ σ = Perm.sumCongr σ 1 * Perm.sumCongr 1 σ := by ext (x | x) <;> rfl
  have sq : ∀ u : ℤˣ, u * u = 1 := Int.units_mul_self
  rw [split, Perm.sign_mul, sign_sumCongr, sign_sumCongr, Perm.sign_one, mul_one, one_mul, sq]

/-- The points `i` and `i + n` of `{1, …, 2n}`. -/
def number (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- Source: grp.permutations.embeds-in-alternating-and-linear-groups.proof-double-the-points. -/
theorem doubleThePoints (G : Type*) [Group G] [Finite G] (n : ℕ) (hn : Nat.card G = n) :
    EmbedsIn G (alternatingGroup (Fin (2 * n))) := by
  obtain ⟨c, hc⟩ := cayley G hn
  let δ : Perm (Fin n) →* Perm (Fin (2 * n)) := (number n).permCongrHom.toMonoidHom.comp (double n)
  have even : ∀ σ, δ σ ∈ alternatingGroup (Fin (2 * n)) := by
    intro σ
    rw [mem_alternatingGroup]
    exact (sign_permCongr (number n) (double n σ)).trans (sign_double σ)
  have inj : Function.Injective δ := by
    refine (number n).permCongrHom.injective.comp fun σ τ h => Equiv.ext fun i => ?_
    exact Sum.inl_injective (DFunLike.congr_fun h (Sum.inl i))
  refine embeds_of_injective ((δ.codRestrict _ even).comp c) fun x y h => ?_
  exact hc (inj (congrArg Subtype.val h))

/-! ### Two more points -/

/-- `σ` on the first `n` of the `n + 2` points. -/
def extend (n : ℕ) : Perm (Fin n) →* Perm (Fin n ⊕ Fin 2) where
  toFun σ := Perm.sumCongr σ 1
  map_one' := by ext (x | x) <;> rfl
  map_mul' σ τ := by ext (x | x) <;> rfl

/-- `τ`, the transposition of the two new points. -/
def τ (n : ℕ) : Perm (Fin n ⊕ Fin 2) := swap (Sum.inr 0) (Sum.inr 1)

/-- `e(σ) ∈ {0, 1}` with `sgn σ = (-1)^{e(σ)}`. -/
def e (σ : Perm (Fin n)) : ℕ := if sign σ = 1 then 0 else 1

lemma sign_eq_pow (σ : Perm (Fin n)) : sign σ = (-1) ^ e σ := by
  rcases Int.units_eq_one_or (sign σ) with h | h <;> simp [e, h]

lemma τ_sq : τ n ^ 2 = 1 := by rw [pow_two]; exact swap_mul_self _ _

/-- `τ` commutes with each `σ`: their supports are disjoint. -/
lemma τ_comm (σ : Perm (Fin n)) : Commute (τ n) (extend n σ) := by
  apply Disjoint.commute
  rintro (x | x)
  · exact Or.inl (swap_apply_of_ne_of_ne (by simp) (by simp))
  · exact Or.inr rfl

/-- `e(σ) + e(σ')` has the parity of `e(σσ')`. -/
lemma e_mul (σ σ' : Perm (Fin n)) : τ n ^ e (σ * σ') = τ n ^ (e σ + e σ') := by
  rcases Int.units_eq_one_or (sign σ) with h | h <;>
    rcases Int.units_eq_one_or (sign σ') with k | k <;> simp [e, h, k, Perm.sign_mul, τ_sq]

/-- `θ(σ) = σ τ^{e(σ)}`. -/
def θ (n : ℕ) : Perm (Fin n) →* Perm (Fin n ⊕ Fin 2) where
  toFun σ := extend n σ * τ n ^ e σ
  map_one' := by simp [e]
  map_mul' σ σ' := by
    rw [map_mul, e_mul, pow_add, mul_assoc, mul_assoc, ← mul_assoc (extend n σ') (τ n ^ e σ),
      ← ((τ_comm σ').pow_left (e σ)).eq, mul_assoc]

lemma sign_θ (σ : Perm (Fin n)) : sign (θ n σ) = 1 := by
  change sign (Perm.sumCongr σ 1 * τ n ^ e σ) = 1
  rw [Perm.sign_mul, sign_sumCongr, Perm.sign_one, mul_one, map_pow, τ, sign_swap (by simp), ← sign_eq_pow]
  exact Int.units_mul_self _

lemma θ_apply (σ : Perm (Fin n)) (i : Fin n) : θ n σ (Sum.inl i) = Sum.inl (σ i) := by
  have fix : (τ n ^ e σ) (Sum.inl i) = Sum.inl i :=
    pow_apply_eq_self_of_apply_eq_self (swap_apply_of_ne_of_ne (by simp) (by simp)) _
  change extend n σ ((τ n ^ e σ) (Sum.inl i)) = _
  rw [fix]; rfl

/-- Part 1 for the number of points `n + 2`. -/
lemma pad (G : Type*) [Group G] [Finite G] (n : ℕ) (hn : Nat.card G = n) :
    EmbedsIn G (alternatingGroup (Fin (n + 2))) := by
  obtain ⟨c, hc⟩ := cayley G hn
  let f : Perm (Fin n) →* Perm (Fin (n + 2)) := finSumFinEquiv.permCongrHom.toMonoidHom.comp (θ n)
  have even : ∀ σ, f σ ∈ alternatingGroup (Fin (n + 2)) := by
    intro σ
    rw [mem_alternatingGroup]
    exact (sign_permCongr finSumFinEquiv (θ n σ)).trans (sign_θ σ)
  have inj : Function.Injective f := by
    refine finSumFinEquiv.permCongrHom.injective.comp fun σ σ' h => Equiv.ext fun i => ?_
    have := DFunLike.congr_fun h (Sum.inl i)
    rw [θ_apply, θ_apply] at this
    exact Sum.inl_injective this
  refine embeds_of_injective ((f.codRestrict _ even).comp c) fun x y h => ?_
  exact hc (inj (congrArg Subtype.val h))

/-! ### Permutation matrices -/

/-- `P_σ`: column `i` has a `1` in row `σ i` and `0` elsewhere. -/
def P (F : Type*) [Field F] (σ : Perm (Fin n)) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun r i => if r = σ i then 1 else 0

variable {F : Type*} [Field F]

/-- `P_σ e_i = e_{σ i}`. -/
lemma P_basis (σ : Perm (Fin n)) (i : Fin n) :
    (P F σ).mulVec (Pi.single i 1) = Pi.single (σ i) 1 := by
  ext r
  simp [P, Pi.single_apply]

lemma P_mul (σ σ' : Perm (Fin n)) : P F σ * P F σ' = P F (σ * σ') := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, P_basis, P_basis, P_basis, Perm.mul_apply]

lemma P_one : P F (1 : Perm (Fin n)) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [P_basis, Matrix.one_mulVec, Perm.one_apply]

/-- `σ ↦ P_σ` as a homomorphism to the general linear group. -/
def matrices (F : Type*) [Field F] (n : ℕ) : Perm (Fin n) →* GL (Fin n) F where
  toFun σ := ⟨P F σ, P F σ⁻¹, by rw [P_mul, mul_inv_cancel, P_one],
    by rw [P_mul, inv_mul_cancel, P_one]⟩
  map_one' := Units.ext P_one
  map_mul' σ σ' := Units.ext (P_mul σ σ').symm

lemma matrices_injective : Function.Injective (matrices F n) := by
  refine (injective_iff_map_eq_one _).mpr fun σ h => Equiv.ext fun i => ?_
  have one : P F σ = 1 := congrArg Units.val h
  have := P_basis (F := F) σ i
  rw [one, Matrix.one_mulVec] at this
  by_contra ne
  have at_i := congrFun this i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (show i ≠ σ i from fun h => ne h.symm)] at at_i
  exact one_ne_zero at_i

/-- Source: grp.permutations.embeds-in-alternating-and-linear-groups.
proof-pad-with-a-transposition-and-use-permutation-matrices. -/
theorem padAndPermutationMatrices (G : Type*) [Group G] [Finite G] :
    ((∃ N : ℕ, EmbedsIn G (alternatingGroup (Fin N))) ∧
      ∀ n : ℕ, Nat.card G = n → 2 ≤ n → EmbedsIn G (alternatingGroup (Fin (n + 2)))) ∧
    ∀ (F : Type*) [Field F] (n : ℕ), Nat.card G = n → ∃ H : Subgroup (GL (Fin n) F),
      Nonempty (G ≃* H) ∧ ∀ M ∈ H, ∃ σ : Perm (Fin n),
        (M : Matrix (Fin n) (Fin n) F) = Matrix.of fun r i => if r = σ i then 1 else 0 := by
  refine ⟨⟨⟨_, pad G _ rfl⟩, fun n hn _ => pad G n hn⟩, fun F _ n hn => ?_⟩
  obtain ⟨c, hc⟩ := cayley G hn
  let f : G →* GL (Fin n) F := (matrices F n).comp c
  refine ⟨f.range, ⟨MonoidHom.ofInjective (matrices_injective.comp hc)⟩, ?_⟩
  rintro M ⟨g, rfl⟩
  exact ⟨c g, rfl⟩

end Arche.Lessons.CertFour.PermSign.Embeddings
