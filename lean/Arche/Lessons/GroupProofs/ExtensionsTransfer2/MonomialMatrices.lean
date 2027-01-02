import Arche.Lessons.GroupProofs.ExtensionsTransfer2.Shared

/-! The transfer by monomial matrices: `V = π ∘ M`, with `M(g)` the matrix of `g` for the transversal. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ExtensionsTransfer2.MonomialMatrices

open Shared

variable {G : Type*} [Group G] {H : Subgroup G} {ι κ : Type*}

/-- A monomial matrix `(σ, a)`: the entry `aᵢ` stands in row `σ(i)` and column `i`. -/
@[ext] structure Monomial (H : Type*) (ι : Type*) where
  /-- the row of the entry of each column -/
  perm : Equiv.Perm ι
  /-- the entry of each column -/
  entry : ι → H

namespace Monomial

variable {K : Type*} [Group K]

/-- `(σ, a)(τ, b) = (στ, (a_{τ(i)} bᵢ)ᵢ)`. -/
instance : Mul (Monomial K ι) := ⟨fun A B => ⟨A.perm * B.perm, fun i => A.entry (B.perm i) * B.entry i⟩⟩

@[simp] theorem mul_perm (A B : Monomial K ι) : (A * B).perm = A.perm * B.perm := rfl

@[simp] theorem mul_entry (A B : Monomial K ι) (i : ι) :
    (A * B).entry i = A.entry (B.perm i) * B.entry i := rfl

/-- The multiplication is associative. -/
theorem mul_assoc' (A B C : Monomial K ι) : A * B * C = A * (B * C) := by
  ext i <;> simp [mul_assoc]

/-- The diagonal matrix with the entries `k`. -/
def diag (k : ι → K) : Monomial K ι := ⟨1, k⟩

/-- The product of the entries, in `H/H'`. -/
def entryProd [Fintype ι] (A : Monomial K ι) : Group.Abelianization K := ∏ i, Group.Abelianization.of (A.entry i)

theorem entryProd_mul [Fintype ι] (A B : Monomial K ι) :
    entryProd (A * B) = entryProd A * entryProd B := by
  simp only [entryProd, mul_entry, map_mul, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp B.perm fun i => Group.Abelianization.of (A.entry i)]

/-- `π(D̄ A D) = π(A)` for the diagonal matrices of `k⁻¹` and `k`. -/
theorem entryProd_conj [Fintype ι] (k : ι → K) (A : Monomial K ι) :
    entryProd (diag (fun i => (k i)⁻¹) * A * diag k) = entryProd A := by
  have h : entryProd (diag (fun i => (k i)⁻¹)) * entryProd (diag k) = 1 := by
    rw [← entryProd_mul]
    simp [entryProd, diag]
  rw [entryProd_mul, entryProd_mul, mul_right_comm, h, one_mul]

end Monomial

open Monomial

/-- The matrix of `g` for the transversal `t`. -/
noncomputable def mat {t : ι → G} (ht : IsTransversal H t) (g : G) : Monomial H ι :=
  ⟨perm ht g, factor ht g⟩

/-- `M(gg') = M(g) M(g')`. -/
theorem mat_mul {t : ι → G} (ht : IsTransversal H t) (g g' : G) :
    mat ht (g * g') = mat ht g * mat ht g' := by
  ext i
  · exact (idx_factor_mul ht g g' i).1
  · exact congrArg Subtype.val (idx_factor_mul ht g g' i).2

/-- The matrix of `g` for the transversal `tᵢ kᵢ` is `D̄ M(g) D`. -/
theorem mat_change {t t' : ι → G} (ht : IsTransversal H t) (ht' : IsTransversal H t') (k : ι → H)
    (hk : ∀ i, t' i = t i * k i) (g : G) :
    mat ht' g = diag (fun i => (k i)⁻¹) * mat ht g * diag k := by
  have hf (i : ι) := eq_of_mul_eq ht' (g := g) (i := i) (j := idx ht g i)
    (h := (k (idx ht g i))⁻¹ * factor ht g i * k i) (by
      rw [hk, hk, ← mul_assoc, mul_eq ht g i]; simp [mul_assoc])
  ext i
  · exact (hf i).1
  · exact congrArg Subtype.val (hf i).2

variable [Fintype ι] [Fintype κ]

theorem V_eq {t : ι → G} (ht : IsTransversal H t) (g : G) : V ht g = entryProd (mat ht g) := rfl

/-- Two transversals, numbered in any way by any two index sets, give the same value. -/
theorem same_value {t : ι → G} {s : κ → G} (ht : IsTransversal H t) (hs : IsTransversal H s)
    (g : G) : V hs g = V ht g := by
  obtain ⟨e, hs', he⟩ := exists_numbering ht hs
  rw [← renumber hs e hs' g, V_eq, mat_change ht hs' (fun i => ⟨(t i)⁻¹ * s (e i), QuotientGroup.eq.1 (he i)⟩)
    (fun i => by simp) g, entryProd_conj, V_eq]

/-- grp.extensions.transfer.proof-monomial-matrices. For a finite left transversal `t` of `H`, the coset
`V(g)` of the product of the factors is the same for every order of the factors and for every other
transversal, and `V` is a homomorphism `G → H/H'`; it is `π ∘ M`, with `M` the matrix of `g`. -/
theorem transfer_by_matrices {t : ι → G} (ht : IsTransversal H t) :
    (∀ (g : G) (n : ℕ) (e : Fin n ≃ ι),
      (Group.Abelianization.of (List.ofFn fun k => factor ht g (e k)).prod : Group.Abelianization H) = V ht g) ∧
    (∀ (s : κ → G) (hs : IsTransversal H s) (g : G), V hs g = V ht g) ∧
    ∃ φ : G →* Group.Abelianization H, ∀ g, φ g = V ht g ∧ φ g = entryProd (mat ht g) :=
  ⟨fun g _ e => (V_eq_ordered ht g e).symm, fun _ hs g => same_value ht hs g,
    MonoidHom.mk' (V ht) fun g g' => by rw [V_eq, mat_mul, entryProd_mul, ← V_eq, ← V_eq],
    fun _ => ⟨rfl, rfl⟩⟩

end Arche.Lessons.GroupProofs.ExtensionsTransfer2.MonomialMatrices
