import Mathlib

namespace Arche.Lessons.Products.QuaternionNoProduct

open QuaternionGroup Subgroup
open scoped Pointwise

local notation "Q" => QuaternionGroup 2

/-- Source: grp.products.q8-is-no-product.proof-every-subgroup-contains-minus-one.
Instead of importing the subgroup lattice, square a nonidentity element if necessary. -/
private theorem shared (H : Subgroup Q) (h : H ≠ ⊥) : a 2 ∈ H := by
  obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp h
  have ne : (x : Q) ≠ 1 := fun e => hx (Subtype.ext e)
  rcases (by decide : ∀ t : Q, t ≠ 1 → t = a 2 ∨ t * t = a 2) x ne with e | e
  · exact e ▸ x.property
  · exact e ▸ H.mul_mem x.property x.property

set_option maxHeartbeats 1500000 in
/-- Source: grp.products.q8-is-no-product.proof-every-subgroup-contains-minus-one.
Check directly that a noncommuting pair generates all eight elements. -/
private theorem proper_comm (H : Subgroup Q) (h : H ≠ ⊤)
    (x y : Q) (hx : x ∈ H) (hy : y ∈ H) : Commute x y := by
  by_contra hn
  apply h
  refine top_unique fun t _ => ?_
  have cover : ∀ u v : Q, u * v ≠ v * u → ∀ w : Q,
      w = 1 ∨ w = u ∨ w = v ∨ w = u*v ∨ w = u*u ∨
      w = u⁻¹ ∨ w = v⁻¹ ∨ w = v*u := by decide
  rcases cover x y hn t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H.one_mem
  · exact hx
  · exact hy
  · exact H.mul_mem hx hy
  · exact H.mul_mem hx hx
  · exact H.inv_mem hx
  · exact H.inv_mem hy
  · exact H.mul_mem hy hx

/-- Source: grp.products.q8-is-no-product, both parts for proper subgroups. -/
theorem noProduct (H K : Subgroup Q) (h : H ≠ ⊤) (k : K ≠ ⊤) :
    (H ⊓ K = ⊥ → (H = ⊥ ∨ K = ⊥) ∧ (H : Set Q) * (K : Set Q) ≠ Set.univ) ∧
    ((∀ x ∈ H, ∀ y ∈ K, Commute x y) → (H : Set Q) * (K : Set Q) ≠ Set.univ) := by
  constructor
  · intro meet
    have trivial : H = ⊥ ∨ K = ⊥ := by
      by_contra! hn
      have m : a 2 ∈ H ⊓ K := ⟨shared H hn.1, shared K hn.2⟩
      rw [meet, Subgroup.mem_bot] at m
      exact (by decide : (a 2 : Q) ≠ 1) m
    refine ⟨trivial, ?_⟩
    rcases trivial with rfl | rfl
    · simpa using k
    · simpa using h
  · intro cross full
    have ab (g g' : Q) : Commute g g' := by
      have factor (t : Q) : t ∈ (H : Set Q) * (K : Set Q) := full.symm ▸ Set.mem_univ t
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp (factor g)
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp (factor g')
      exact ((proper_comm H h x u hx hu).mul_right (cross x hx v hv)).mul_left
        ((cross u hu y hy).symm.mul_right (proper_comm K k y v hy hv))
    exact (by decide : (a 1 : Q) * xa 0 ≠ xa 0 * a 1) (ab (a 1) (xa 0))

/-- Source: grp.products.q8-is-no-product, direct and semidirect obstruction. -/
theorem noComplement (H K : Subgroup Q) (h : H ≠ ⊤) (k : K ≠ ⊤) :
    ¬ H.IsComplement' K := by
  intro c
  rcases ((noProduct H K h k).1 c.disjoint.eq_bot).1 with rfl | rfl
  · exact k (by simpa using c.sup_eq_top)
  · exact h (by simpa using c.sup_eq_top)

noncomputable section

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- Source: grp.zoo.q8, the diagonal generator. -/
def A : M := !![Complex.I, 0; 0, -Complex.I]

/-- Source: grp.zoo.q8, the real generator. -/
def B : M := !![0, 1; -1, 0]

/-- Source: grp.zoo.q8, the product AB. -/
def C : M := !![0, Complex.I; Complex.I, 0]

/-- Source: grp.zoo.q8. Mathlib writes x first, so xa 1 maps to BA = -C. -/
def matrixOf (g : Q) : M :=
  if g = a 0 then 1 else if g = a 1 then A else if g = a 2 then -1 else
  if g = a 3 then -A else if g = xa 0 then B else if g = xa 1 then -C else
  if g = xa 2 then -B else C

/-- Source: grp.zoo.q8, normal forms in Mathlib's model. -/
private theorem casesQ : ∀ g : Q, g = a 0 ∨ g = a 1 ∨ g = a 2 ∨ g = a 3 ∨
    g = xa 0 ∨ g = xa 1 ∨ g = xa 2 ∨ g = xa 3 := by decide

set_option maxHeartbeats 3000000 in
/-- Source: grp.zoo.q8-multiplication, checked on the eight normal forms. -/
def representation : Q →* M where
  toFun := matrixOf
  map_one' := rfl
  map_mul' := by
    intro g t
    rcases casesQ g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases casesQ t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp (config := {decide := true}) only [matrixOf, ite_true, ite_false]
    all_goals simp [neg_mul, mul_neg, A, B, C]
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;> simp

/-- Source: grp.products.q8-is-no-product and grp.zoo.q8.
A nontrivial kernel would kill a 2, whose matrix is minus the identity. -/
def matrixIso : Q ≃* representation.toHomUnits.range := by
  apply MonoidHom.ofInjective
  apply (MonoidHom.ker_eq_bot_iff _).mp
  by_contra hn
  have e := MonoidHom.mem_ker.mp (shared _ hn)
  have bad : (-1 : M) = 1 := congrArg Units.val e
  have := congrArg (fun m : M => m 0 0) bad
  norm_num at this

/-- Source: grp.zoo.q8. The underlying matrices of the target are exactly the listed eight. -/
theorem matrixRange : Set.range (fun u : representation.toHomUnits.range => (u.val : M)) =
    {1, -1, A, -A, B, -B, C, -C} := by
  ext m
  constructor
  · rintro ⟨⟨_, g, rfl⟩, rfl⟩
    change matrixOf g ∈ _
    rcases casesQ g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [matrixOf]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨matrixIso (a 0), rfl⟩
    · exact ⟨matrixIso (a 2), rfl⟩
    · exact ⟨matrixIso (a 1), rfl⟩
    · exact ⟨matrixIso (a 3), rfl⟩
    · exact ⟨matrixIso (xa 0), rfl⟩
    · exact ⟨matrixIso (xa 2), rfl⟩
    · exact ⟨matrixIso (xa 3), rfl⟩
    · exact ⟨matrixIso (xa 1), rfl⟩

-- #print axioms noProduct
-- #print axioms noComplement
-- #print axioms matrixIso
-- #print axioms matrixRange

end
end Arche.Lessons.Products.QuaternionNoProduct
