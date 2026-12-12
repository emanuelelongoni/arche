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

/-- quoted result: grp.zoo.q8-subgroup-lattice. For the list alone, use the
eight-element calculation in proper_comm to restrict each possible overgroup. -/
private theorem latticeQ (H : Subgroup Q) :
    H = ⊥ ∨ H = zpowers (a 2) ∨ H = zpowers (a 1) ∨ H = zpowers (xa 0) ∨
    H = zpowers (xa 1) ∨ H = ⊤ := by
  by_cases top : H = ⊤
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr top))))
  have gen (x : Q) (hx : x ∈ H)
      (cover : ∀ t : Q, x * t = t * x → t = 1 ∨ t = x ∨ t = x*x ∨ t = x⁻¹) :
      H = zpowers x := by
    refine le_antisymm (fun t ht => ?_) (zpowers_le.mpr hx)
    have m := mem_zpowers x
    rcases cover t (proper_comm H top x t hx ht).eq with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact m
    · exact mul_mem m m
    · exact inv_mem m
  by_cases ha : a 1 ∈ H
  · exact .inr (.inr (.inl (gen _ ha (by decide))))
  by_cases hb : xa 0 ∈ H
  · exact .inr (.inr (.inr (.inl (gen _ hb (by decide)))))
  by_cases hc : xa 1 ∈ H
  · exact .inr (.inr (.inr (.inr (.inl (gen _ hc (by decide))))))
  by_cases bot : H = ⊥
  · exact .inl bot
  refine .inr (.inl (le_antisymm (fun t ht => ?_) (zpowers_le.mpr (shared H bot))))
  have cases : ∀ z : Q, z = 1 ∨ z = a 2 ∨ z = a 1 ∨ z⁻¹ = a 1 ∨
      z = xa 0 ∨ z⁻¹ = xa 0 ∨ z = xa 1 ∨ z⁻¹ = xa 1 := by decide
  rcases cases t with rfl | rfl | rfl | e | rfl | e | rfl | e
  · exact one_mem _
  · exact mem_zpowers _
  · exact (ha ht).elim
  · exact (ha (e ▸ H.inv_mem ht)).elim
  · exact (hb ht).elim
  · exact (hb (e ▸ H.inv_mem ht)).elim
  · exact (hc ht).elim
  · exact (hc (e ▸ H.inv_mem ht)).elim

/-- grp.products.q8-is-no-product.proof-every-subgroup-contains-minus-one,
subgroups. The generator xa 1 is −C, inverse to C, so gives the same subgroup. -/
private theorem subgroups (H : Subgroup Q) :
    (H ≠ ⊥ → a 2 ∈ H) ∧ (H ≠ ⊤ → IsCyclic H) := by
  have sq (x : Q) (e : x*x = a 2) : a 2 ∈ zpowers x :=
    e ▸ (zpowers x).mul_mem (mem_zpowers x) (mem_zpowers x)
  rcases latticeQ H with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h => (h rfl).elim, fun _ =>
      (Subgroup.isCyclic_iff_exists_zpowers_eq _).mpr ⟨1, by simp⟩⟩
  · exact ⟨fun _ => mem_zpowers _, fun _ => inferInstance⟩
  · exact ⟨fun _ => sq _ (by decide), fun _ => inferInstance⟩
  · exact ⟨fun _ => sq _ (by decide), fun _ => inferInstance⟩
  · exact ⟨fun _ => sq _ (by decide), fun _ => inferInstance⟩
  · exact ⟨fun _ => mem_top _, fun h => (h rfl).elim⟩

/-- grp.products.q8-is-no-product.proof-every-subgroup-contains-minus-one. -/
theorem everySubgroupContainsMinusOne (H K : Subgroup Q) (h : H ≠ ⊤) (k : K ≠ ⊤) :
    (H ⊓ K = ⊥ → (H = ⊥ ∨ K = ⊥) ∧ (H : Set Q) * (K : Set Q) ≠ Set.univ) ∧
    ((∀ x ∈ H, ∀ y ∈ K, Commute x y) → (H : Set Q) * (K : Set Q) ≠ Set.univ) ∧
    ¬ H.IsComplement' K ∧
    ¬ ((H : Set Q) * (K : Set Q) = Set.univ ∧ ∀ x ∈ H, ∀ y ∈ K, Commute x y) := by
  -- subgroups: grp.foundations.cyclic-is-abelian via IsCyclic.commGroup
  have inside (L : Subgroup Q) (hl : L ≠ ⊤) (x y : Q) (hx : x ∈ L) (hy : y ∈ L) :
      x*y = y*x := by
    let _ := (subgroups L).2 hl
    exact congrArg Subtype.val (IsCyclic.commGroup.mul_comm (⟨x,hx⟩ : L) ⟨y,hy⟩)
  -- trivial-meet
  have part1 (meet : H ⊓ K = ⊥) :
      (H = ⊥ ∨ K = ⊥) ∧ (H : Set Q) * (K : Set Q) ≠ Set.univ := by
    have trivial : H = ⊥ ∨ K = ⊥ := by
      by_contra! hn
      have m : a 2 ∈ H ⊓ K := ⟨(subgroups H).1 hn.1, (subgroups K).1 hn.2⟩
      rw [meet, Subgroup.mem_bot] at m
      exact (by decide : (a 2 : Q) ≠ 1) m
    refine ⟨trivial, ?_⟩
    rcases trivial with rfl | rfl
    · simpa using k
    · simpa using h
  -- commuting-factors (core)
  have part2 (cross : ∀ x ∈ H, ∀ y ∈ K, Commute x y)
      (full : (H : Set Q) * (K : Set Q) = Set.univ) : False := by
    have ab (g g' : Q) : Commute g g' := by
      have factor (t : Q) : t ∈ (H : Set Q) * (K : Set Q) := full.symm ▸ Set.mem_univ t
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp (factor g)
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp (factor g')
      change x*y*(u*v) = u*v*(x*y)
      calc
        _ = x*u*(y*v) := by rw [mul_assoc, ← mul_assoc y u, (cross u hu y hy).symm.eq, mul_assoc, mul_assoc]
        _ = u*x*(v*y) := by rw [inside H h x u hx hu, inside K k y v hy hv]
        _ = _ := by rw [mul_assoc, ← mul_assoc x v, (cross x hx v hv).eq, mul_assoc, mul_assoc]
    -- quoted result: grp.zoo.q8-multiplication. A = a 1, B = xa 0,
    -- AB = C = xa 3 and BA = −C = xa 1 under matrixOf.
    have abC : (a 1 : Q) * xa 0 = xa 3 := by decide
    have baC : (xa 0 : Q) * a 1 = xa 1 := by decide
    exact (by decide : (xa 3 : Q) ≠ xa 1) (abC.symm.trans ((ab (a 1) (xa 0)).eq.trans baC))
  -- consequences
  refine ⟨part1, part2, ?_, fun c => part2 c.2 c.1⟩
  intro c
  rcases (part1 c.disjoint.eq_bot).1 with rfl | rfl
  · exact k (by simpa using c.sup_eq_top)
  · exact h (by simpa using c.sup_eq_top)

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
