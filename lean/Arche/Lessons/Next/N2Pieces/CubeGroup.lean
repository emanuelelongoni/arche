import Arche.Lessons.Next.N2Pieces.Factors
import Arche.Lessons.SmallSimple.Alternating
import Mathlib.Algebra.Group.MinimalAxioms

/-! # The pieces of the cube group

Certificate for `grp.pieces.cube.proof`. -/

namespace Arche.Lessons.Next.N2Pieces.CubeGroup

open TauCeti Subgroup Factors Equiv

/-- The set `B` of the `(x, y, σ, τ)` with the three conditions. -/
structure B where
  x : Fin 8 → ZMod 3
  y : Fin 12 → ZMod 2
  σ : Perm (Fin 8)
  τ : Perm (Fin 12)
  sum_x : ∑ i, x i = 0
  sum_y : ∑ i, y i = 0
  sign_eq : Perm.sign σ = Perm.sign τ

theorem B.ext {a b : B} (hx : a.x = b.x) (hy : a.y = b.y) (hσ : a.σ = b.σ) (hτ : a.τ = b.τ) :
    a = b := by
  cases a; cases b; simp only at hx hy hσ hτ; subst hx hy hσ hτ; rfl

/-- A permutation moves the entries to their new places: the entry at `i` goes to the place `σ i`. -/
def move {n : ℕ} {A : Type*} (σ : Perm (Fin n)) (x : Fin n → A) : Fin n → A := fun i => x (σ⁻¹ i)

theorem move_place {n : ℕ} {A : Type*} (σ : Perm (Fin n)) (x : Fin n → A) (i : Fin n) :
    move σ x (σ i) = x i := by simp [move]

section move
variable {n : ℕ} {A : Type*} [AddCommGroup A] (σ τ : Perm (Fin n)) (x y : Fin n → A)

omit [AddCommGroup A] in
theorem move_mul : move (σ * τ) x = move σ (move τ x) := by
  funext i; simp [move, mul_inv_rev]
omit [AddCommGroup A] in
theorem move_one : move 1 x = x := by funext i; simp [move]
theorem move_add : move σ (x + y) = move σ x + move σ y := rfl
theorem move_neg : move σ (-x) = -move σ x := rfl
theorem move_zero : move σ (0 : Fin n → A) = 0 := rfl
/-- A permutation of the entries does not change their sum. -/
theorem sum_move : ∑ i, move σ x i = ∑ i, x i := Equiv.sum_comp σ⁻¹ x
end move

/-! ### Step 1: `B` is a group -/

instance : Mul B := ⟨fun a b => {
  x := a.x + move a.σ b.x
  y := a.y + move a.τ b.y
  σ := a.σ * b.σ
  τ := a.τ * b.τ
  sum_x := by simp only [Pi.add_apply, Finset.sum_add_distrib, sum_move, a.sum_x, b.sum_x, add_zero]
  sum_y := by simp only [Pi.add_apply, Finset.sum_add_distrib, sum_move, a.sum_y, b.sum_y, add_zero]
  sign_eq := by rw [map_mul, map_mul, a.sign_eq, b.sign_eq] }⟩

instance : One B := ⟨⟨0, 0, 1, 1, by simp, by simp, by simp⟩⟩

instance : Inv B := ⟨fun a => {
  x := -move a.σ⁻¹ a.x
  y := -move a.τ⁻¹ a.y
  σ := a.σ⁻¹
  τ := a.τ⁻¹
  sum_x := by simp only [Pi.neg_apply, Finset.sum_neg_distrib, sum_move, a.sum_x, neg_zero]
  sum_y := by simp only [Pi.neg_apply, Finset.sum_neg_distrib, sum_move, a.sum_y, neg_zero]
  sign_eq := by rw [map_inv, map_inv, a.sign_eq] }⟩

theorem mul_x (a b : B) : (a * b).x = a.x + move a.σ b.x := rfl
theorem mul_y (a b : B) : (a * b).y = a.y + move a.τ b.y := rfl
theorem mul_σ (a b : B) : (a * b).σ = a.σ * b.σ := rfl
theorem mul_τ (a b : B) : (a * b).τ = a.τ * b.τ := rfl

instance : Group B := Group.ofLeftAxioms
  (fun a b c => by
    apply B.ext
    · simp only [mul_x, mul_σ, move_add, move_mul, add_assoc]
    · simp only [mul_y, mul_τ, move_add, move_mul, add_assoc]
    · exact mul_assoc _ _ _
    · exact mul_assoc _ _ _)
  (fun a => B.ext ((zero_add _).trans (move_one _)) ((zero_add _).trans (move_one _))
    (one_mul _) (one_mul _))
  (fun a => B.ext (neg_add_cancel _) (neg_add_cancel _) (inv_mul_cancel _) (inv_mul_cancel _))

/-! ### Step 2: the kernel -/

/-- Forget how the corners and edges are turned. -/
def f : B →* Perm (Fin 8) × Perm (Fin 12) where
  toFun a := (a.σ, a.τ)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem mem_ker {a : B} : a ∈ f.ker ↔ a.σ = 1 ∧ a.τ = 1 := by
  rw [MonoidHom.mem_ker]; exact Prod.ext_iff

/-- In a vector with sum `0` the first `n` entries are free and the last one is determined. -/
def free (n : ℕ) (A : Type*) [AddCommGroup A] : {x : Fin (n + 1) → A // ∑ i, x i = 0} ≃ (Fin n → A) where
  toFun x i := x.1 i.castSucc
  invFun u := ⟨Fin.snoc (α := fun _ => A) u (-∑ i, u i), by simp [Fin.sum_univ_castSucc]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => by simp) i
    have := x.2
    rw [Fin.sum_univ_castSucc] at this
    simpa using (eq_neg_of_add_eq_zero_right this).symm
  right_inv u := by funext i; simp

/-- The kernel consists of the pairs `(x, y)` with the two sums `0`. -/
def kerEquiv : f.ker ≃
    {x : Fin 8 → ZMod 3 // ∑ i, x i = 0} × {y : Fin 12 → ZMod 2 // ∑ i, y i = 0} where
  toFun a := (⟨a.1.x, a.1.sum_x⟩, ⟨a.1.y, a.1.sum_y⟩)
  invFun p := ⟨⟨p.1.1, p.2.1, 1, 1, p.1.2, p.2.2, by simp⟩, mem_ker.2 ⟨rfl, rfl⟩⟩
  left_inv a := Subtype.ext (B.ext rfl rfl (mem_ker.1 a.2).1.symm (mem_ker.1 a.2).2.symm)
  right_inv _ := rfl

/-- The product in the kernel is addition. -/
theorem ker_mul (a b : f.ker) :
    ((a * b : f.ker) : B).x = a.1.x + b.1.x ∧ ((a * b : f.ker) : B).y = a.1.y + b.1.y := by
  constructor
  · change a.1.x + move a.1.σ b.1.x = _
    rw [(mem_ker.1 a.2).1, move_one]
  · change a.1.y + move a.1.τ b.1.y = _
    rw [(mem_ker.1 a.2).2, move_one]

theorem ker_comm (a b : f.ker) : a * b = b * a := kerEquiv.injective <| Prod.ext
  (Subtype.ext (by
    change ((a * b : f.ker) : B).x = ((b * a : f.ker) : B).x
    rw [(ker_mul a b).1, (ker_mul b a).1, add_comm]))
  (Subtype.ext (by
    change ((a * b : f.ker) : B).y = ((b * a : f.ker) : B).y
    rw [(ker_mul a b).2, (ker_mul b a).2, add_comm]))

theorem card_ker : Nat.card f.ker = 3 ^ 7 * 2 ^ 11 := by
  rw [Nat.card_congr (kerEquiv.trans (Equiv.prodCongr (free 7 (ZMod 3)) (free 11 (ZMod 2)))),
    Nat.card_prod, Nat.card_fun, Nat.card_fun]
  simp

def two : Nat.Primes := ⟨2, Nat.prime_two⟩
def three : Nat.Primes := ⟨3, Nat.prime_three⟩

instance : Finite f.ker := Nat.finite_of_card_ne_zero (by rw [card_ker]; positivity)

theorem factors_ker : compositionFactors f.ker =
    Multiset.replicate 7 (cyc three) + Multiset.replicate 11 (cyc two) := by
  rw [factors_of_abelian (Multiset.replicate 7 three + Multiset.replicate 11 two) ker_comm]
  · rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate]
  · rw [card_ker, product, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate,
      Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_replicate]
    rfl

/-! ### Step 3: the image -/

/-- The image `P` consists of the pairs with the same sign. -/
theorem mem_range {p : Perm (Fin 8) × Perm (Fin 12)} :
    p ∈ f.range ↔ Perm.sign p.1 = Perm.sign p.2 := by
  constructor
  · rintro ⟨a, rfl⟩; exact a.sign_eq
  · intro h; exact ⟨⟨0, 0, p.1, p.2, by simp, by simp, h⟩, rfl⟩

/-- The common sign, on `P`. -/
def s : f.range →* ℤˣ := (Perm.sign.comp (MonoidHom.fst _ _)).comp f.range.subtype

theorem s_surjective : Function.Surjective s := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one s⟩
  · exact ⟨⟨(swap 0 1, swap 0 1), mem_range.2 (by
      rw [Perm.sign_swap (by decide), Perm.sign_swap (by decide)])⟩,
      show Perm.sign (swap (0 : Fin 8) 1) = -1 from Perm.sign_swap (by decide)⟩

/-- Its kernel is `A₈ × A₁₂`. -/
def kerS : s.ker ≃* alternatingGroup (Fin 8) × alternatingGroup (Fin 12) where
  toFun p := (⟨p.1.1.1, p.2⟩, ⟨p.1.1.2, (mem_range.1 p.1.2).symm.trans p.2⟩)
  invFun q := ⟨⟨(q.1.1, q.2.1), mem_range.2 (q.1.2.trans q.2.2.symm)⟩, q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

instance simple8 : IsSimpleGroup (alternatingGroup (Fin 8)) :=
  SmallSimple.Alternating.alternating_simple (by norm_num)
instance simple12 : IsSimpleGroup (alternatingGroup (Fin 12)) :=
  SmallSimple.Alternating.alternating_simple (by norm_num)

/-- `A₈ × {e}` is normal in `A₈ × A₁₂` with quotient `A₁₂`. -/
theorem factors_product :
    compositionFactors (alternatingGroup (Fin 8) × alternatingGroup (Fin 12)) =
      IsoClass.mk (alternatingGroup (Fin 12)) ::ₘ {IsoClass.mk (alternatingGroup (Fin 8))} := by
  let N := (MonoidHom.snd (alternatingGroup (Fin 8)) (alternatingGroup (Fin 12))).ker
  have e : N ≃* alternatingGroup (Fin 8) :=
    { toFun := fun p => p.1.1
      invFun := fun a => ⟨(a, 1), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (show 1 = p.1.2 from p.2.symm))
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  rw [← compositionFactors_quotient_add N, compositionFactors_congr e,
    compositionFactors_congr (QuotientGroup.quotientKerEquivOfSurjective _ Prod.snd_surjective),
    compositionFactors_of_isSimpleGroup, compositionFactors_of_isSimpleGroup]
  rfl

theorem card_sign : Nat.card (f.range ⧸ s.ker) = 2 := by
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective s s_surjective).toEquiv]
  simp

theorem factors_range : compositionFactors f.range = cyc two ::ₘ
    IsoClass.mk (alternatingGroup (Fin 12)) ::ₘ {IsoClass.mk (alternatingGroup (Fin 8))} := by
  rw [factors_of_quotient_prime (p := two) s.ker card_sign, compositionFactors_congr kerS,
    factors_product]

/-! ### Step 4: the number of elements -/

theorem card_range : Nat.card f.range = Nat.factorial 8 * Nat.factorial 12 / 2 := by
  have a := two_mul_nat_card_alternatingGroup (α := Fin 8)
  have b := two_mul_nat_card_alternatingGroup (α := Fin 12)
  rw [Nat.card_perm, Nat.card_fin] at a b
  rw [card_eq_card_quotient_mul_card_subgroup s.ker, card_sign, Nat.card_congr kerS.toEquiv,
    Nat.card_prod, ← a, ← b]
  generalize Nat.card (alternatingGroup (Fin 8)) = m
  generalize Nat.card (alternatingGroup (Fin 12)) = n
  rw [show 2 * m * (2 * n) = 2 * (2 * (m * n)) by ring, Nat.mul_div_cancel_left _ (by norm_num)]

theorem card_B : Nat.card B = 3 ^ 7 * 2 ^ 11 * (Nat.factorial 8 * Nat.factorial 12 / 2) := by
  rw [card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, card_range, card_ker, mul_comm]

instance : Finite B := Nat.finite_of_card_ne_zero (by rw [card_B]; decide)

/-- **`grp.pieces.cube.proof`.** `B` is a group with the stated product (the instance above), it has
`43 252 003 274 489 856 000` elements, and its composition factors are `A₈` and `A₁₂`, each once,
`C₂`, twelve times, and `C₃`, seven times: `21` pieces. -/
theorem cube :
    (∀ a b : B, (∀ i, (a * b).x i = a.x i + b.x (a.σ⁻¹ i)) ∧
      (∀ i, (a * b).y i = a.y i + b.y (a.τ⁻¹ i)) ∧ (a * b).σ = a.σ * b.σ ∧
      (a * b).τ = a.τ * b.τ) ∧
    Nat.card B = 43252003274489856000 ∧
    compositionFactors B =
      {IsoClass.mk (alternatingGroup (Fin 8))} + {IsoClass.mk (alternatingGroup (Fin 12))} +
        Multiset.replicate 12 (IsoClass.mk (Multiplicative (ZMod 2))) +
        Multiset.replicate 7 (IsoClass.mk (Multiplicative (ZMod 3))) ∧
    [IsoClass.mk (alternatingGroup (Fin 8)), IsoClass.mk (alternatingGroup (Fin 12)),
      IsoClass.mk (Multiplicative (ZMod 2)), IsoClass.mk (Multiplicative (ZMod 3))].Nodup ∧
    (∀ t : GroupCompositionSeries B, t.length = 21) := by
  have factors : compositionFactors B =
      {IsoClass.mk (alternatingGroup (Fin 8))} + {IsoClass.mk (alternatingGroup (Fin 12))} +
        Multiset.replicate 12 (IsoClass.mk (Multiplicative (ZMod 2))) +
        Multiset.replicate 7 (IsoClass.mk (Multiplicative (ZMod 3))) := by
    rw [← compositionFactors_quotient_add f.ker,
      compositionFactors_congr (QuotientGroup.quotientKerEquivRange f), factors_range, factors_ker]
    change cyc two ::ₘ _ ::ₘ {_} + _ = _ + Multiset.replicate 12 (cyc two) +
      Multiset.replicate 7 (cyc three)
    rw [show Multiset.replicate 12 (cyc two) = cyc two ::ₘ Multiset.replicate 11 (cyc two) from
      Multiset.replicate_succ _ 11]
    simp only [← Multiset.singleton_add]
    abel
  refine ⟨fun a b => ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩, ?_, factors, ?_, fun t => ?_⟩
  · rw [card_B]; decide
  · -- the four orders are different
    have ne {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
        (h : Nat.card G ≠ Nat.card H) : IsoClass.mk G ≠ IsoClass.mk H := fun e =>
      h (Nat.card_congr (IsoClass.mk_eq_mk_iff.1 e).some.toEquiv)
    have c8 : Nat.card (alternatingGroup (Fin 8)) = 20160 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
    have c12 : Nat.card (alternatingGroup (Fin 12)) = 239500800 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
    have c2 : Nat.card (Multiplicative (ZMod 2)) = 2 := Nat.card_zmod 2
    have c3 : Nat.card (Multiplicative (ZMod 3)) = 3 := Nat.card_zmod 3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨ne ?_, ne ?_, ne ?_⟩, ⟨ne ?_, ne ?_⟩, ne ?_⟩ <;> simp only [c8, c12, c2, c3] <;> decide
  · rw [t.length_eq_compositionLength, ← card_compositionFactors, factors]
    simp

end Arche.Lessons.Next.N2Pieces.CubeGroup
