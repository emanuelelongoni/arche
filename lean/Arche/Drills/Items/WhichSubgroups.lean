import Mathlib

/-! Certificates for the fixed drills of `dev.grp.homs.kernel.which-subgroups`. Residues are a group
under addition, and are written as `Multiplicative (ZMod n)` where the drill speaks of an arbitrary
homomorphism of groups. The symmetries of a square are `DihedralGroup 4`: its two quarter turns are `r 1`
and `r 3`, and its four reflections are `sr i`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.WhichSubgroups

/-! ### Shared -/

/-- `S` is the kernel of a homomorphism from `G` to some group. -/
def IsKernel.{u, v} {G : Type u} [Group G] (S : Subgroup G) : Prop :=
  ∃ (H : Type v) (_ : Group H) (f : G →* H), f.ker = S

/-- A kernel is normal, wherever the values lie. -/
theorem IsKernel.normal.{u, v} {G : Type u} [Group G] {S : Subgroup G} (h : IsKernel.{u, v} S) :
    S.Normal := by
  obtain ⟨H, _, f, rfl⟩ := h
  exact f.normal_ker

/-- A normal subgroup is the kernel of the projection to its quotient group. -/
theorem isKernel_of_normal.{u} {G : Type u} [Group G] {S : Subgroup G} (h : S.Normal) :
    IsKernel.{u, u} S :=
  ⟨G ⧸ S, inferInstance, QuotientGroup.mk' S, QuotientGroup.ker_mk' S⟩

/-- The solutions of `f x = f a` are the elements `a k` with `k` in the kernel. -/
theorem fibre {G H : Type*} [Group G] [Group H] (f : G →* H) (a : G) :
    {x | f x = f a} = (fun k => a * k) '' (f.ker : Set G) := by
  ext x
  constructor
  · intro hx
    refine ⟨a⁻¹ * x, ?_, by simp⟩
    change f (a⁻¹ * x) = 1
    rw [map_mul, map_inv, show f x = f a from hx, inv_mul_cancel]
  · rintro ⟨k, hk, rfl⟩
    change f (a * k) = f a
    rw [map_mul, show f k = 1 from hk, mul_one]

/-! ### Count both -/

/-- `dev.grp.homs.kernel.which-subgroups/kernel-and-image`. The kernel of `x ↦ 6x` on the residues modulo
15 is `{0, 5, 10}`, with 3 elements, since `6x` is a multiple of 15 exactly when `x` is a multiple of 5; its
image is `{0, 6, 12, 3, 9}`, with 5. The kernel of `(x, y) ↦ x` on `ℤ/4 × ℤ/6` consists of the pairs `(0, y)`,
and has 6 elements. The kernel of the sign on the 24 permutations of four things has 12. -/
theorem kernel_and_image :
    (((AddMonoidHom.mulLeft (6 : ZMod 15)).ker : Set (ZMod 15)) = {0, 5, 10} ∧
      Nat.card (AddMonoidHom.mulLeft (6 : ZMod 15)).ker = 3 ∧
      ∀ x : ℤ, 15 ∣ 6 * x ↔ 5 ∣ x) ∧
    (((AddMonoidHom.mulLeft (6 : ZMod 15)).range : Set (ZMod 15)) = {0, 6, 12, 3, 9} ∧
      Nat.card (AddMonoidHom.mulLeft (6 : ZMod 15)).range = 5) ∧
    (((AddMonoidHom.fst (ZMod 4) (ZMod 6)).ker : Set (ZMod 4 × ZMod 6)) =
        Set.range (fun y => (0, y)) ∧
      Nat.card (AddMonoidHom.fst (ZMod 4) (ZMod 6)).ker = 6) ∧
    (Nat.card (Equiv.Perm (Fin 4)) = 24 ∧
      Nat.card (Equiv.Perm.sign : Equiv.Perm (Fin 4) →* ℤˣ).ker = 12) := by
  have k : ((AddMonoidHom.mulLeft (6 : ZMod 15)).ker : Set (ZMod 15)) = {0, 5, 10} := by
    ext x
    change 6 * x = 0 ↔ x = 0 ∨ x = 5 ∨ x = 10
    revert x; decide
  have i : ((AddMonoidHom.mulLeft (6 : ZMod 15)).range : Set (ZMod 15)) = {0, 6, 12, 3, 9} := by
    ext x
    change (∃ y, 6 * y = x) ↔ x = 0 ∨ x = 6 ∨ x = 12 ∨ x = 3 ∨ x = 9
    revert x; decide
  have p : ((AddMonoidHom.fst (ZMod 4) (ZMod 6)).ker : Set (ZMod 4 × ZMod 6)) =
      Set.range (fun y => (0, y)) := by
    ext ⟨x, y⟩
    change x = 0 ↔ ∃ z, ((0 : ZMod 4), z) = (x, y)
    simp [eq_comm]
  refine ⟨⟨k, ?_, fun x => by omega⟩, ⟨i, ?_⟩, ⟨p, ?_⟩, ?_, ?_⟩
  · change Nat.card ((AddMonoidHom.mulLeft (6 : ZMod 15)).ker : Set (ZMod 15)) = 3
    rw [k, Nat.card_eq_fintype_card]
    decide
  · change Nat.card ((AddMonoidHom.mulLeft (6 : ZMod 15)).range : Set (ZMod 15)) = 5
    rw [i, Nat.card_eq_fintype_card]
    decide
  · change Nat.card ((AddMonoidHom.fst (ZMod 4) (ZMod 6)).ker : Set (ZMod 4 × ZMod 6)) = 6
    rw [p, Nat.card_range_of_injective fun a b h => (Prod.mk.inj h).2]
    simp
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · change Nat.card {g : Equiv.Perm (Fin 4) // Equiv.Perm.sign g = 1} = 12
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel

/-! ### From one solution to all -/

/-- `dev.grp.homs.kernel.which-subgroups/from-one-solution`. For every homomorphism from the residues modulo
20 to any group, with kernel `{0, 5, 10, 15}`, the elements with the same value as `3` are exactly
`3, 8, 13, 18`: so `8`, `13` and `18` are right, `6` and `15` are wrong. The difference `6 - 3` is not in the
kernel; `15` is in it and `3` is not. There is such a homomorphism: the reduction modulo 5. -/
theorem from_one_solution :
    (∀ (H : Type*) [Group H] (f : Multiplicative (ZMod 20) →* H),
      (∀ x : ZMod 20, f (.ofAdd x) = 1 ↔ x = 0 ∨ x = 5 ∨ x = 10 ∨ x = 15) →
      (∀ x : ZMod 20, f (.ofAdd x) = f (.ofAdd 3) ↔ x = 3 ∨ x = 8 ∨ x = 13 ∨ x = 18) ∧
      f (.ofAdd 8) = f (.ofAdd 3) ∧ f (.ofAdd 6) ≠ f (.ofAdd 3) ∧
      f (.ofAdd 13) = f (.ofAdd 3) ∧ f (.ofAdd 15) ≠ f (.ofAdd 3) ∧
      f (.ofAdd 18) = f (.ofAdd 3) ∧
      f (.ofAdd (6 - 3)) ≠ 1 ∧ f (.ofAdd 15) = 1 ∧ f (.ofAdd 3) ≠ 1) ∧
    (∃ f : Multiplicative (ZMod 20) →* Multiplicative (ZMod 5),
      ∀ x : ZMod 20, f (.ofAdd x) = 1 ↔ x = 0 ∨ x = 5 ∨ x = 10 ∨ x = 15) := by
  refine ⟨fun H _ f hf => ?_,
    ⟨(ZMod.castHom (by decide : 5 ∣ 20) (ZMod 5)).toAddMonoidHom.toMultiplicative, ?_⟩⟩
  · have key : ∀ x : ZMod 20, f (.ofAdd x) = f (.ofAdd 3) ↔ x = 3 ∨ x = 8 ∨ x = 13 ∨ x = 18 := by
      intro x
      have e : f (.ofAdd x) = f (.ofAdd 3) ↔ f (.ofAdd (x - 3)) = 1 := by
        rw [ofAdd_sub, map_div, div_eq_one]
      rw [e, hf]
      clear e
      revert x; decide
    refine ⟨key, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | rw [key] | rw [ne_eq, key] | rw [hf] | rw [ne_eq, hf]
    all_goals decide
  · change ∀ x : ZMod 20, ZMod.castHom (by decide : 5 ∣ 20) (ZMod 5) x = 0 ↔ _
    decide

/-- `dev.grp.homs.kernel.which-subgroups/number-of-solutions`. If the kernel of `f : G → H` has 6 elements,
then `f x = c` has no solution when `c` is not a value, and otherwise the solutions are the elements `a k`,
for any one solution `a` and `k` in the kernel, all different, and there are 6. So the number is 0 or 6, and
never 1, 3 or 12. Both happen for one homomorphism whose kernel has 6 elements: `(x, y) ↦ 2y` from
`ℤ/6 × ℤ/2` to `ℤ/4` takes the value `0` six times and the value `1` never. -/
theorem number_of_solutions :
    (∀ (G H : Type*) [Group G] [Group H] (f : G →* H), Nat.card f.ker = 6 → ∀ c : H,
      ((¬ ∃ a, f a = c) → {x | f x = c} = ∅) ∧
      (∀ a, f a = c → {x | f x = c} = (fun k => a * k) '' (f.ker : Set G) ∧
        Function.Injective (fun k => a * k) ∧ {x | f x = c}.Finite ∧ {x | f x = c}.ncard = 6) ∧
      ({x | f x = c} = ∅ ∨ {x | f x = c}.ncard = 6) ∧
      {x | f x = c}.ncard ≠ 1 ∧ {x | f x = c}.ncard ≠ 3 ∧ {x | f x = c}.ncard ≠ 12) ∧
    (∃ f : Multiplicative (ZMod 6 × ZMod 2) →* Multiplicative (ZMod 4),
      (∀ (x : ZMod 6) (y : ZMod 2), f (.ofAdd (x, y)) = .ofAdd (2 * (y.val : ZMod 4))) ∧
      Nat.card f.ker = 6 ∧
      {x | f x = .ofAdd 0}.ncard = 6 ∧ {x | f x = .ofAdd 1} = ∅) := by
  constructor
  · intro G H _ _ f h c
    have none : (¬ ∃ a, f a = c) → {x | f x = c} = ∅ := fun n =>
      Set.eq_empty_of_forall_notMem fun x hx => n ⟨x, hx⟩
    have some : ∀ a, f a = c → {x | f x = c} = (fun k => a * k) '' (f.ker : Set G) ∧
        Function.Injective (fun k => a * k) ∧ {x | f x = c}.Finite ∧ {x | f x = c}.ncard = 6 := by
      rintro a rfl
      have six : (f.ker : Set G).ncard = 6 := h
      have n : {x | f x = f a}.ncard = 6 := by
        rw [fibre, Set.ncard_image_of_injective _ (mul_right_injective a), six]
      exact ⟨fibre f a, mul_right_injective a, Set.finite_of_ncard_ne_zero (by omega), n⟩
    have both : {x | f x = c} = ∅ ∨ {x | f x = c}.ncard = 6 := by
      by_cases e : ∃ a, f a = c
      · obtain ⟨a, ha⟩ := e
        exact Or.inr (some a ha).2.2.2
      · exact Or.inl (none e)
    refine ⟨none, some, both, ?_⟩
    rcases both with e | e
    · rw [e, Set.ncard_empty]; decide
    · rw [e]; decide
  · let g : ZMod 6 × ZMod 2 →+ ZMod 4 :=
      { toFun := fun p => 2 * (p.2.val : ZMod 4)
        map_zero' := by decide
        map_add' := by decide +kernel }
    have six : {x : Multiplicative (ZMod 6 × ZMod 2) |
        AddMonoidHom.toMultiplicative g x = .ofAdd 0}.ncard = 6 := by
      change Nat.card {x : ZMod 6 × ZMod 2 // 2 * (x.2.val : ZMod 4) = 0} = 6
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide +kernel
    refine ⟨AddMonoidHom.toMultiplicative g, fun _ _ => rfl, six, six, ?_⟩
    refine Set.eq_empty_of_forall_notMem ?_
    change ∀ x : ZMod 6 × ZMod 2, ¬ 2 * (x.2.val : ZMod 4) = 1
    decide +kernel

/-! ### One value is enough -/

/-- `dev.grp.homs.kernel.which-subgroups/a-value-taken-once`. If a homomorphism of groups takes some value
`c` at exactly one element `a`, then `f (a k) = c` for each `k` in the kernel, the kernel is trivial, and `f`
is injective. For a map that is no homomorphism this fails: on the residues modulo 3 there is a map that takes
the value `0` exactly once and is not injective. -/
theorem a_value_taken_once :
    (∀ (G H : Type*) [Group G] [Group H] (f : G →* H) (c : H), (∃! a, f a = c) →
      (∀ a, f a = c → ∀ k ∈ f.ker, f (a * k) = c) ∧ f.ker = ⊥ ∧ Function.Injective f) ∧
    (∃ f : ZMod 3 → ZMod 3, (∃! a, f a = 0) ∧ ¬ Function.Injective f) := by
  constructor
  · rintro G H _ _ f c ⟨a, ha, only⟩
    have move : ∀ a, f a = c → ∀ k ∈ f.ker, f (a * k) = c := fun a ha k hk => by
      rw [map_mul, show f k = 1 from hk, mul_one, ha]
    have triv : f.ker = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      exact fun k hk => mul_eq_left.mp (only (a * k) (move a ha k hk))
    exact ⟨move, triv, (MonoidHom.ker_eq_bot_iff f).mp triv⟩
  · refine ⟨fun x => if x = 0 then 0 else 1, ⟨0, by decide, by decide⟩, fun h => ?_⟩
    exact absurd (h (a₁ := 1) (a₂ := 2) (by decide)) (by decide)

/-! ### Kernel, or only a subgroup? -/

/-- `r` is a quarter turn of the square, in one direction or the other. -/
def QuarterTurn (r : DihedralGroup 4) : Prop := r = .r 1 ∨ r = .r 3

/-- `s` is a reflection of the square. -/
def Reflection (s : DihedralGroup 4) : Prop := ∃ i, s = .sr i

instance : DecidablePred QuarterTurn := fun _ => inferInstanceAs (Decidable (_ ∨ _))

instance : DecidablePred Reflection := fun _ => inferInstanceAs (Decidable (∃ _, _))

/-- The listed elements contain `e`, their products and their inverses. -/
def Closed (l : List (DihedralGroup 4)) : Prop :=
  1 ∈ l ∧ (∀ a ∈ l, ∀ b ∈ l, a * b ∈ l) ∧ ∀ a ∈ l, a⁻¹ ∈ l

instance : DecidablePred Closed := fun l => inferInstanceAs
  (Decidable (1 ∈ l ∧ (∀ a ∈ l, ∀ b ∈ l, a * b ∈ l) ∧ ∀ a ∈ l, a⁻¹ ∈ l))

/-- The set of the listed elements, as a subgroup of the symmetries of the square. -/
def listed (l : List (DihedralGroup 4)) (h : Closed l) : Subgroup (DihedralGroup 4) where
  carrier := {x | x ∈ l}
  one_mem' := h.1
  mul_mem' := fun {a b} ha hb => h.2.1 a ha b hb
  inv_mem' := fun {a} ha => h.2.2 a ha

/-- Four different elements of the eight form a subgroup of index 2. -/
theorem index_two (l : List (DihedralGroup 4)) (h : Closed l) (n : l.Nodup) (four : l.length = 4) :
    (listed l h).index = 2 := by
  have c : Nat.card (listed l h) = 4 := by
    change ({x | x ∈ l} : Set (DihedralGroup 4)).ncard = 4
    rw [← List.coe_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup n, four]
  have e := (listed l h).card_mul_index
  rw [c, DihedralGroup.nat_card] at e
  omega

/-- For every quarter turn `r` and reflection `s` the five lists of the drill are subgroups. -/
theorem closed : ∀ r s : DihedralGroup 4, QuarterTurn r → Reflection s →
    Closed [1, r ^ 2] ∧ Closed [1, s] ∧ Closed [1, r, r ^ 2, r ^ 3] ∧
      Closed [1, r ^ 2, s, r ^ 2 * s] ∧ Closed [1, r * s] := by decide +kernel

/-- The first, third and fourth list contain all conjugates of their elements. -/
theorem conjugates : ∀ r s : DihedralGroup 4, QuarterTurn r → Reflection s →
    ∀ l ∈ [[1, r ^ 2], [1, r, r ^ 2, r ^ 3], [1, r ^ 2, s, r ^ 2 * s]],
      ∀ a ∈ l, ∀ g, g * a * g⁻¹ ∈ l := by decide +kernel

/-- What the drills calculate with a quarter turn `r` and a reflection `s`. -/
theorem square : ∀ r s : DihedralGroup 4, QuarterTurn r → Reflection s →
    s * r = r⁻¹ * s ∧ (∀ g, r ^ 2 * g = g * r ^ 2) ∧
    r * s * r⁻¹ = r ^ 2 * s ∧ r ^ 2 * s ≠ 1 ∧ r ^ 2 * s ≠ s ∧
    r * (r * s) * r⁻¹ = r ^ 3 * s ∧ r ^ 3 * s ≠ 1 ∧ r ^ 3 * s ≠ r * s ∧
    [1, r, r ^ 2, r ^ 3].Nodup ∧ [1, r ^ 2, s, r ^ 2 * s].Nodup := by decide +kernel

/-- A homomorphism to `{1, -1}` that sends the rotations to `1` and the reflections to `-1`. -/
def orientation : DihedralGroup 4 →* ℤˣ where
  toFun := fun | .r _ => 1 | .sr _ => -1
  map_one' := rfl
  map_mul' := by decide +kernel

/-- The rotations are the elements that `orientation` sends to `1`. -/
theorem rotations : ∀ r s : DihedralGroup 4, QuarterTurn r → Reflection s →
    ∀ x, orientation x = 1 ↔ x ∈ [1, r, r ^ 2, r ^ 3] := by decide +kernel

/-- The elements `e, r², s, r²s` commute with each other. -/
theorem commute : ∀ r s : DihedralGroup 4, QuarterTurn r → Reflection s → ∀ a b,
    (a = 1 ∨ a = r ^ 2 ∨ a = s ∨ a = r ^ 2 * s) → (b = 1 ∨ b = r ^ 2 ∨ b = s ∨ b = r ^ 2 * s) →
    a * b = b * a := by decide +kernel

/-- `dev.grp.homs.kernel.which-subgroups/kernels-in-the-square`. Let `r` be any quarter turn and `s` any
reflection of the square. The five sets are subgroups. `{e, r²}`, `{e, r, r², r³}` and `{e, r², s, r²s}` are
kernels of homomorphisms defined on the group of symmetries. `{e, s}` and `{e, rs}` are not, whatever group
the values lie in, since `rsr⁻¹ = r²s` and `r(rs)r⁻¹ = r³s` lie outside. Rotations to `1` and reflections to
`-1` is a homomorphism with kernel `{e, r, r², r³}`; `r²` commutes with everything; the two subgroups with
four elements have index 2, and in every group a subgroup of index 2 is normal. In every
group the kernels are the normal subgroups. -/
theorem kernels_in_the_square.{v, w} :
    (∀ r s : DihedralGroup 4, QuarterTurn r → Reflection s →
      s * r = r⁻¹ * s ∧
      (∃ A B C D E : Subgroup (DihedralGroup 4),
        (A : Set (DihedralGroup 4)) = {1, r ^ 2} ∧ (B : Set (DihedralGroup 4)) = {1, s} ∧
        (C : Set (DihedralGroup 4)) = {1, r, r ^ 2, r ^ 3} ∧
        (D : Set (DihedralGroup 4)) = {1, r ^ 2, s, r ^ 2 * s} ∧
        (E : Set (DihedralGroup 4)) = {1, r * s} ∧
        IsKernel.{0, 0} A ∧ ¬ IsKernel.{0, v} B ∧ IsKernel.{0, 0} C ∧ IsKernel.{0, 0} D ∧
        ¬ IsKernel.{0, v} E ∧
        A.Normal ∧ ¬ B.Normal ∧ C.Normal ∧ D.Normal ∧ ¬ E.Normal ∧
        orientation.ker = C ∧ C.index = 2 ∧ D.index = 2) ∧
      (∀ g, r ^ 2 * g = g * r ^ 2) ∧
      (r * s * r⁻¹ = r ^ 2 * s ∧ r ^ 2 * s ≠ 1 ∧ r ^ 2 * s ≠ s) ∧
      (r * (r * s) * r⁻¹ = r ^ 3 * s ∧ r ^ 3 * s ≠ 1 ∧ r ^ 3 * s ≠ r * s)) ∧
    (∀ i : ZMod 4, orientation (.r i) = 1 ∧ orientation (.sr i) = -1) ∧
    (∀ (G : Type w) [Group G] (N : Subgroup G),
      (N.index = 2 → N.Normal) ∧ (IsKernel.{w, w} N ↔ N.Normal)) := by
  refine ⟨fun r s hr hs => ?_, fun _ => ⟨rfl, rfl⟩, fun G _ N =>
    ⟨Subgroup.normal_of_index_eq_two, IsKernel.normal, isKernel_of_normal⟩⟩
  obtain ⟨rel, central, c1, c2, c3, d1, d2, d3, n1, n2⟩ := square r s hr hs
  obtain ⟨hA, hB, hC, hD, hE⟩ := closed r s hr hs
  have conj := conjugates r s hr hs
  have nA : (listed _ hA).Normal := ⟨conj _ (by simp)⟩
  have nC : (listed _ hC).Normal := ⟨conj _ (by simp)⟩
  have nD : (listed _ hD).Normal := ⟨conj _ (by simp)⟩
  have nB : ¬ (listed _ hB).Normal := fun n => by
    have m : r * s * r⁻¹ ∈ [1, s] := n.conj_mem s (show s ∈ [1, s] by simp) r
    rw [c1] at m
    simp [c2, c3] at m
  have nE : ¬ (listed _ hE).Normal := fun n => by
    have m : r * (r * s) * r⁻¹ ∈ [1, r * s] := n.conj_mem (r * s) (show r * s ∈ [1, r * s] by simp) r
    rw [d1, List.mem_cons, List.mem_singleton] at m
    exact m.elim d2 d3
  refine ⟨rel, ⟨listed _ hA, listed _ hB, listed _ hC, listed _ hD, listed _ hE, ?_, ?_, ?_, ?_, ?_,
    isKernel_of_normal nA, fun k => nB k.normal, isKernel_of_normal nC, isKernel_of_normal nD,
    fun k => nE k.normal, nA, nB, nC, nD, nE, ?_, index_two _ hC n1 rfl, index_two _ hD n2 rfl⟩,
    central, ⟨c1, c2, c3⟩, d1, d2, d3⟩
  iterate 5
    ext x
    simp [listed]
  ext x
  exact rotations r s hr hs x

/-- `dev.grp.homs.kernel.which-subgroups/kernel-in-a-kernel`. No. Let `r` be any quarter turn and `s` any
reflection of the square. `N = {e, r², s, r²s}` has index 2, is normal and is a kernel; it is commutative, so
its subgroup `K = {e, s}` is normal in `N` and is the kernel of a homomorphism defined on `N`. But
`rsr⁻¹ = r²s` is not in `K`, so `K`, as a subgroup of the whole group, is not normal, and it is not the kernel
of a homomorphism to any group. -/
theorem kernel_in_a_kernel.{v} :
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) (K : Subgroup N),
      IsKernel.{0, 0} N → IsKernel.{0, 0} K → IsKernel.{0, v} (K.map N.subtype)) ∧
    (∀ r s : DihedralGroup 4, QuarterTurn r → Reflection s →
      ∃ (N : Subgroup (DihedralGroup 4)) (K : Subgroup N),
        (N : Set (DihedralGroup 4)) = {1, r ^ 2, s, r ^ 2 * s} ∧ N.index = 2 ∧ N.Normal ∧
        IsKernel.{0, 0} N ∧ (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧
        (K.map N.subtype : Set (DihedralGroup 4)) = {1, s} ∧ K.Normal ∧ IsKernel.{0, 0} K ∧
        r * s * r⁻¹ = r ^ 2 * s ∧ r ^ 2 * s ∉ K.map N.subtype ∧
        ¬ (K.map N.subtype).Normal ∧ ¬ IsKernel.{0, v} (K.map N.subtype)) := by
  have main : ∀ r s : DihedralGroup 4, QuarterTurn r → Reflection s →
      ∃ (N : Subgroup (DihedralGroup 4)) (K : Subgroup N),
        (N : Set (DihedralGroup 4)) = {1, r ^ 2, s, r ^ 2 * s} ∧ N.index = 2 ∧ N.Normal ∧
        IsKernel.{0, 0} N ∧ (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧
        (K.map N.subtype : Set (DihedralGroup 4)) = {1, s} ∧ K.Normal ∧ IsKernel.{0, 0} K ∧
        r * s * r⁻¹ = r ^ 2 * s ∧ r ^ 2 * s ∉ K.map N.subtype ∧
        ¬ (K.map N.subtype).Normal ∧ ¬ IsKernel.{0, v} (K.map N.subtype) := by
    intro r s hr hs
    obtain ⟨-, ⟨-, B, -, N, -, -, eB, -, eN, -, -, kB, -, kN, -, -, nB, -, nN, -, -, -, iN⟩, -,
      ⟨c1, c2, c3⟩, -⟩ := kernels_in_the_square.{v, 0}.1 r s hr hs
    have mN : ∀ x, x ∈ N ↔ x = 1 ∨ x = r ^ 2 ∨ x = s ∨ x = r ^ 2 * s := fun x =>
      Set.ext_iff.mp eN x
    have mB : ∀ x, x ∈ B ↔ x = 1 ∨ x = s := fun x => Set.ext_iff.mp eB x
    have le : B ≤ N := fun x hx => (mN x).mpr <| by
      rcases (mB x).mp hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    have ab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := fun a ha b hb =>
      commute r s hr hs a b ((mN a).mp ha) ((mN b).mp hb)
    have e : (B.subgroupOf N).map N.subtype = B := Subgroup.map_subgroupOf_eq_of_le le
    have nK : (B.subgroupOf N).Normal := ⟨fun k hk g => by
      have : g * k * g⁻¹ = k := by
        rw [mul_inv_eq_iff_eq_mul]
        exact Subtype.ext (ab g g.2 k k.2)
      rwa [this]⟩
    refine ⟨N, B.subgroupOf N, eN, iN, nN, kN, ab, ?_, nK, isKernel_of_normal nK, c1, ?_, ?_, ?_⟩
    all_goals rw [e]
    · exact eB
    · exact fun h => ((mB _).mp h).elim c2 c3
    · exact nB
    · exact kB
  refine ⟨fun H => ?_, main⟩
  obtain ⟨N, K, -, -, -, kN, -, -, -, kK, -, -, -, no⟩ := main (.r 1) (.sr 0) (Or.inl rfl) ⟨0, rfl⟩
  exact no (H _ N K kN kK)

end Arche.Drills.Items.WhichSubgroups
