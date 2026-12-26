import Arche.Lessons.Next.N9Extensions.OneRule
import Mathlib.GroupTheory.Torsion

/-! `mod.glue.eg-six`: the whole numbers with an element `x` that satisfies `6x = 2`, and the six
rules `6x = a`. -/

namespace Arche.Lessons.Next.N9Extensions.EgSix

open Function Submodule OneRule

/-- The group with the rule `6x = a`. -/
abbrev G (a : ℤ) := Rule 6 a

/-- The new element. -/
abbrev x (a : ℤ) : G a := new 6 a

/-- The old whole numbers in the new group. -/
abbrev old (a : ℤ) : ℤ →ₗ[ℤ] G a := incl 6 a

/-- The two ways, as extensions of `ℤ/6` by `ℤ`, are equivalent. -/
abbrev SameWay (a b : ℤ) : Prop := Equivalent (old a) (proj 6 a) (old b) (proj 6 b)

theorem sameWay_iff (a b : ℤ) : SameWay a b ↔ ∃ c : ℤ, a - b = 6 * c :=
  equivalent_iff (by norm_num) a b

theorem six_x (a : ℤ) : (6 : ℤ) • x a = old a a := rule 6 a

theorem old_eq (a n : ℤ) : old a n = n • old a 1 := by rw [← map_smul]; simp

/-- The element `t = 3x - 1`. -/
def t : G 2 := (3 : ℤ) • x 2 - old 2 1

/-- `2t = 6x - 2 = 0`. -/
theorem two_t : (2 : ℤ) • t = 0 := by
  have : (2 : ℤ) • t = (6 : ℤ) • x 2 - (2 : ℤ) • old 2 1 := by rw [t]; module
  rw [this, six_x, ← old_eq, sub_self]

/-- `t ≠ 0`, since the rule only makes multiples of `6x - 2` equal to `0`. -/
theorem t_ne : t ≠ 0 := by
  intro h
  have : old 2 (-1) + (3 : ℤ) • x 2 = 0 := by rw [← h, t, map_neg]; abel
  obtain ⟨c, h₁, h₂⟩ := (form_eq_zero 6 (2 : ℤ) (-1) 3).mp this
  rw [smul_eq_mul] at h₁
  omega

/-- Each element is `n x` or `n x + t`, in exactly one way. -/
theorem decompose (y : G 2) :
    ∃! p : ℤ × Fin 2, y = p.1 • x 2 + (p.2 : ℕ) • t := by
  have one : old 2 1 = (3 : ℤ) • x 2 - t := by rw [t]; abel
  have two (c : ℤ) : (2 * c) • t = 0 := by rw [mul_comm, mul_smul, two_t, smul_zero]
  obtain ⟨b, n, rfl⟩ := exists_form 6 (2 : ℤ) y
  refine existsUnique_of_exists_of_unique ?_ ?_
  · -- `b + n x = (n + 3b) x - b t`.
    have e : incl 6 (2 : ℤ) b + n • new 6 2 = (n + 3 * b) • x 2 + (-b) • t := by
      change old 2 b + n • x 2 = _
      rw [old_eq, one]; module
    rw [e]
    obtain ⟨c, h | h⟩ := Int.even_or_odd' (-b)
    · exact ⟨(n + 3 * b, 0), by rw [h, two]; simp⟩
    · exact ⟨(n + 3 * b, 1), by rw [h, add_smul _ _ t, two]; simp⟩
  · rintro ⟨p, i⟩ ⟨q, j⟩ hp hq
    have e : p • x 2 + (i : ℤ) • t = q • x 2 + (j : ℤ) • t := by
      rw [natCast_zsmul, natCast_zsmul]; exact hp.symm.trans hq
    have z : old 2 ((j : ℤ) - i) + (p - q + 3 * ((i : ℤ) - j)) • x 2 = 0 := by
      rw [← sub_eq_zero] at e
      rw [old_eq, ← e, t]; module
    obtain ⟨c, h₁, h₂⟩ := (form_eq_zero 6 (2 : ℤ) _ _).mp z
    rw [smul_eq_mul] at h₁
    push_cast at h₂
    refine Prod.ext ?_ (Fin.ext ?_) <;> simp only <;> omega

/-- The two vectors `x` and `3x - 1` of `ℤ1 ⊕ ℤx` form a basis, and the vector `6x - 2` of the rule
is twice the second one. -/
theorem basis : (∃ b : Module.Basis (Fin 2) ℤ (ℤ × ℤ), b 0 = (0, 1) ∧ b 1 = (-1, 3)) ∧
    -((2, -6) : ℤ × ℤ) = (2 : ℤ) • ((-1, 3) : ℤ × ℤ) := by
  refine ⟨?_, by simp⟩
  let e : (ℤ × ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun v => ![v.2 + 3 * v.1, -v.1]
      invFun := fun c => (-c 1, c 0 + 3 * c 1)
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp; ring
      left_inv := fun v => by ext <;> simp
      right_inv := fun c => by ext i; fin_cases i <;> simp }
  refine ⟨Module.Basis.ofEquivFun e, ?_, ?_⟩ <;>
  · rw [Module.Basis.coe_ofEquivFun]
    simp [e]

/-! ### All rules -/

/-- The elements of finite order of `ℤ ⊕ ℤ/g` are as many as `g`. -/
theorem card_torsion {H : Type*} [AddCommGroup H] {g : ℕ} [NeZero g] (e : H ≃+ ℤ × ZMod g) :
    Nat.card {y : H // IsOfFinAddOrder y} = g := by
  have key (z : ℤ × ZMod g) : IsOfFinAddOrder z ↔ z.1 = 0 := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    constructor
    · rintro ⟨n, hn, h⟩
      have : n • z.1 = 0 := congrArg Prod.fst h
      exact (smul_eq_zero.mp this).resolve_left (by omega)
    · intro h
      exact ⟨g, NeZero.pos g, Prod.ext (by simp [h]) (by simp)⟩
  have tr (y : H) : IsOfFinAddOrder (e y) ↔ IsOfFinAddOrder y := e.injective.isOfFinAddOrder_iff
  let f : {y : H // IsOfFinAddOrder y} ≃ ZMod g :=
    { toFun := fun y => (e y.1).2
      invFun := fun c => ⟨e.symm (0, c), by
        rw [← tr, e.apply_symm_apply, key]⟩
      left_inv := fun y => Subtype.ext (e.injective (by
        have := (key _).mp ((tr _).mpr y.2)
        refine (e.apply_symm_apply _).trans ?_
        exact Prod.ext this.symm rfl))
      right_inv := fun c => by simp }
  rw [Nat.card_congr f, Nat.card_zmod]

/-- The table: the group with the rule `6x = a` is `ℤ ⊕ ℤ/g`. -/
theorem table : Nonempty (G 0 ≃+ ℤ × ZMod 6) ∧ Nonempty (G 1 ≃+ ℤ) ∧
    Nonempty (G 2 ≃+ ℤ × ZMod 2) ∧ Nonempty (G 3 ≃+ ℤ × ZMod 3) ∧
    Nonempty (G 4 ≃+ ℤ × ZMod 2) ∧ Nonempty (G 5 ≃+ ℤ) := by
  have h (a : ℤ) : Nonempty (G a ≃+ ℤ × ZMod (Int.gcd a 6)) :=
    (integers (by norm_num) a).map LinearEquiv.toAddEquiv
  have unit : (ℤ × ZMod 1) ≃+ ℤ := AddEquiv.prodUnique
  exact ⟨h 0, (h 1).map (·.trans unit), h 2, h 3, h 4, (h 5).map (·.trans unit)⟩

/-- An equivalence fixes the old whole numbers and sends `x` to `y + k` with an old number `k`. -/
theorem moves {a b : ℤ} (h : G a ≃ₗ[ℤ] G b) (h₂ : ∀ z, proj 6 b (h z) = proj 6 a z) :
    ∃ k : ℤ, h (x a) = x b + old b k := by
  have ex := (isExtension (m := 6) (by norm_num) b).2.1
  obtain ⟨k, hk⟩ := (ex (h (x a) - x b)).mp (by rw [map_sub, h₂, proj_new, proj_new, sub_self])
  exact ⟨k, by rw [hk]; abel⟩

/-- `6(y + k) = b + 6k`. -/
theorem six_moved (b k : ℤ) : (6 : ℤ) • (x b + old b k) = old b (b + 6 * k) := by
  rw [smul_add, six_x, map_add, ← smul_eq_mul, map_smul]

/-- The rules `6x = 1` and `6y = 5` are different ways: `5 + 6k` is never `1`. -/
theorem one_five : ¬ SameWay 1 5 := by
  rintro ⟨h, h₁, h₂⟩
  obtain ⟨k, hk⟩ := moves h h₂
  have e : old 5 1 = old 5 (5 + 6 * k) := by
    rw [← six_moved, ← hk, ← map_smul, six_x]
    exact (h₁ 1).symm
  have := (isExtension (m := 6) (by norm_num) (5 : ℤ)).1 e
  omega

/-- `x + 1` satisfies the rule `6x = 8` in the group with the rule `6x = 2`, and there is an
equivalence that sends the `x` of the rule `6x = 8` to it. -/
theorem eight : (6 : ℤ) • (x 2 + old 2 1) = old 2 8 ∧
    ∃ h : G 8 ≃ₗ[ℤ] G 2, (∀ n, h (old 8 n) = old 2 n) ∧
      (∀ z, proj 6 2 (h z) = proj 6 8 z) ∧ h (x 8) = x 2 + old 2 1 := by
  refine ⟨six_moved 2 1, ?_⟩
  obtain ⟨h, h₁, h₂⟩ := (sameWay_iff 8 2).mpr ⟨1, by norm_num⟩
  refine ⟨h, h₁, h₂, ?_⟩
  obtain ⟨k, hk⟩ := moves h h₂
  have e : old 2 8 = old 2 (2 + 6 * k) := by
    rw [← six_moved, ← hk, ← map_smul, six_x]
    exact (h₁ 8).symm
  have := (isExtension (m := 6) (by norm_num) (2 : ℤ)).1 e
  rw [hk, show k = 1 by omega]

/-- `mod.glue.eg-six`. In the group with the rule `6x = 2` let `t = 3x - 1`. Then `2t = 0`, `t ≠ 0`,
so `3x ≠ 1`; every element is `n x` or `n x + t` in exactly one way, `1 = 3x - t`, and `x`, `3x - 1`
is a basis of `ℤx ⊕ ℤ1` whose second member has the double `6x - 2`. The rule `6x = 8` gives the
same way. Every way is that of exactly one `a` in `0, …, 5`, with the groups of the table; these are
four groups. The rules `6x = 1` and `6y = 5` give the group `ℤ` in two different ways: an
equivalence would send `x` to some `y + k`, and `6(y + k) = 5 + 6k`. -/
theorem eg_six :
    (t = (3 : ℤ) • x 2 - old 2 1 ∧ (2 : ℤ) • t = 0 ∧ t ≠ 0 ∧ (3 : ℤ) • x 2 ≠ old 2 1 ∧
      (∀ y : G 2, ∃! p : ℤ × Fin 2, y = p.1 • x 2 + (p.2 : ℕ) • t) ∧
      old 2 1 = (3 : ℤ) • x 2 - t ∧
      (∃ b : Module.Basis (Fin 2) ℤ (ℤ × ℤ), b 0 = (0, 1) ∧ b 1 = (-1, 3)) ∧
      -((2, -6) : ℤ × ℤ) = (2 : ℤ) • ((-1, 3) : ℤ × ℤ)) ∧
    ((6 : ℤ) • (x 2 + old 2 1) = old 2 8 ∧ SameWay 8 2) ∧
    ((∀ (E : Type*) [AddCommGroup E] (i : ℤ →ₗ[ℤ] E) (q : E →ₗ[ℤ] ZMod 6),
      Injective i → Exact i q → Surjective q →
        ∃! a : Fin 6, Equivalent i q (old (a : ℕ)) (proj 6 ((a : ℕ) : ℤ))) ∧
      ∀ a b : Fin 6, SameWay (a : ℕ) (b : ℕ) → a = b) ∧
    (Nonempty (G 0 ≃+ ℤ × ZMod 6) ∧ Nonempty (G 1 ≃+ ℤ) ∧
      Nonempty (G 2 ≃+ ℤ × ZMod 2) ∧ Nonempty (G 3 ≃+ ℤ × ZMod 3) ∧
      Nonempty (G 4 ≃+ ℤ × ZMod 2) ∧ Nonempty (G 5 ≃+ ℤ)) ∧
    (∀ g h : ℕ, 1 ≤ g → 1 ≤ h → Nonempty ((ℤ × ZMod g) ≃+ ℤ × ZMod h) → g = h) ∧
    ((∀ (h : G 1 ≃ₗ[ℤ] G 5), (∀ z, proj 6 5 (h z) = proj 6 1 z) →
        ∃ k : ℤ, h (x 1) = x 5 + old 5 k) ∧
      (∀ k : ℤ, (6 : ℤ) • (x 5 + old 5 k) = old 5 (5 + 6 * k) ∧ 5 + 6 * k ≠ 1) ∧
      ¬ SameWay 1 5) := by
  have inj (a b : Fin 6) (h : SameWay (a : ℕ) (b : ℕ)) : a = b := by
    obtain ⟨c, hc⟩ := (sameWay_iff _ _).mp h
    exact Fin.ext (by omega)
  refine ⟨⟨rfl, two_t, t_ne, fun h => t_ne (sub_eq_zero.mpr h), decompose, by rw [t]; abel,
    basis⟩, ⟨eight.1, (sameWay_iff 8 2).mpr ⟨1, by norm_num⟩⟩, ⟨fun E _ i q hi ex sq => ?_, inj⟩,
    table, fun g h hg hh ⟨e⟩ => ?_, fun h h₂ => moves h h₂, fun k => ⟨six_moved 5 k, by omega⟩,
    one_five⟩
  · obtain ⟨a, h, h₁, h₂⟩ := exists_rule i q hi ex sq
    have pos := Int.emod_nonneg a (show (6 : ℤ) ≠ 0 by norm_num)
    have lt := Int.emod_lt_of_pos a (show (0 : ℤ) < 6 by norm_num)
    let r : Fin 6 := ⟨(a % 6).toNat, by omega⟩
    have hr : ((r : ℕ) : ℤ) = a % 6 := Int.toNat_of_nonneg pos
    obtain ⟨f, f₁, f₂⟩ := (sameWay_iff a (r : ℕ)).mpr ⟨a / 6, by rw [hr]; omega⟩
    refine ⟨r, ⟨h.trans f, fun n => (congrArg f (h₁ n)).trans (f₁ n),
      fun y => (f₂ _).trans (h₂ y)⟩, ?_⟩
    rintro b ⟨g, g₁, g₂⟩
    refine inj _ _ ⟨g.symm.trans (h.trans f), fun n => ?_, fun y => ?_⟩
    · change f (h (g.symm (old _ n))) = _
      rw [← g₁, g.symm_apply_apply, h₁]
      exact f₁ n
    · change proj 6 _ (f (h (g.symm y))) = _
      rw [← g.apply_symm_apply y, g₂, g.symm_apply_apply]
      exact (f₂ _).trans (h₂ _)
  · have : NeZero g := ⟨by omega⟩
    have : NeZero h := ⟨by omega⟩
    exact (card_torsion (AddEquiv.refl (ℤ × ZMod g))).symm.trans (card_torsion e)

end Arche.Lessons.Next.N9Extensions.EgSix
#print axioms Arche.Lessons.Next.N9Extensions.EgSix.eg_six
