import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Automorphism groups, conjugacy classes, and the automorphisms of S₃

Certificates for four proofs of the homomorphisms cluster: `Aut(G)` is a subgroup of `Sym(G)`, what
an automorphism preserves, and two proofs that every automorphism of `S₃` is inner.

`Aut(G)` is `MulAut G`, with composition as product; the inner automorphism `c_g` is
`MulAut.conj g`, that is `x ↦ g x g⁻¹`, and `Inn(G)` is its range.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsAndClasses

section SubgroupOfSym

variable {G : Type*} [Group G]

/-- `grp.homs.automorphism-group.proof-subgroup-of-sym`.
The subgroup test in `Sym(G)`: identity, composites, inverses. The second part says that the group
so obtained is the group `MulAut G` used elsewhere. -/
theorem automorphisms_form_subgroup :
    ∃ A : Subgroup (Equiv.Perm G),
      (A : Set (Equiv.Perm G)) = {f | ∀ x y, f (x * y) = f x * f y} ∧
      ∃ e : MulAut G ≃* A, ∀ f x, (e f : Equiv.Perm G) x = f x := by
  let A : Subgroup (Equiv.Perm G) :=
    { carrier := {f | ∀ x y, f (x * y) = f x * f y}
      one_mem' := fun x y => rfl
      mul_mem' := by
        intro f g hf hg x y
        change f (g (x * y)) = f (g x) * f (g y)
        rw [hg, hf]
      inv_mem' := by
        intro f hf x y
        -- `f` carries both sides to `xy`
        apply f.injective
        have cancel : ∀ z, f (f⁻¹ z) = z := f.apply_symm_apply
        rw [hf, cancel, cancel, cancel] }
  refine ⟨A, rfl, ?_⟩
  exact ⟨{ toFun := fun f => ⟨f.toEquiv, map_mul f⟩
           invFun := fun f => { f.1 with map_mul' := f.2 }
           left_inv := fun f => rfl
           right_inv := fun f => rfl
           map_mul' := fun f g => rfl }, fun f x => rfl⟩

end SubgroupOfSym

section Classes

variable {G : Type*} [Group G]

/-- The conjugacy class of `x`. -/
def K (x : G) : Set G := {y | ∃ g : G, y = g * x * g⁻¹}

theorem image_order (f : MulAut G) (n : ℕ) :
    f '' {x | orderOf x = n} = {x | orderOf x = n} := by
  -- every automorphism maps the set into itself; apply this to `f` and to `f⁻¹`
  have into : ∀ h : MulAut G, ∀ x : G, orderOf x = n → orderOf (h x) = n :=
    fun h x hx => (h.orderOf_eq x).trans hx
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact into f x hx
  · exact fun y hy => ⟨f⁻¹ y, into f⁻¹ y hy, MulAut.apply_inv_self G f y⟩

theorem image_center (f : MulAut G) :
    f '' (Subgroup.center G : Set G) = (Subgroup.center G : Set G) := by
  have into : ∀ h : MulAut G, ∀ z ∈ Subgroup.center G, h z ∈ Subgroup.center G := by
    intro h z hz
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro g
    obtain ⟨g, rfl⟩ := h.surjective g
    rw [← map_mul, hz g, map_mul]
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact into f z hz
  · exact fun y hy => ⟨f⁻¹ y, into f⁻¹ y hy, MulAut.apply_inv_self G f y⟩

theorem image_class (f : MulAut G) (x : G) : f '' K x = K (f x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨f g, by rw [map_mul, map_mul, map_inv]⟩
  · rintro _ ⟨h, rfl⟩
    obtain ⟨g, rfl⟩ := f.surjective h
    exact ⟨g * x * g⁻¹, ⟨g, rfl⟩, by rw [map_mul, map_mul, map_inv]⟩

theorem class_conj (g x : G) : K (g * x * g⁻¹) = K x := by
  ext y
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h * g, by simp only [mul_inv_rev, mul_assoc]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h * g⁻¹, by simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]⟩

/-- `grp.homs.automorphisms-permute-classes.proof-push-through-f`.
`f` maps the elements of order `n` and the centre into themselves, and so does `f⁻¹`; conjugation is
pushed through `f`, using that every `h` is some `f(g)`; and `c_g(x)` lies in the class of `x`. -/
theorem automorphisms_permute_classes (f : MulAut G) :
    -- 1
    ((∀ n : ℕ, 1 ≤ n → f '' {x | orderOf x = n} = {x | orderOf x = n}) ∧
      f '' (Subgroup.center G : Set G) = (Subgroup.center G : Set G)) ∧
    -- 2
    ((∀ x : G, f '' K x = K (f x)) ∧
      (∃ π : Equiv.Perm {S : Set G // ∃ x, S = K x}, ∀ S, (π S : Set G) = f '' (S : Set G)) ∧
      ∀ x : G, Nonempty (K x ≃ K (f x))) ∧
    -- 3
    (∀ g x : G, MulAut.conj g '' K x = K x) ∧
    -- the consequence
    ((∃ x : G, f x ∉ K x) → f ∉ (MulAut.conj : G →* MulAut G).range) := by
  refine ⟨⟨fun n _ => image_order f n, image_center f⟩, ⟨image_class f, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨Equiv.ofBijective
      (fun S => ⟨f '' (S : Set G), by
        obtain ⟨_, x, rfl⟩ := S
        exact ⟨f x, image_class f x⟩⟩) ⟨?_, ?_⟩, fun S => rfl⟩
    · intro S S' h
      exact Subtype.ext (f.injective.image_injective (congrArg Subtype.val h))
    · rintro ⟨_, y, rfl⟩
      refine ⟨⟨K (f⁻¹ y), _, rfl⟩, Subtype.ext ?_⟩
      change f '' K (f⁻¹ y) = K y
      rw [image_class, MulAut.apply_inv_self]
  · intro x
    rw [← image_class]
    exact ⟨Equiv.Set.image f (K x) f.injective⟩
  · intro g x
    rw [image_class, MulAut.conj_apply, class_conj]
  · rintro ⟨x, hx⟩ ⟨g, rfl⟩
    exact hx ⟨g, MulAut.conj_apply g x⟩

end Classes

section SymmetricGroupOfDegreeThree

/-- The symmetric group on three letters `0, 1, 2`. -/
abbrev S₃ := Equiv.Perm (Fin 3)

/-- The transposition `(0 1)`. -/
def t : S₃ := Equiv.swap 0 1
/-- The transposition `(1 2)`. -/
def s : S₃ := Equiv.swap 1 2
/-- The three-cycle `(0 1)(1 2)`, that is `0 ↦ 1 ↦ 2 ↦ 0`. -/
def u : S₃ := t * s

/-- The statement `grp.homs.aut-of-s3`: every automorphism is inner, `σ ↦ c_σ` is an isomorphism
onto `Aut(S₃)`, `Inn = Aut ≅ S₃`, and `Out = Aut/Inn` has one element. -/
def AutS₃Claim : Prop :=
  (∀ f : MulAut S₃, ∃ σ : S₃, f = MulAut.conj σ) ∧
  (∃ e : S₃ ≃* MulAut S₃, ∀ σ, e σ = MulAut.conj σ) ∧
  (MulAut.conj : S₃ →* MulAut S₃).range = ⊤ ∧
  Nonempty ((MulAut.conj : S₃ →* MulAut S₃).range ≃* S₃) ∧
  Nat.card (MulAut S₃ ⧸ (MulAut.conj : S₃ →* MulAut S₃).range) = 1

theorem card_S₃ : Nat.card S₃ = 6 := by
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl

/-- The six conjugations are different: each `σ ≠ e` moves some transposition. -/
theorem conj_injective : Function.Injective (MulAut.conj : S₃ →* MulAut S₃) := by
  have moves : ∀ σ : S₃, σ ≠ 1 → ∃ a b : Fin 3, a ≠ b ∧
      Equiv.swap (σ a) (σ b) ≠ Equiv.swap a b := by decide
  rw [injective_iff_map_eq_one]
  intro σ hσ
  by_contra ne
  obtain ⟨a, b, -, h⟩ := moves σ ne
  apply h
  -- the relabelling rule
  have rule : σ * Equiv.swap a b * σ⁻¹ = Equiv.swap (σ a) (σ b) := by
    rw [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right]
  rw [← rule, ← MulAut.conj_apply, hσ, MulAut.one_apply]

/-- Six different inner automorphisms among at most six automorphisms: they are all of them. -/
theorem claim_of_card_le (h : Nat.card (MulAut S₃) ≤ 6) : AutS₃Claim := by
  have bij : Function.Bijective (MulAut.conj : S₃ →* MulAut S₃) :=
    conj_injective.bijective_of_nat_card_le (h.trans card_S₃.ge)
  have top : (MulAut.conj : S₃ →* MulAut S₃).range = ⊤ := MonoidHom.range_eq_top.mpr bij.2
  refine ⟨fun f => ?_, ⟨MulEquiv.ofBijective _ bij, fun σ => rfl⟩, top,
    ⟨(MonoidHom.ofInjective conj_injective).symm⟩, ?_⟩
  · obtain ⟨σ, rfl⟩ := bij.2 f
    exact ⟨σ, rfl⟩
  · rw [top]
    exact Subgroup.index_top

/-- The set of transpositions. -/
abbrev T := {x : S₃ // ∃ a b : Fin 3, a ≠ b ∧ x = Equiv.swap a b}

/-- The transpositions are exactly the elements of order two. -/
theorem transposition_iff (x : S₃) : (∃ a b : Fin 3, a ≠ b ∧ x = Equiv.swap a b) ↔ orderOf x = 2 := by
  rw [orderOf_eq_prime_iff]
  revert x
  decide

theorem card_T : Nat.card T = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- An automorphism maps transpositions to transpositions. -/
theorem transposition_map (f : MulAut S₃) (x : S₃) :
    (∃ a b : Fin 3, a ≠ b ∧ x = Equiv.swap a b) ↔ ∃ a b : Fin 3, a ≠ b ∧ f x = Equiv.swap a b := by
  rw [transposition_iff, transposition_iff]
  constructor
  · intro h
    exact (image_order f 2).subset ⟨x, h, rfl⟩
  · intro h
    obtain ⟨y, hy, e⟩ := (image_order f 2).superset h
    exact f.injective e ▸ hy

/-- The permutation of the transpositions induced by an automorphism, as a homomorphism. -/
def ρ : MulAut S₃ →* Equiv.Perm T where
  toFun f := f.toEquiv.subtypeEquiv (transposition_map f)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `S₃` is generated by `t = (0 1)` and `u`: the powers of `u` and their products with `t`. -/
theorem generated (x : S₃) :
    x = 1 ∨ x = u ∨ x = u ^ 2 ∨ x = t ∨ x = t * u ∨ x = t * u ^ 2 := by
  revert x
  decide

/-- An automorphism is determined by its values at `t` and `u`. -/
theorem determined {f g : MulAut S₃} (ht : f t = g t) (hu : f u = g u) : f = g := by
  ext1 x
  rcases generated x with h | h | h | h | h | h <;> rw [h] <;>
    simp only [map_one, map_mul, map_pow, ht, hu]

/-- `grp.homs.aut-of-s3.proof-permute-transpositions`.
`ρ : Aut(S₃) → Sym(T)` is an injective homomorphism into a group of order six, and the six
conjugations are different. -/
theorem aut_S₃_by_transpositions : AutS₃Claim := by
  apply claim_of_card_le
  have inj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro f hf
    have fix : ∀ x : T, f x = x := fun x => congrArg Subtype.val (Equiv.congr_fun hf x)
    have ht : f t = t := fix ⟨t, 0, 1, by decide, rfl⟩
    have hs : f s = s := fix ⟨s, 1, 2, by decide, rfl⟩
    exact determined ht (by rw [u, map_mul, ht, hs]; rfl)
  calc Nat.card (MulAut S₃) ≤ Nat.card (Equiv.Perm T) := Nat.card_le_card_of_injective ρ inj
    _ = 6 := by rw [Nat.card_perm, card_T]; rfl

/-- `grp.homs.aut-of-s3.proof-generator-images`.
The pair `(f(t), f(u))` determines `f`, and there are `3 × 2` pairs of an element of order two and
an element of order three; the six conjugations are different. -/
theorem aut_S₃_by_generator_images : AutS₃Claim := by
  apply claim_of_card_le
  have ot : orderOf t = 2 := by rw [orderOf_eq_prime_iff]; decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ou : orderOf u = 3 := by rw [orderOf_eq_prime_iff]; decide
  let images : MulAut S₃ → {x : S₃ // orderOf x = 2} × {x : S₃ // orderOf x = 3} :=
    fun f => (⟨f t, (f.orderOf_eq t).trans ot⟩, ⟨f u, (f.orderOf_eq u).trans ou⟩)
  have inj : Function.Injective images := by
    intro f g h
    exact determined (congrArg (fun p => (p.1 : S₃)) h) (congrArg (fun p => (p.2 : S₃)) h)
  have two : Nat.card {x : S₃ // orderOf x = 2} = 3 :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun x => (transposition_iff x).symm)).trans card_T
  have three : Nat.card {x : S₃ // orderOf x = 3} = 2 := by
    have e : ∀ x : S₃, orderOf x = 3 ↔ x ^ 3 = 1 ∧ x ≠ 1 := fun x => orderOf_eq_prime_iff
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide
  calc Nat.card (MulAut S₃) ≤ _ := Nat.card_le_card_of_injective images inj
    _ = 3 * 2 := by rw [Nat.card_prod, two, three]

end SymmetricGroupOfDegreeThree

end Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsAndClasses
