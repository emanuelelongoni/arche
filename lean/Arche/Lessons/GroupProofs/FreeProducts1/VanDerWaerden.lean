import Arche.Lessons.GroupProofs.FreeProducts1.Shared
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Units.Equiv

/-! The normal form theorem by van der Waerden's method: each factor acts on the set of reduced
sequences, and a reduced sequence is recovered from its permutation as the image of `[]`. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeProducts1.VanDerWaerden

open Relation FreeWords1.Confluence Shared

universe u v
variable {I : Type u} {G : I → Type v} [∀ i, Group (G i)]

variable (G) in
/-- The reduced sequences that do not begin with a letter of the factor `i`. -/
abbrev Rest (i : I) : Type max u v := {r : Red G // ∀ b ∈ r.1.head?, i ≠ b.1}

theorem isReduced_cons {i : I} {g : G i} {w : Sequence G} :
    IsReduced (⟨i, g⟩ :: w) ↔ g ≠ 1 ∧ (∀ b ∈ w.head?, i ≠ b.1) ∧ IsReduced w := by
  simp only [isReduced_iff, List.isChain_cons, List.forall_mem_cons]
  tauto

open Classical in
/-- `⟨g; r⟩`: put `g` in front of `r`, unless `g` is the identity. -/
noncomputable def join (i : I) (x : G i × Rest G i) : Red G :=
  if h : x.1 = 1 then x.2.1 else ⟨⟨i, x.1⟩ :: x.2.1.1, isReduced_cons.2 ⟨h, x.2.2, x.2.1.2⟩⟩

theorem join_one (i : I) (r : Rest G i) : join i (1, r) = r.1 := by simp [join]

theorem join_ne {i : I} {g : G i} (h : g ≠ 1) (r : Rest G i) :
    (join i (g, r)).1 = ⟨i, g⟩ :: r.1.1 := by simp [join, h]

/-- Every reduced sequence is `⟨g; r⟩` for exactly one pair `(g, r)`. -/
theorem join_bijective (i : I) : Function.Bijective (join (G := G) i) := by
  constructor
  · rintro ⟨g, r⟩ ⟨g', r'⟩ e
    have e' := congrArg Subtype.val e
    by_cases h : g = 1 <;> by_cases h' : g' = 1
    · subst h h'
      rw [join_one, join_one] at e
      rw [Subtype.ext e]
    · subst h
      rw [join_one, join_ne h'] at e'
      exact absurd rfl (r.2 ⟨i, g'⟩ (by simp [e']))
    · subst h'
      rw [join_one, join_ne h] at e'
      exact absurd rfl (r'.2 ⟨i, g⟩ (by simp [← e']))
    · rw [join_ne h, join_ne h'] at e'
      simp only [List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e'
      rw [e'.1, Subtype.ext (Subtype.ext e'.2)]
  · rintro ⟨w, hw⟩
    rcases w with _ | ⟨⟨j, g⟩, w⟩
    · exact ⟨(1, ⟨⟨[], hw⟩, by simp⟩), join_one i _⟩
    · by_cases hj : i = j
      · subst hj
        have h := isReduced_cons.1 hw
        exact ⟨(g, ⟨⟨w, h.2.2⟩, h.2.1⟩), Subtype.ext (join_ne h.1 _)⟩
      · exact ⟨(1, ⟨⟨_, hw⟩, by simpa using hj⟩), join_one i _⟩

/-- The action of the factor `i`: `σ_i(g)⟨h; r⟩ = ⟨gh; r⟩`. -/
noncomputable def sigmaFun (i : I) (g : G i) (t : Red G) : Red G :=
  let x := (Equiv.ofBijective _ (join_bijective i)).symm t
  join i (g * x.1, x.2)

theorem sigmaFun_join (i : I) (g h : G i) (r : Rest G i) :
    sigmaFun i g (join i (h, r)) = join i (g * h, r) := by
  have : (Equiv.ofBijective _ (join_bijective i)).symm (join i (h, r)) = (h, r) :=
    (Equiv.ofBijective _ (join_bijective i)).symm_apply_apply (h, r)
  simp only [sigmaFun, this]

theorem sigmaFun_mul (i : I) (g g' : G i) (t : Red G) :
    sigmaFun i g (sigmaFun i g' t) = sigmaFun i (g * g') t := by
  obtain ⟨⟨h, r⟩, rfl⟩ := (join_bijective i).2 t
  rw [sigmaFun_join, sigmaFun_join, sigmaFun_join, mul_assoc]

theorem sigmaFun_one (i : I) (t : Red G) : sigmaFun i 1 t = t := by
  obtain ⟨⟨h, r⟩, rfl⟩ := (join_bijective i).2 t
  rw [sigmaFun_join, one_mul]

/-- Each `σ_i` is a homomorphism into the permutations of the set of reduced sequences. -/
noncomputable def sigma (i : I) : G i →* Equiv.Perm (Red G) where
  toFun g :=
    { toFun := sigmaFun i g
      invFun := sigmaFun i g⁻¹
      left_inv := fun t => by rw [sigmaFun_mul, inv_mul_cancel, sigmaFun_one]
      right_inv := fun t => by rw [sigmaFun_mul, mul_inv_cancel, sigmaFun_one] }
  map_one' := Equiv.ext (sigmaFun_one i)
  map_mul' g g' := Equiv.ext fun t => (sigmaFun_mul i g g' t).symm

/-- The permutation of a sequence, the composite of the permutations of its letters. -/
noncomputable def perm (w : Sequence G) : Equiv.Perm (Red G) :=
  (w.map fun l => sigma l.1 l.2).prod

theorem perm_append (p q : Sequence G) : perm (p ++ q) = perm p * perm q := by simp [perm]

/-- A step does not change the permutation. -/
theorem perm_step {w v : Sequence G} (h : Step w v) : perm w = perm v := by
  rcases h with ⟨p, r, q⟩
  rw [perm_append, perm_append, perm_append, perm_append]
  congr 2
  rcases r with ⟨i⟩ | ⟨i, g, k⟩ <;> simp [perm]

theorem perm_steps {w v : Sequence G} (h : Steps w v) : perm w = perm v := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (perm_step h)

/-- Evaluating a reduced sequence at `[]` recovers the sequence. -/
theorem perm_nil : ∀ {w : Sequence G} (h : IsReduced w), perm w .nil = ⟨w, h⟩
  | [], _ => rfl
  | ⟨i, g⟩ :: w, h => by
    have h' := isReduced_cons.1 h
    have e : perm (⟨i, g⟩ :: w) = sigma i g * perm w := by simp [perm]
    rw [e, Equiv.Perm.mul_apply, perm_nil h'.2.2]
    let r : Rest G i := ⟨⟨w, h'.2.2⟩, h'.2.1⟩
    change sigmaFun i g r.1 = _
    rw [← join_one i r, sigmaFun_join, mul_one]
    exact Subtype.ext (join_ne h'.1 r)

/-- Statement 1: the reduced sequence below `w` is `σ_w([])`. -/
theorem uniqueForms : UniqueForms G := by
  intro w
  obtain ⟨r, hr, hs⟩ := exists_form terminating w
  refine ⟨r, ⟨hr, hs⟩, ?_⟩
  rintro r' ⟨hr', hs'⟩
  have e : perm r' = perm r := (perm_steps hs').symm.trans (perm_steps hs)
  have := congrArg (fun s => s .nil) e
  simp only [perm_nil hr', perm_nil hr] at this
  exact congrArg Subtype.val this

/-- The reduced form of `w`, defined as `σ_w([])`. -/
noncomputable def rho (w : Sequence G) : Red G := perm w .nil

theorem steps_rho (w : Sequence G) : Steps w (rho w).1 := by
  obtain ⟨r, hr, hs⟩ := exists_form terminating w
  rwa [rho, perm_steps hs, perm_nil hr]

theorem perm_rho (w : Sequence G) : perm (rho w).1 = perm w := (perm_steps (steps_rho w)).symm

theorem perm_formalInv (w : Sequence G) : perm (formalInv w) = (perm w)⁻¹ := by
  simp [perm, formalInv, List.prod_inv_reverse, Function.comp_def]

variable (G) in
/-- The permutations of all sequences form a subgroup of the group of permutations. -/
noncomputable def Sigma' : Subgroup (Equiv.Perm (Red G)) where
  carrier := Set.range perm
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p ++ q, perm_append p q⟩
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    exact ⟨formalInv p, perm_formalInv p⟩

variable (G) in
/-- `Φ`: a reduced sequence corresponds to its permutation. -/
noncomputable def phi : Red G ≃ Sigma' G :=
  Equiv.ofBijective (fun r => ⟨perm r.1, r.1, rfl⟩) <| by
    constructor
    · intro r s e
      have := congrArg (fun x : Sigma' G => x.1 .nil) e
      simpa only [perm_nil r.2, perm_nil s.2] using this
    · rintro ⟨_, w, rfl⟩
      exact ⟨rho w, Subtype.ext (perm_rho w)⟩

theorem phi_val (r : Red G) : (phi G r).1 = perm r.1 := rfl

/-- The group structure is carried over from the group of permutations. -/
noncomputable instance group : Group (Red G) := (phi G).group

theorem phi_mul (r s : Red G) : phi G (r * s) = phi G r * phi G s :=
  (phi G).apply_symm_apply _

theorem phi_one : phi G 1 = 1 := (phi G).apply_symm_apply _

theorem phi_inv (r : Red G) : phi G r⁻¹ = (phi G r)⁻¹ := (phi G).apply_symm_apply _

/-- The product carried over from the permutations is `u · v = ρ(uv)`. -/
theorem mul_eq (r s : Red G) : r * s = rho (r.1 ++ s.1) := by
  apply (phi G).injective
  apply Subtype.ext
  rw [phi_mul, phi_val, perm_rho, perm_append]
  rfl

/-- `Φ(ι_i(g)) = σ_i(g)`. -/
theorem phi_iota (i : I) (g : G i) : (phi G (iota i g)).1 = sigma i g := by
  rw [phi_val, ← perm_steps (steps_iota i g)]
  simp [perm]

theorem prod_terms (r : Red G) : (r.1.map fun l => iota l.1 l.2).prod = r := by
  apply (phi G).injective
  apply Subtype.ext
  have key : ∀ w : Sequence G, (phi G (w.map fun l => iota l.1 l.2).prod).1 = perm w := by
    intro w
    induction w with
    | nil => rw [List.map_nil, List.prod_nil, phi_one]; rfl
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons, phi_mul, Subgroup.coe_mul, ih, phi_iota]
      simp [perm]
  rw [key, phi_val]

theorem isSequenceGroup : IsSequenceGroup (group (G := G)) where
  mul u v := by rw [mul_eq]; exact steps_rho _
  one := (phi G).injective (phi_one.trans rfl)
  inv r := by
    have : r⁻¹ = ⟨formalInv r.1, isReduced_formalInv r.2⟩ := by
      apply (phi G).injective
      apply Subtype.ext
      rw [phi_inv, phi_val, perm_formalInv]
      rfl
    rw [this]
  iota_mul i g h := by
    apply (phi G).injective
    apply Subtype.ext
    rw [phi_mul, Subgroup.coe_mul, phi_iota, phi_iota, phi_iota, map_mul]
  iota_inj := iota_injective
  prod_terms := prod_terms
  generate := generate_of_prod_terms prod_terms
  concat u v h := concat_of_unique uniqueForms (u * v).2 (by rw [mul_eq]; exact steps_rho _) h

/-- `grp.free.free-product-normal-form.proof-van-der-waerden-action`: every sequence has exactly one
reduced form, and the reduced sequences form a group under `u · v = ρ(uv)`, with the empty sequence as
identity, formal inverses, injective homomorphisms from the factors whose images generate, every
reduced sequence the product of its terms, and concatenation as product when it is reduced. -/
theorem sequences_form_group_by_action : SequencesFormGroup G :=
  ⟨uniqueForms, group, isSequenceGroup⟩

end Arche.Lessons.GroupProofs.FreeProducts1.VanDerWaerden
