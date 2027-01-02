import Arche.Lessons.GroupProofs.FreeProducts1.Shared

/-! The normal form theorem by the diamond lemma: two steps on one sequence can be rejoined. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeProducts1.Diamond

open Relation FreeWords1.Confluence Shared

universe u v
variable {I : Type u} {G : I → Type v} [∀ i, Group (G i)]

/-- Two results of steps that can be brought together again. -/
def Joins (u₁ u₂ : Sequence G) : Prop := ∃ s, Steps u₁ s ∧ Steps u₂ s

theorem Joins.symm {u₁ u₂ : Sequence G} : Joins u₁ u₂ → Joins u₂ u₁ := fun ⟨s, h₁, h₂⟩ => ⟨s, h₂, h₁⟩

theorem Joins.of_eq {u₁ u₂ : Sequence G} (h : u₁ = u₂) : Joins u₁ u₂ := ⟨u₂, h ▸ .refl, .refl⟩

/-- Disjoint sites: one further step on each side gives the common sequence. -/
theorem joins_disjoint {a a' b b' : Sequence G} (ha : Rule a a') (hb : Rule b b')
    (p q r : Sequence G) : Joins (p ++ a' ++ (q ++ b ++ r)) (p ++ a ++ q ++ b' ++ r) :=
  ⟨p ++ a' ++ q ++ b' ++ r, .single (by simpa using Step.mk (p ++ a' ++ q) hb r),
    .single (by simpa using Step.mk p ha (q ++ b' ++ r))⟩

/-- Two steps, the site of the second beginning `c` letters after that of the first. -/
theorem joins_of_le {a a' b b' : Sequence G} (ha : Rule a a') (hb : Rule b b')
    (p c q q' : Sequence G) (e : a ++ q = c ++ (b ++ q')) :
    Joins (p ++ a' ++ q) (p ++ c ++ b' ++ q') := by
  rcases ha with ⟨i⟩ | ⟨i, g, h⟩
  · rcases c with _ | ⟨x, c⟩
    · rcases hb with ⟨j⟩ | ⟨j, k, l⟩
      · -- the same deletion
        obtain ⟨-, rfl⟩ : _ ∧ q = q' := by simpa using e
        exact .of_eq (by simp)
      · -- deletion of the first letter of a merge
        simp only [List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.injEq] at e
        obtain ⟨⟨rfl, e⟩, rfl⟩ := e
        obtain rfl := eq_of_heq e
        exact .of_eq (by simp)
    · obtain ⟨rfl, rfl⟩ : _ ∧ q = c ++ (b ++ q') := by simpa using e
      simpa using joins_disjoint (.del i) hb p c q'
  · rcases c with _ | ⟨x, _ | ⟨y, c⟩⟩
    · rcases hb with ⟨j⟩ | ⟨j, k, l⟩
      · -- deletion of the first letter of a merge
        simp only [List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.injEq] at e
        obtain ⟨⟨rfl, e⟩, rfl⟩ := e
        obtain rfl := eq_of_heq e
        exact .of_eq (by simp)
      · -- the same merge
        simp only [List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.injEq] at e
        obtain ⟨⟨rfl, e⟩, ⟨-, e'⟩, rfl⟩ := e
        obtain rfl := eq_of_heq e
        obtain rfl := eq_of_heq e'
        exact .of_eq (by simp)
    · rcases hb with ⟨j⟩ | ⟨j, k, l⟩
      · -- deletion of the second letter of a merge
        simp only [List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.injEq] at e
        obtain ⟨rfl, ⟨rfl, e⟩, rfl⟩ := e
        obtain rfl := eq_of_heq e
        exact .of_eq (by simp)
      · -- two merges sharing one letter: the associative law of the factor
        simp only [List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.injEq] at e
        obtain ⟨rfl, ⟨rfl, e⟩, rfl⟩ := e
        obtain rfl := eq_of_heq e
        refine ⟨p ++ [⟨i, g * h * l⟩] ++ q', .single ?_, .single ?_⟩
        · simpa using Step.mk p (.merge i (g * h) l) q'
        · simpa [mul_assoc] using Step.mk p (.merge i g (h * l)) q'
    · obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ q = c ++ (b ++ q') := by simpa using e
      simpa using joins_disjoint (.merge i g h) hb p c q'

/-- The system of the two rules is locally confluent. -/
theorem locallyConfluent : LocallyConfluent (Step (G := G)) := by
  rintro w u₁ u₂ ⟨p, ha, q⟩ h₂
  generalize hw : p ++ _ ++ q = w at h₂
  rcases h₂ with ⟨p', hb, q'⟩
  rw [List.append_assoc, List.append_assoc, List.append_eq_append_iff] at hw
  rcases hw with ⟨c, rfl, e⟩ | ⟨c, rfl, e⟩
  · exact joins_of_le ha hb p c q q' e
  · exact (joins_of_le hb ha p' c q' q e).symm

/-- Statement 1, by the confluence lemma. -/
theorem uniqueForms : UniqueForms G := confluence terminating locallyConfluent

/-- The reduced form of a sequence. -/
noncomputable def rho (w : Sequence G) : Red G := ⟨(uniqueForms w).choose, (uniqueForms w).choose_spec.1.1⟩

theorem steps_rho (w : Sequence G) : Steps w (rho w).1 := (uniqueForms w).choose_spec.1.2

theorem rho_eq {w : Sequence G} {r : Red G} (h : Steps w r.1) : rho w = r :=
  Subtype.ext ((uniqueForms w).unique ⟨(rho w).2, steps_rho w⟩ ⟨r.2, h⟩)

theorem rho_congr {w v : Sequence G} (h : Steps w v) : rho w = rho v :=
  rho_eq (h.trans (steps_rho v))

theorem rho_self (u : Red G) : rho u.1 = u := rho_eq .refl

/-- The equations `(∗)`. -/
theorem rho_left (p q : Sequence G) : rho ((rho p).1 ++ q) = rho (p ++ q) :=
  (rho_congr (by simpa using (steps_rho p).context [] q)).symm

theorem rho_right (p q : Sequence G) : rho (p ++ (rho q).1) = rho (p ++ q) :=
  (rho_congr (by simpa using (steps_rho q).context p [])).symm

/-- `u u⁻¹` is brought to the empty sequence from the middle outwards. -/
theorem steps_mul_inv (w : Sequence G) : Steps (w ++ formalInv w) [] := by
  induction w with
  | nil => exact .refl
  | cons l w ih =>
    obtain ⟨i, g⟩ := l
    have h₁ : Steps (⟨i, g⟩ :: w ++ formalInv (⟨i, g⟩ :: w)) [⟨i, g⟩, ⟨i, g⁻¹⟩] := by
      simpa [formalInv] using ih.context [⟨i, g⟩] [⟨i, g⁻¹⟩]
    refine h₁.trans (.head (b := [⟨i, 1⟩]) ?_ (.single ?_))
    · simpa using Step.mk [] (.merge i g g⁻¹) []
    · simpa using Step.mk [] (.del i) []

theorem formalInv_formalInv (w : Sequence G) : formalInv (formalInv w) = w := by
  simp [formalInv, Function.comp_def]

/-- The group of reduced sequences, with `u · v = ρ(uv)`; associativity holds because both bracketings
are the reduced form of `uvw`. -/
noncomputable instance group : Group (Red G) where
  mul u v := rho (u.1 ++ v.1)
  one := .nil
  inv u := ⟨formalInv u.1, isReduced_formalInv u.2⟩
  mul_assoc u v w := by
    change rho ((rho (u.1 ++ v.1)).1 ++ w.1) = rho (u.1 ++ (rho (v.1 ++ w.1)).1)
    rw [rho_left, rho_right, List.append_assoc]
  one_mul u := rho_self u
  mul_one u := by
    change rho (u.1 ++ []) = u
    rw [List.append_nil, rho_self]
  inv_mul_cancel u := by
    change rho (formalInv u.1 ++ u.1) = .nil
    have := steps_mul_inv (formalInv u.1)
    rw [formalInv_formalInv] at this
    exact rho_eq this

theorem mul_def (u v : Red G) : u * v = rho (u.1 ++ v.1) := rfl

theorem rho_append (p q : Sequence G) : rho (p ++ q) = rho p * rho q := by
  rw [mul_def, rho_left, rho_right]

theorem iota_eq_rho (i : I) (g : G i) : iota i g = rho [⟨i, g⟩] := (rho_eq (steps_iota i g)).symm

/-- The product of the terms of any sequence is its reduced form. -/
theorem prod_iota (w : Sequence G) : (w.map fun l => iota l.1 l.2).prod = rho w := by
  induction w with
  | nil => exact (rho_self .nil).symm
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, ih, iota_eq_rho, ← rho_append, List.singleton_append]

theorem isSequenceGroup : IsSequenceGroup (group (G := G)) where
  mul u v := steps_rho _
  one := rfl
  inv _ := rfl
  iota_mul i g h := by
    rw [iota_eq_rho, iota_eq_rho, iota_eq_rho, ← rho_append]
    exact (rho_congr (.single (by simpa using Step.mk [] (.merge i g h) []))).symm
  iota_inj := iota_injective
  prod_terms u := by rw [prod_iota, rho_self]
  generate := generate_of_prod_terms fun u => by rw [prod_iota, rho_self]
  concat u v h := concat_of_unique uniqueForms (rho _).2 (steps_rho _) h

/-- `grp.free.free-product-normal-form.proof-diamond-lemma`: every sequence has exactly one reduced
form, and the reduced sequences form a group under `u · v = ρ(uv)`, with the empty sequence as
identity, formal inverses, injective homomorphisms from the factors whose images generate, every
reduced sequence the product of its terms, and concatenation as product when it is reduced. -/
theorem sequences_form_group : SequencesFormGroup G := ⟨uniqueForms, group, isSequenceGroup⟩

end Arche.Lessons.GroupProofs.FreeProducts1.Diamond
