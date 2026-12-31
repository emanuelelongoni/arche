import Mathlib
import Arche.Lessons.Astra.FreeSchreierIndexFormula1.Index

/-!
Certificates for the solutions of the exercises of `tech.do-linear-algebra-over-fp`.
-/

namespace Arche.Lessons.Sol.L8.B71

open Equiv Equiv.Perm

/-! ### Exercise 1 -/

def line (k : ZMod 5) : AddSubgroup (ZMod 5 × ZMod 5) where
  carrier := {p | p.2 = k * p.1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at *
    rw [ha, hb, mul_add]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at *
    rw [ha, mul_neg]

def vert : AddSubgroup (ZMod 5 × ZMod 5) where
  carrier := {p | p.1 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_add] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Prod.fst_neg] at *
    rw [ha, neg_zero]

theorem mem_line (k : ZMod 5) (p) : p ∈ line k ↔ p.2 = k * p.1 := Iff.rfl
theorem mem_vert (p) : p ∈ vert ↔ p.1 = 0 := Iff.rfl

def lineGen : Option (ZMod 5) → ZMod 5 × ZMod 5
  | none => (0, 1)
  | some k => (1, k)

def lineOf : Option (ZMod 5) → AddSubgroup (ZMod 5 × ZMod 5)
  | none => vert
  | some k => line k

def subOf : Option (Option (Option (ZMod 5))) → AddSubgroup (ZMod 5 × ZMod 5)
  | none => ⊥
  | some none => ⊤
  | some (some l) => lineOf l

instance (l : Option (ZMod 5)) : DecidablePred (· ∈ lineOf l) := by
  cases l with
  | none => exact fun p => decidable_of_iff _ (mem_vert p).symm
  | some k => exact fun p => decidable_of_iff _ (mem_line k p).symm

theorem gen_mem (l : Option (ZMod 5)) : lineGen l ∈ lineOf l := by
  revert l; decide

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem lineOf_eq (l : Option (ZMod 5)) : lineOf l = AddSubgroup.zmultiples (lineGen l) := by
  ext p
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro h
    have key : ∀ l : Option (ZMod 5), ∀ p, p ∈ lineOf l → ∃ n : Fin 5, (n.val : ℤ) • lineGen l = p := by
      decide
    obtain ⟨n, hn⟩ := key l p h
    exact ⟨_, hn⟩
  · rintro ⟨n, rfl⟩
    exact zsmul_mem (gen_mem l) n

theorem line_card (l : Option (ZMod 5)) : Nat.card (lineOf l) = 5 := by
  rw [lineOf_eq, Nat.card_zmultiples]
  apply addOrderOf_eq_prime
  · revert l; decide
  · revert l; decide

theorem plane_card : Nat.card (ZMod 5 × ZMod 5) = 25 := by simp

theorem subOf_bijective : Function.Bijective subOf := by
  constructor
  · intro a b h
    have c : ∀ a, Nat.card (subOf a) = match a with
        | none => 1 | some none => 25 | some (some _) => 5 := by
      rintro (_ | _ | l)
      · simp [subOf]
      · simp [subOf]
      · exact line_card l
    have hc : Nat.card (subOf a) = Nat.card (subOf b) := by rw [h]
    rw [c, c] at hc
    rcases a with _ | _ | l <;> rcases b with _ | _ | m <;> simp at hc ⊢
    have hm : lineGen l ∈ lineOf m := by
      have := gen_mem l
      change lineOf l = lineOf m at h
      rwa [h] at this
    have key : ∀ l m : Option (ZMod 5), lineGen l ∈ lineOf m → l = m := by
      decide
    exact key l m hm
  · intro H
    have hd : Nat.card H ∣ 5 ^ 2 := by
      have := H.card_addSubgroup_dvd_card
      rwa [plane_card] at this
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).1 hd
    interval_cases k
    · exact ⟨none, (AddSubgroup.card_eq_one.1 (by simpa using e)).symm⟩
    · have hne : H ≠ ⊥ := by
        rintro rfl
        simp at e
      obtain ⟨y, hy⟩ := H.ne_bot_iff_exists_ne_zero.1 hne
      obtain ⟨x, hx, x0⟩ : ∃ x, x ∈ H ∧ x ≠ 0 := ⟨y, y.2, fun h => hy (Subtype.ext h)⟩
      have key : ∀ x : ZMod 5 × ZMod 5, x ≠ 0 → ∃ l, x ∈ lineOf l := by decide
      obtain ⟨l, hl⟩ := key x x0
      refine ⟨some (some l), ?_⟩
      have h1 : AddSubgroup.zmultiples x ≤ H := AddSubgroup.zmultiples_le.2 hx
      have h2 : AddSubgroup.zmultiples x ≤ lineOf l := AddSubgroup.zmultiples_le.2 hl
      have hx5 : Nat.card (AddSubgroup.zmultiples x) = 5 := by
        rw [Nat.card_zmultiples]
        apply addOrderOf_eq_prime
        · have : ∀ x : ZMod 5 × ZMod 5, 5 • x = 0 := by decide
          exact this x
        · exact x0
      have e1 := AddSubgroup.eq_of_le_of_card_ge h1 (by rw [hx5, e]; norm_num)
      have e2 := AddSubgroup.eq_of_le_of_card_ge h2 (by rw [hx5, line_card])
      exact e2.symm.trans e1
    · refine ⟨some none, ?_⟩
      exact (AddSubgroup.eq_top_of_card_eq H (by rw [e, plane_card]; norm_num)).symm

theorem cyclic_iff (a) : IsAddCyclic (subOf a) ↔ a ≠ some none := by
  rcases a with _ | _ | l
  · simp only [subOf, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    exact isAddCyclic_of_subsingleton
  · simp only [subOf, ne_eq, not_true_eq_false, iff_false]
    intro h
    obtain ⟨g, hg'⟩ := h.exists_zsmul_surjective
    have hg := addOrderOf_eq_card_of_forall_mem_zmultiples (g := g) hg'
    have h5 : 5 • g = 0 := by
      have : ∀ x : ZMod 5 × ZMod 5, 5 • x = 0 := by decide
      exact Subtype.ext (this g.1)
    have := Nat.le_of_dvd (by norm_num) (addOrderOf_dvd_of_nsmul_eq_zero h5)
    rw [hg, AddSubgroup.card_top, plane_card] at this
    omega
  · simp only [subOf, ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true, iff_true]
    have : ∀ K : AddSubgroup (ZMod 5 × ZMod 5), K = AddSubgroup.zmultiples (lineGen l) →
        IsAddCyclic K := by
      rintro K rfl
      infer_instance
    exact this _ (lineOf_eq l)

/-- `x.tech.do-linear-algebra-over-fp.01.solution` -/
theorem subgroups_of_c5_c5 :
    Nat.card (AddSubgroup (ZMod 5 × ZMod 5)) = 8 ∧
    Nat.card {H : AddSubgroup (ZMod 5 × ZMod 5) // IsAddCyclic H} = 7 := by
  let e := Equiv.ofBijective subOf subOf_bijective
  constructor
  · rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    rfl
  · have f : {a // a ≠ some none} ≃ {H : AddSubgroup (ZMod 5 × ZMod 5) // IsAddCyclic H} :=
      e.subtypeEquiv fun a => (cyclic_iff a).symm
    rw [← Nat.card_congr f, Nat.card_eq_fintype_card]
    rfl

/-! ### Exercise 2 -/

/-- `x.tech.do-linear-algebra-over-fp.02.solution` -/
theorem exponent_two (G : Type*) [Group G] (h : ∀ x : G, x ^ 2 = 1) :
    (∀ a b : G, a * b = b * a) ∧
    (Finite G → ∃ n : ℕ, Nonempty (G ≃* (Fin n → Multiplicative (ZMod 2))) ∧ Nat.card G = 2 ^ n) := by
  have inv : ∀ a : G, a⁻¹ = a := fun a => inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h a)
  have comm : ∀ a b : G, a * b = b * a := by
    intro a b
    rw [← inv (a * b), mul_inv_rev, inv, inv]
  refine ⟨comm, fun _ => ?_⟩
  let _ : CommGroup G := { ‹Group G› with mul_comm := comm }
  let _ : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (n := 2) (fun x => h x.toMul)
  have : Module.Finite (ZMod 2) (Additive G) := Module.Finite.of_finite
  let n := Module.finrank (ZMod 2) (Additive G)
  let b := Module.finBasis (ZMod 2) (Additive G)
  let e : Additive G ≃+ (Fin n → ZMod 2) := b.equivFun.toAddEquiv
  let f : G ≃* (Fin n → Multiplicative (ZMod 2)) :=
    { toFun := fun g i => Multiplicative.ofAdd (e (Additive.ofMul g) i)
      invFun := fun v => (e.symm (fun i => (v i).toAdd)).toMul
      left_inv := fun g => by simp
      right_inv := fun v => by
        funext i
        simp
      map_mul' := fun x y => by
        funext i
        simp [ofMul_mul, map_add, ofAdd_add] }
  refine ⟨n, ⟨f⟩, ?_⟩
  rw [Nat.card_congr f.toEquiv]
  simp

/-! ### Exercise 3 -/

instance : DecidablePred (IsSwap : Perm (Fin 4) → Prop) := fun σ =>
  decidable_of_iff (∃ x y, x ≠ y ∧ σ = swap x y) Iff.rfl

/-- Homomorphisms from `S₄` to a commutative group are the choices of an element of order
dividing 2 (the image of a transposition). -/
theorem card_s4_hom (M : Type*) [CommGroup M] :
    Nat.card (Perm (Fin 4) →* M) = Nat.card {v : M // v ^ 2 = 1} := by
  let t : Perm (Fin 4) := swap 0 1
  have sq : ∀ f : Perm (Fin 4) →* M, f t ^ 2 = 1 := by
    intro f
    rw [← map_pow, show t ^ 2 = 1 by decide, map_one]
  refine Nat.card_congr (Equiv.ofBijective (fun f => ⟨f t, sq f⟩) ⟨?_, ?_⟩)
  · intro f g h
    have h' : f t = g t := congrArg Subtype.val h
    have conj : ∀ (f : Perm (Fin 4) →* M) (x y : Fin 4), x ≠ y → f (swap x y) = f t := by
      intro f x y hxy
      obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_swap (show (0 : Fin 4) ≠ 1 by decide) hxy)
      rw [← hc, map_mul, map_mul, map_inv, mul_comm (f c), mul_inv_cancel_right]
    ext σ
    induction σ using swap_induction_on with
    | one => simp
    | swap_mul s x y hxy ih =>
      rw [map_mul, map_mul, ih, conj f x y hxy, conj g x y hxy, h']
  · rintro ⟨v, hv⟩
    have hu : ∀ u : ℤˣ, u = 1 ∨ u = -1 := Int.units_eq_one_or
    let χ : ℤˣ →* M :=
      { toFun := fun u => if u = 1 then 1 else v
        map_one' := by simp
        map_mul' := by
          intro a b
          have hv' : v * v = 1 := by rw [← pow_two]; exact hv
          have n1 : (-1 : ℤˣ) ≠ 1 := by decide
          rcases hu a with rfl | rfl <;> rcases hu b with rfl | rfl <;> simp [n1, hv'] }
    refine ⟨χ.comp (Perm.sign : Perm (Fin 4) →* ℤˣ), Subtype.ext ?_⟩
    have : Perm.sign t = -1 := by decide
    have n1 : (-1 : ℤˣ) ≠ 1 := by decide
    simp [χ, this, n1]

theorem comm_s4 : commutator (Perm (Fin 4)) = alternatingGroup (Fin 4) := by
  apply le_antisymm alternatingGroup.commutator_perm_le
  rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro σ hσ
  have key : ∀ σ : Perm (Fin 4), σ ^ 3 = 1 → ∃ τ : Perm (Fin 4), τ * σ * τ⁻¹ * σ⁻¹ = σ := by
    decide
  have h3 : σ ^ 3 = 1 := by
    rw [← IsThreeCycle.orderOf hσ]; exact pow_orderOf_eq_one σ
  obtain ⟨τ, hτ⟩ := key σ h3
  rw [← hτ]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top τ) (Subgroup.mem_top σ)

theorem squares_s4 :
    Subgroup.closure (Set.range fun x : Perm (Fin 4) => x ^ 2) = alternatingGroup (Fin 4) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, mem_alternatingGroup, map_pow]
    exact Int.units_sq _
  · rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
    intro σ hσ
    have h3 : σ ^ 3 = 1 := by
      rw [← IsThreeCycle.orderOf hσ]; exact pow_orderOf_eq_one σ
    refine Subgroup.subset_closure ⟨σ ^ 2, ?_⟩
    change (σ ^ 2) ^ 2 = σ
    rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, h3, one_mul, pow_one]

abbrev C4 := Multiplicative (ZMod 4)

theorem hom_a4_c4 (f : alternatingGroup (Fin 4) →* C4) : f = 1 := by
  have htop : Subgroup.closure {σ : alternatingGroup (Fin 4) | IsThreeCycle (σ : Perm (Fin 4))} = ⊤ := by
    apply Subgroup.map_injective (alternatingGroup (Fin 4)).subtype_injective
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    refine Eq.trans ?_ closure_three_cycles_eq_alternating
    congr 1
    ext σ
    constructor
    · rintro ⟨τ, hτ, rfl⟩; exact hτ
    · intro h; exact ⟨⟨σ, IsThreeCycle.mem_alternatingGroup h⟩, h, rfl⟩
  refine MonoidHom.eq_of_eqOn_dense htop ?_
  intro σ hσ
  have h3 : σ ^ 3 = 1 := by
    apply Subtype.ext
    change (σ : Perm (Fin 4)) ^ 3 = 1
    rw [← IsThreeCycle.orderOf hσ]; exact pow_orderOf_eq_one _
  have : f σ ^ 3 = 1 := by rw [← map_pow, h3, map_one]
  have key : ∀ y : C4, y ^ 3 = 1 → y = 1 := by decide
  exact key _ this

/-- `x.tech.do-linear-algebra-over-fp.03.solution` -/
theorem hom_counts :
    -- the answer
    Nat.card (alternatingGroup (Fin 4) →* C4) = 1 ∧
    Nat.card (Perm (Fin 4) →* C4) = 2 ∧
    -- the two homomorphisms from S₄: trivial, and the sign followed by -1 ↦ 2
    (∃ χ : ℤˣ →* C4, χ (-1) = Multiplicative.ofAdd 2 ∧ χ.comp (Perm.sign : Perm (Fin 4) →* ℤˣ) ≠ 1 ∧
      ∀ f : Perm (Fin 4) →* C4, f = 1 ∨ f = χ.comp (Perm.sign : Perm (Fin 4) →* ℤˣ)) ∧
    (∀ (f : Perm (Fin 4) →* C4) (σ : Perm (Fin 4)), f σ ^ 2 = 1) ∧
    -- squares of 3-cycles and of 4-cycles
    (∀ σ : Perm (Fin 4), σ.IsThreeCycle → (σ ^ 2).IsThreeCycle) ∧
    (∀ σ : Perm (Fin 4), σ.cycleType = {4} → (σ ^ 2).cycleType = {2, 2}) ∧
    -- Route A
    (∀ x : alternatingGroup (Fin 4),
      x ∈ commutator (alternatingGroup (Fin 4)) ↔ x = 1 ∨ (x : Perm (Fin 4)).cycleType = {2, 2}) ∧
    Nat.card (alternatingGroup (Fin 4) ⧸ commutator (alternatingGroup (Fin 4))) = 3 ∧
    IsCyclic (alternatingGroup (Fin 4) ⧸ commutator (alternatingGroup (Fin 4))) ∧
    commutator (Perm (Fin 4)) = alternatingGroup (Fin 4) ∧
    (swap 0 1 * swap 0 2 * (swap 0 1)⁻¹ * (swap 0 2)⁻¹ : Perm (Fin 4)) = swap 0 1 * swap 1 2 ∧
    Nat.card (Group.Abelianization (Perm (Fin 4))) = 2 ∧
    -- Route B
    (∀ x : ZMod 4, 2 * x = 0 ↔ x = 0 ∨ x = 2) ∧
    Subgroup.closure {σ : Perm (Fin 4) | σ.IsSwap} = ⊤ ∧
    Subgroup.closure (Set.range fun x : Perm (Fin 4) => x ^ 2) = alternatingGroup (Fin 4) ∧
    (commutator (Perm (Fin 4)) ⊔ Subgroup.closure (Set.range fun x : Perm (Fin 4) => x ^ 2)).index = 2 ∧
    Nat.card (Perm (Fin 4) →* Multiplicative (ZMod 2)) = 2 ∧
    (Finset.univ.filter fun σ : Perm (Fin 4) => σ ^ 3 = 1 ∧ σ ≠ 1).card = 8 ∧
    -- the comparison with other targets
    (Subgroup.closure (Set.range fun x : C4 => x ^ 2)).index = 2 ∧
    Nat.card (C4 →* C4) = 4 ∧
    Subgroup.closure {x : C4 | x ^ 2 = 1} ≠ ⊤ ∧
    Nat.card (Perm (Fin 4) →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 ∧
    -- general facts used
    Subgroup.closure {σ : Perm (Fin 4) | σ.IsThreeCycle} = alternatingGroup (Fin 4) ∧
    (∀ (G A : Type) [Group G] [CommGroup A] (f : G →* A),
      ∃! g : Group.Abelianization G →* A, g.comp Group.Abelianization.of = f) ∧
    (∀ (G A : Type) [Group G] [CommGroup A], (∀ x : A, x ^ 2 = 1) → ∀ f : G →* A,
      commutator G ⊔ Subgroup.closure (Set.range fun x : G => x ^ 2) ≤ f.ker) := by
  have a4 : Nat.card (Fin 4) = 4 := by simp
  have idx : (alternatingGroup (Fin 4)).index = 2 := alternatingGroup.index_eq_two
  have q3 : Nat.card (alternatingGroup (Fin 4) ⧸ commutator (alternatingGroup (Fin 4))) = 3 := by
    rw [← alternatingGroup.kleinFour_eq_commutator a4]
    have := (alternatingGroup.kleinFour (Fin 4)).card_eq_card_quotient_mul_card_subgroup
    rw [alternatingGroup.card_of_card_eq_four a4,
      alternatingGroup.kleinFour_card_of_card_eq_four a4] at this
    exact (by omega : ∀ n, 12 = n * 4 → n = 3) _ this
  have univ : ∀ (G A : Type) [Group G] [CommGroup A] (f : G →* A),
      ∃! g : Group.Abelianization G →* A, g.comp Group.Abelianization.of = f := by
    intro G A _ _ f
    refine ⟨Group.Abelianization.lift f, by ext; simp, fun g hg => ?_⟩
    exact Group.Abelianization.hom_ext _ _ (hg.trans (by ext; simp))
  have kill : ∀ (G A : Type) [Group G] [CommGroup A], (∀ x : A, x ^ 2 = 1) → ∀ f : G →* A,
      commutator G ⊔ Subgroup.closure (Set.range fun x : G => x ^ 2) ≤ f.ker := by
    intro G A _ _ hA f
    refine sup_le (Group.Abelianization.commutator_le_ker f) ?_
    rw [Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
    exact hA _
  have two : ∃ χ : ℤˣ →* C4, χ (-1) = Multiplicative.ofAdd 2 ∧ χ.comp (Perm.sign : Perm (Fin 4) →* ℤˣ) ≠ 1 ∧
      ∀ f : Perm (Fin 4) →* C4, f = 1 ∨ f = χ.comp (Perm.sign : Perm (Fin 4) →* ℤˣ) := by
    have hu : ∀ u : ℤˣ, u = 1 ∨ u = -1 := Int.units_eq_one_or
    have n1 : (-1 : ℤˣ) ≠ 1 := by decide
    have v2 : (Multiplicative.ofAdd (2 : ZMod 4)) * Multiplicative.ofAdd 2 = 1 := by decide
    let χ : ℤˣ →* C4 :=
      { toFun := fun u => if u = 1 then 1 else Multiplicative.ofAdd 2
        map_one' := by simp
        map_mul' := by
          intro a b
          rcases hu a with rfl | rfl <;> rcases hu b with rfl | rfl <;> simp [n1, v2] }
    have hχ : χ (-1) = Multiplicative.ofAdd 2 := by simp [χ, n1]
    have ne : χ.comp (Perm.sign : Perm (Fin 4) →* ℤˣ) ≠ 1 := by
      intro h
      have h1 := DFunLike.congr_fun h (swap (0 : Fin 4) 1)
      rw [MonoidHom.comp_apply, show Perm.sign (swap (0 : Fin 4) 1) = -1 by decide, hχ] at h1
      revert h1
      change ¬ Multiplicative.ofAdd (2 : ZMod 4) = 1
      decide
    refine ⟨χ, hχ, ne, fun f => ?_⟩
    by_contra h
    rw [not_or] at h
    have c2 : Nat.card (Perm (Fin 4) →* C4) = 2 := by
      rw [card_s4_hom, Nat.card_eq_fintype_card]; decide
    obtain ⟨x, y, _, hxy⟩ := Nat.card_eq_two_iff.1 c2
    have mem : ∀ g : Perm (Fin 4) →* C4, g = x ∨ g = y := fun g => by
      have : g ∈ ({x, y} : Set (Perm (Fin 4) →* C4)) := hxy ▸ Set.mem_univ g
      simpa using this
    rcases mem 1 with a | a <;> rcases mem (χ.comp (Perm.sign : Perm (Fin 4) →* ℤˣ)) with b | b <;>
      rcases mem f with c | c
    all_goals first
      | exact h.1 (c.trans a.symm)
      | exact h.2 (c.trans b.symm)
      | exact ne (b.trans a.symm)
  have sq2 : ∀ (f : Perm (Fin 4) →* C4) (σ : Perm (Fin 4)), f σ ^ 2 = 1 := by
    intro f σ
    obtain ⟨χ, hχ, -, h⟩ := two
    rcases h f with rfl | rfl
    · simp
    · rw [MonoidHom.comp_apply, ← map_pow, Int.units_sq, map_one]
  refine ⟨?_, ?_, two, sq2, by unfold IsThreeCycle; decide, by decide, ?_, q3, ?_, comm_s4, by decide, ?_, by decide, closure_isSwap, squares_s4, ?_, ?_,
    by decide, ?_, ?_, ?_, ?_, closure_three_cycles_eq_alternating, univ, kill⟩
  · rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun f g => by rw [hom_a4_c4 f, hom_a4_c4 g]⟩, ⟨1⟩⟩
  · rw [card_s4_hom, Nat.card_eq_fintype_card]; decide
  · intro x
    rw [← alternatingGroup.kleinFour_eq_commutator a4, ← SetLike.mem_coe,
      alternatingGroup.coe_kleinFour_of_card_eq_four a4]
    simp
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact isCyclic_of_prime_card q3
  · change (commutator (Perm (Fin 4))).index = 2
    rw [comm_s4, idx]
  · rw [comm_s4, squares_s4, sup_idem, idx]
  · rw [card_s4_hom, Nat.card_eq_fintype_card]; decide
  · have : Subgroup.closure (Set.range fun x : C4 => x ^ 2) = (powMonoidHom 2 : C4 →* C4).range := by
      rw [show (Set.range fun x : C4 => x ^ 2) = ((powMonoidHom 2 : C4 →* C4).range : Set C4) from rfl,
        Subgroup.closure_eq]
    rw [this, IsCyclic.index_powMonoidHom_range]
    simp
  · have bij : Function.Bijective (fun n : Fin 4 => (powMonoidHom n.val : C4 →* C4)) := by
      constructor
      · intro m n h
        have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 4))
        have key : ∀ m n : Fin 4, (Multiplicative.ofAdd (1 : ZMod 4)) ^ m.val =
            (Multiplicative.ofAdd (1 : ZMod 4)) ^ n.val → m = n := by decide
        exact key m n h1
      · intro f
        let g : C4 := Multiplicative.ofAdd (1 : ZMod 4)
        have hx : ∀ x : C4, x = g ^ x.toAdd.val := by unfold g; decide
        refine ⟨⟨(f g).toAdd.val, ZMod.val_lt _⟩, MonoidHom.ext fun x => ?_⟩
        have comm : ∀ x y : C4, x ^ y.toAdd.val = y ^ x.toAdd.val := by decide
        change x ^ (f g).toAdd.val = f x
        rw [comm x (f g), ← map_pow, ← hx]
    rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_fin]
  · intro h
    have le : Subgroup.closure {x : C4 | x ^ 2 = 1} ≤ (powMonoidHom 2 : C4 →* C4).ker := by
      rw [Subgroup.closure_le]; intro x hx; exact hx
    have := le (h ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 4)))
    revert this
    change ¬ (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = 1
    decide
  · rw [card_s4_hom, Nat.card_eq_fintype_card]; decide

/-! ### Exercise 4 -/

@[ext]
structure Heis where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq, Fintype

instance : Mul Heis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun x => ⟨-x.a, -x.b, x.a * x.b - x.c⟩⟩

instance : Group Heis :=
  Group.ofLeftAxioms (by decide +kernel)
    (fun x => by revert x; decide) (fun x => by revert x; decide)

theorem heis_facts : Nat.card Heis = 27 ∧ (∀ x : Heis, x ≠ 1 → orderOf x = 3) ∧
    ∃ x y : Heis, x * y ≠ y * x := by
  refine ⟨?_, ?_, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, by decide⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · intro x hx
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h3 : ∀ x : Heis, x ^ 3 = 1 := by decide
    exact orderOf_eq_prime (h3 x) hx

/-- `x.tech.do-linear-algebra-over-fp.04.solution` -/
theorem order_three :
    (∀ (G : Type*) [Group G] [Finite G], (∀ x : G, x ≠ 1 → orderOf x = 3) →
      ∃ n : ℕ, Nat.card G = 3 ^ n) ∧
    (Nat.card Heis = 27 ∧ (∀ x : Heis, x ≠ 1 → orderOf x = 3) ∧ ∃ x y : Heis, x * y ≠ y * x) := by
  refine ⟨?_, heis_facts⟩
  intro G _ _ h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 G := by
    intro g
    refine ⟨1, ?_⟩
    by_cases hg : g = 1
    · simp [hg]
    · rw [pow_one, ← h g hg]; exact pow_orderOf_eq_one g
  exact IsPGroup.iff_card.1 hp

/-! ### Exercise 5 -/

abbrev G5 := ZMod 2 × ZMod 6 × ZMod 10 × ZMod 15

def red2 : G5 →+ ZMod 2 × ZMod 2 × ZMod 2 :=
  (AddMonoidHom.fst _ _).prod <|
    (((ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2)).toAddMonoidHom.comp (AddMonoidHom.fst _ _)).comp
      (AddMonoidHom.snd _ _)).prod
    ((((ZMod.castHom (by norm_num : 2 ∣ 10) (ZMod 2)).toAddMonoidHom.comp (AddMonoidHom.fst _ _)).comp
      (AddMonoidHom.snd _ _)).comp (AddMonoidHom.snd _ _))

def red3 : G5 →+ ZMod 3 × ZMod 3 :=
  (((ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)).toAddMonoidHom.comp (AddMonoidHom.fst _ _)).comp
      (AddMonoidHom.snd _ _)).prod
    ((((ZMod.castHom (by norm_num : 3 ∣ 15) (ZMod 3)).toAddMonoidHom.comp (AddMonoidHom.snd _ _)).comp
      (AddMonoidHom.snd _ _)).comp (AddMonoidHom.snd _ _))

def red5 : G5 →+ ZMod 5 × ZMod 5 :=
  ((((ZMod.castHom (by norm_num : 5 ∣ 10) (ZMod 5)).toAddMonoidHom.comp (AddMonoidHom.fst _ _)).comp
      (AddMonoidHom.snd _ _)).comp (AddMonoidHom.snd _ _)).prod
    ((((ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5)).toAddMonoidHom.comp (AddMonoidHom.snd _ _)).comp
      (AddMonoidHom.snd _ _)).comp (AddMonoidHom.snd _ _))

theorem quot2 : Nonempty (G5 ⧸ (nsmulAddMonoidHom 2 : G5 →+ G5).range ≃+ ZMod 2 × ZMod 2 × ZMod 2) := by
  have surj : Function.Surjective red2 := by
    rintro ⟨x, y, z⟩
    have k1 : ∀ y : ZMod 2, ∃ b : ZMod 6, ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) b = y := by decide
    have k2 : ∀ y : ZMod 2, ∃ b : ZMod 10, ZMod.castHom (by norm_num : 2 ∣ 10) (ZMod 2) b = y := by decide
    obtain ⟨b, hb⟩ := k1 y
    obtain ⟨c, hc⟩ := k2 z
    exact ⟨(x, b, c, 0), Prod.ext rfl (Prod.ext hb hc)⟩
  have ker : (nsmulAddMonoidHom 2 : G5 →+ G5).range = red2.ker := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, map_nsmul]
      have : ∀ v : ZMod 2 × ZMod 2 × ZMod 2, 2 • v = 0 := by decide
      exact this _
    · rintro ⟨a, b, c, d⟩ h
      rw [AddMonoidHom.mem_ker] at h
      have ha : a = 0 := congrArg Prod.fst h
      have hb : ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) b = 0 := congrArg (fun p => p.2.1) h
      have hc : ZMod.castHom (by norm_num : 2 ∣ 10) (ZMod 2) c = 0 := congrArg (fun p => p.2.2) h
      have k1 : ∀ b : ZMod 6, ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) b = 0 → ∃ x, 2 • x = b := by decide
      have k2 : ∀ b : ZMod 10, ZMod.castHom (by norm_num : 2 ∣ 10) (ZMod 2) b = 0 → ∃ x, 2 • x = b := by decide
      have k3 : ∀ b : ZMod 15, ∃ x, 2 • x = b := by decide
      obtain ⟨x, hx⟩ := k1 b hb
      obtain ⟨y, hy⟩ := k2 c hc
      obtain ⟨z, hz⟩ := k3 d
      refine ⟨(0, x, y, z), ?_⟩
      rw [ha]
      exact Prod.ext (by simp) (Prod.ext hx (Prod.ext hy hz))
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective red2 surj)⟩

theorem quot3 : Nonempty (G5 ⧸ (nsmulAddMonoidHom 3 : G5 →+ G5).range ≃+ ZMod 3 × ZMod 3) := by
  have surj : Function.Surjective red3 := by
    rintro ⟨x, y⟩
    have k1 : ∀ y : ZMod 3, ∃ b : ZMod 6, ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) b = y := by decide
    have k2 : ∀ y : ZMod 3, ∃ b : ZMod 15, ZMod.castHom (by norm_num : 3 ∣ 15) (ZMod 3) b = y := by decide
    obtain ⟨b, hb⟩ := k1 x
    obtain ⟨d, hd⟩ := k2 y
    exact ⟨(0, b, 0, d), Prod.ext hb hd⟩
  have ker : (nsmulAddMonoidHom 3 : G5 →+ G5).range = red3.ker := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, map_nsmul]
      have : ∀ v : ZMod 3 × ZMod 3, 3 • v = 0 := by decide
      exact this _
    · rintro ⟨a, b, c, d⟩ h
      rw [AddMonoidHom.mem_ker] at h
      have hb : ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) b = 0 := congrArg Prod.fst h
      have hd : ZMod.castHom (by norm_num : 3 ∣ 15) (ZMod 3) d = 0 := congrArg Prod.snd h
      have k1 : ∀ b : ZMod 6, ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) b = 0 → ∃ x, 3 • x = b := by decide
      have k2 : ∀ b : ZMod 15, ZMod.castHom (by norm_num : 3 ∣ 15) (ZMod 3) b = 0 → ∃ x, 3 • x = b := by decide
      have k3 : ∀ b : ZMod 2, ∃ x, 3 • x = b := by decide
      have k4 : ∀ b : ZMod 10, ∃ x, 3 • x = b := by decide
      obtain ⟨w, hw⟩ := k3 a
      obtain ⟨x, hx⟩ := k1 b hb
      obtain ⟨y, hy⟩ := k4 c
      obtain ⟨z, hz⟩ := k2 d hd
      exact ⟨(w, x, y, z), Prod.ext hw (Prod.ext hx (Prod.ext hy hz))⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective red3 surj)⟩

theorem quot5 : Nonempty (G5 ⧸ (nsmulAddMonoidHom 5 : G5 →+ G5).range ≃+ ZMod 5 × ZMod 5) := by
  have surj : Function.Surjective red5 := by
    rintro ⟨x, y⟩
    have k1 : ∀ y : ZMod 5, ∃ b : ZMod 10, ZMod.castHom (by norm_num : 5 ∣ 10) (ZMod 5) b = y := by decide
    have k2 : ∀ y : ZMod 5, ∃ b : ZMod 15, ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5) b = y := by decide
    obtain ⟨c, hc⟩ := k1 x
    obtain ⟨d, hd⟩ := k2 y
    exact ⟨(0, 0, c, d), Prod.ext hc hd⟩
  have ker : (nsmulAddMonoidHom 5 : G5 →+ G5).range = red5.ker := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, map_nsmul]
      have : ∀ v : ZMod 5 × ZMod 5, 5 • v = 0 := by decide
      exact this _
    · rintro ⟨a, b, c, d⟩ h
      rw [AddMonoidHom.mem_ker] at h
      have hc : ZMod.castHom (by norm_num : 5 ∣ 10) (ZMod 5) c = 0 := congrArg Prod.fst h
      have hd : ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5) d = 0 := congrArg Prod.snd h
      have k1 : ∀ b : ZMod 10, ZMod.castHom (by norm_num : 5 ∣ 10) (ZMod 5) b = 0 → ∃ x, 5 • x = b := by decide
      have k2 : ∀ b : ZMod 15, ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5) b = 0 → ∃ x, 5 • x = b := by decide
      have k3 : ∀ b : ZMod 2, ∃ x, 5 • x = b := by decide
      have k4 : ∀ b : ZMod 6, ∃ x, 5 • x = b := by decide
      obtain ⟨w, hw⟩ := k3 a
      obtain ⟨x, hx⟩ := k4 b
      obtain ⟨y, hy⟩ := k1 c hc
      obtain ⟨z, hz⟩ := k2 d hd
      exact ⟨(w, x, y, z), Prod.ext hw (Prod.ext hx (Prod.ext hy hz))⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective red5 surj)⟩

theorem primes5 : Nonempty (G5 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3) × (ZMod 5 × ZMod 5)) ∧
    Nonempty (G5 ≃+ ZMod 30 × ZMod 30 × ZMod 2) := by
  let e6 : ZMod 6 ≃+ ZMod 2 × ZMod 3 := (ZMod.chineseRemainder (m := 2) (n := 3) (by decide)).toAddEquiv
  let e10 : ZMod 10 ≃+ ZMod 2 × ZMod 5 := (ZMod.chineseRemainder (m := 2) (n := 5) (by decide)).toAddEquiv
  let e15 : ZMod 15 ≃+ ZMod 3 × ZMod 5 := (ZMod.chineseRemainder (m := 3) (n := 5) (by decide)).toAddEquiv
  let e30 : ZMod 30 ≃+ ZMod 2 × ZMod 15 := (ZMod.chineseRemainder (m := 2) (n := 15) (by decide)).toAddEquiv
  let f30 : ZMod 30 ≃+ ZMod 2 × ZMod 3 × ZMod 5 := e30.trans ((AddEquiv.refl _).prodCongr e15)
  let s : G5 ≃+ ZMod 2 × (ZMod 2 × ZMod 3) × (ZMod 2 × ZMod 5) × (ZMod 3 × ZMod 5) :=
    (AddEquiv.refl _).prodCongr (e6.prodCongr (e10.prodCongr e15))
  let t : ZMod 2 × (ZMod 2 × ZMod 3) × (ZMod 2 × ZMod 5) × (ZMod 3 × ZMod 5) ≃+
      (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3) × (ZMod 5 × ZMod 5) :=
    { toFun := fun ⟨a, ⟨b, c⟩, ⟨d, e⟩, ⟨f, g⟩⟩ => ⟨⟨a, b, d⟩, ⟨c, f⟩, ⟨e, g⟩⟩
      invFun := fun ⟨⟨a, b, d⟩, ⟨c, f⟩, ⟨e, g⟩⟩ => ⟨a, ⟨b, c⟩, ⟨d, e⟩, ⟨f, g⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let u : (ZMod 2 × ZMod 3 × ZMod 5) × (ZMod 2 × ZMod 3 × ZMod 5) × ZMod 2 ≃+
      (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3) × (ZMod 5 × ZMod 5) :=
    { toFun := fun ⟨⟨a, c, e⟩, ⟨b, f, g⟩, d⟩ => ⟨⟨a, b, d⟩, ⟨c, f⟩, ⟨e, g⟩⟩
      invFun := fun ⟨⟨a, b, d⟩, ⟨c, f⟩, ⟨e, g⟩⟩ => ⟨⟨a, c, e⟩, ⟨b, f, g⟩, d⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let v : ZMod 30 × ZMod 30 × ZMod 2 ≃+
      (ZMod 2 × ZMod 3 × ZMod 5) × (ZMod 2 × ZMod 3 × ZMod 5) × ZMod 2 :=
    f30.prodCongr (f30.prodCongr (AddEquiv.refl _))
  exact ⟨⟨s.trans t⟩, ⟨(s.trans t).trans (v.trans u).symm⟩⟩

theorem lower5 (S : Finset G5) (hS : AddSubgroup.closure (S : Set G5) = ⊤) : 3 ≤ S.card := by
  classical
  have surj : Function.Surjective red2 := by
    obtain ⟨e⟩ := quot2
    have key : ∀ x y z : ZMod 2, ∃ g : G5, red2 g = (x, y, z) := by
      have k1 : ∀ y : ZMod 2, ∃ b : ZMod 6, ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) b = y := by decide
      have k2 : ∀ y : ZMod 2, ∃ b : ZMod 10, ZMod.castHom (by norm_num : 2 ∣ 10) (ZMod 2) b = y := by decide
      intro x y z
      obtain ⟨b, hb⟩ := k1 y
      obtain ⟨c, hc⟩ := k2 z
      exact ⟨(x, b, c, 0), Prod.ext rfl (Prod.ext hb hc)⟩
    rintro ⟨x, y, z⟩
    exact key x y z
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T := S.image red2
  have hT : Submodule.span (ZMod 2) (T : Set (ZMod 2 × ZMod 2 × ZMod 2)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨g, rfl⟩ := surj v
    have hg : g ∈ AddSubgroup.closure (S : Set G5) := by rw [hS]; trivial
    have : red2 g ∈ AddSubgroup.closure (red2 '' (S : Set G5)) := by
      rw [← AddMonoidHom.map_closure]; exact ⟨g, hg, rfl⟩
    have le : AddSubgroup.closure (red2 '' (S : Set G5)) ≤
        (Submodule.span (ZMod 2) (T : Set (ZMod 2 × ZMod 2 × ZMod 2))).toAddSubgroup := by
      rw [AddSubgroup.closure_le]
      intro w hw
      apply Submodule.subset_span
      simpa [T] using hw
    exact le this
  have h1 := finrank_span_finset_le_card (R := ZMod 2) T
  rw [Set.finrank, hT, finrank_top] at h1
  have h3 : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2) = 3 := by
    simp [Module.finrank_prod]
  rw [h3] at h1
  exact h1.trans Finset.card_image_le

theorem upper5 : ∃ S : Finset G5, S.card = 3 ∧ AddSubgroup.closure (S : Set G5) = ⊤ := by
  classical
  obtain ⟨-, ⟨e⟩⟩ := primes5
  let x : G5 := e.symm (1, 0, 0)
  let y : G5 := e.symm (0, 1, 0)
  let z : G5 := e.symm (0, 0, 1)
  have top : AddSubgroup.closure (({x, y, z} : Finset G5) : Set G5) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hg : g = (e g).1.val • x + (e g).2.1.val • y + (e g).2.2.val • z := by
      apply e.injective
      simp only [map_add, map_nsmul, x, y, z, AddEquiv.apply_symm_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    rw [hg]
    refine add_mem (add_mem (nsmul_mem ?_ _) (nsmul_mem ?_ _)) (nsmul_mem ?_ _) <;>
      exact AddSubgroup.subset_closure (by simp)
  refine ⟨{x, y, z}, le_antisymm Finset.card_le_three (lower5 _ top), top⟩

/-- `x.tech.do-linear-algebra-over-fp.05.solution` -/
theorem generators5 :
    ((∃ S : Finset G5, S.card = 3 ∧ AddSubgroup.closure (S : Set G5) = ⊤) ∧
      ∀ S : Finset G5, AddSubgroup.closure (S : Set G5) = ⊤ → 3 ≤ S.card) ∧
    (∀ n : ℕ, n ≠ 0 →
      (nsmulAddMonoidHom 2 : ZMod n →+ ZMod n).range.index = if Even n then 2 else 1) ∧
    Nonempty (G5 ⧸ (nsmulAddMonoidHom 2 : G5 →+ G5).range ≃+ ZMod 2 × ZMod 2 × ZMod 2) ∧
    Nonempty (G5 ⧸ (nsmulAddMonoidHom 3 : G5 →+ G5).range ≃+ ZMod 3 × ZMod 3) ∧
    Nonempty (G5 ⧸ (nsmulAddMonoidHom 5 : G5 →+ G5).range ≃+ ZMod 5 × ZMod 5) ∧
    Nonempty (G5 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3) × (ZMod 5 × ZMod 5)) ∧
    Nonempty (G5 ≃+ ZMod 30 × ZMod 30 × ZMod 2) ∧
    ¬ IsAddCyclic G5 := by
  refine ⟨⟨upper5, lower5⟩, ?_, quot2, quot3, quot5, primes5.1, primes5.2, ?_⟩
  · intro n hn
    have : NeZero n := ⟨hn⟩
    rw [IsAddCyclic.index_nsmulAddMonoidHom_range, Nat.card_zmod]
    split_ifs with h
    · exact Nat.gcd_eq_right (even_iff_two_dvd.1 h)
    · exact Nat.coprime_two_right.2 (Nat.not_even_iff_odd.1 h)
  · rintro ⟨g, hg⟩
    have : AddSubgroup.closure (({g} : Finset G5) : Set G5) = ⊤ := by
      rw [Finset.coe_singleton, ← AddSubgroup.zmultiples_eq_closure, eq_top_iff]
      intro x _
      exact hg x
    have := lower5 _ this
    simp at this

/-! ### Exercise 6 -/

def V (x y : Perm (Fin 4)) : Finset (Perm (Fin 4)) := {1, x, y, x * y}

def four : Finset (Finset (Perm (Fin 4))) :=
  {V (swap 0 1) (swap 2 3), V (swap 0 2) (swap 1 3), V (swap 0 3) (swap 1 2),
    V (swap 0 1 * swap 2 3) (swap 0 2 * swap 1 3)}

theorem four_card : four.card = 4 := by decide

theorem pairs_in_four : ∀ x y : Perm (Fin 4), x ^ 2 = 1 → y ^ 2 = 1 → x ≠ 1 → y ≠ 1 → x ≠ y →
    x * y = y * x → V x y ∈ four := by
  decide +kernel

theorem four_groups : ∀ s ∈ four, s.card = 4 ∧ (1 : Perm (Fin 4)) ∈ s ∧
    (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ (∀ a ∈ s, a * a = 1) := by
  decide +kernel

abbrev K4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

theorem iso_of (H : Subgroup (Perm (Fin 4))) (hc : Nat.card H = 4) (h2 : ∀ a ∈ H, a * a = 1) :
    Nonempty (H ≃* K4) := by
  have : IsKleinFour H :=
    { card_four := hc
      exponent_two := by
        have d : Monoid.exponent H ∣ 2 := by
          rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
          intro g
          rw [pow_two]
          exact Subtype.ext (h2 g g.2)
        rcases (Nat.dvd_prime Nat.prime_two).1 d with h | h
        · have : Subsingleton H := Monoid.exp_eq_one_iff.1 h
          rw [Nat.card_of_subsingleton (1 : H)] at hc
          omega
        · exact h }
  have : IsKleinFour K4 :=
    { card_four := by simp
      exponent_two := by
        rw [Monoid.exponent_prod]
        simp }
  exact IsKleinFour.nonempty_mulEquiv

theorem no_swap : ∀ s ∈ four, (¬ ∃ σ ∈ s, ∃ x y, x ≠ y ∧ σ = swap x y) →
    s = insert 1 (Finset.univ.filter fun σ : Perm (Fin 4) => σ * σ = 1 ∧ Perm.sign σ = 1 ∧ σ ≠ 1) := by
  intro s hs h
  simp only [four, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact absurd ⟨swap 0 1, by simp [V], 0, 1, by decide, rfl⟩ h
  · exact absurd ⟨swap 0 2, by simp [V], 0, 2, by decide, rfl⟩ h
  · exact absurd ⟨swap 0 3, by simp [V], 0, 3, by decide, rfl⟩ h
  · decide +kernel

/-- `x.tech.do-linear-algebra-over-fp.06.solution` -/
theorem klein_in_s4 :
    Nat.card {H : Subgroup (Perm (Fin 4)) // Nonempty (H ≃* K4)} = 4 ∧
    (Finset.univ.filter fun σ : Perm (Fin 4) => σ.IsSwap).card = 6 ∧
    (Finset.univ.filter fun σ : Perm (Fin 4) => σ.cycleType = {2, 2}).card = 3 ∧
    (∀ σ : Perm (Fin 4), orderOf σ = 2 ↔ σ.IsSwap ∨ σ.cycleType = {2, 2}) ∧
    (∀ a b c d : Fin 4, a ≠ b → c ≠ d → swap a b ≠ swap c d →
      (swap a b * swap c d = swap c d * swap a b ↔ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)) ∧
    (∀ a b : Fin 4, a ≠ b → ∀ p : Perm (Fin 4), p.cycleType = {2, 2} →
      (swap a b * p = p * swap a b ↔ p a = b)) ∧
    (∀ p q : Perm (Fin 4), p.cycleType = {2, 2} → q.cycleType = {2, 2} → p * q = q * p) ∧
    (∀ H : Subgroup (Perm (Fin 4)), Nonempty (H ≃* K4) ↔ ∃ s ∈ four, (H : Set (Perm (Fin 4))) = s) ∧
    (four.filter fun s => ∃ σ ∈ s, ∃ x y, x ≠ y ∧ σ = swap x y).card = 3 ∧
    (∀ s ∈ four, (¬ ∃ σ ∈ s, ∃ x y, x ≠ y ∧ σ = swap x y) →
      s = insert 1 (Finset.univ.filter fun σ : Perm (Fin 4) => σ * σ = 1 ∧ Perm.sign σ = 1 ∧ σ ≠ 1)) := by
  have ct : ∀ σ : Perm (Fin 4), σ.cycleType = {2, 2} ↔
      σ * σ = 1 ∧ Perm.sign σ = 1 ∧ σ ≠ 1 := by
    decide +kernel
  have sw : ∀ σ : Perm (Fin 4), σ.IsSwap ↔ ∃ x y, x ≠ y ∧ σ = swap x y := fun σ => Iff.rfl
  have fwd : ∀ H : Subgroup (Perm (Fin 4)), Nonempty (H ≃* K4) →
      ∃ s ∈ four, (H : Set (Perm (Fin 4))) = s := by
    rintro H ⟨e⟩
    have k : ∀ v : K4, v * v = 1 := by decide
    have sq : ∀ h : H, h * h = 1 := fun h => e.injective (by rw [map_mul, map_one, k])
    have kk : ∃ u v : K4, u ≠ 1 ∧ v ≠ 1 ∧ u ≠ v := by decide
    obtain ⟨u, v, hu, hv, huv⟩ := kk
    let x := e.symm u
    let y := e.symm v
    have x1 : (x : Perm (Fin 4)) ≠ 1 := fun h => hu (by
      have : x = 1 := Subtype.ext h
      simpa [x] using congrArg e this)
    have y1 : (y : Perm (Fin 4)) ≠ 1 := fun h => hv (by
      have : y = 1 := Subtype.ext h
      simpa [y] using congrArg e this)
    have xy : (x : Perm (Fin 4)) ≠ y := fun h => huv (by
      simpa [x, y] using congrArg e (Subtype.ext h : x = y))
    have com : x * y = y * x := e.injective (by rw [map_mul, map_mul, mul_comm])
    have m := pairs_in_four x y (by rw [pow_two]; exact congrArg Subtype.val (sq x))
      (by rw [pow_two]; exact congrArg Subtype.val (sq y)) x1 y1 xy (congrArg Subtype.val com)
    refine ⟨_, m, ?_⟩
    have sub : (V x y : Set (Perm (Fin 4))) ⊆ H := by
      intro z hz
      simp only [V, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact H.one_mem
      · exact x.2
      · exact y.2
      · exact H.mul_mem x.2 y.2
    refine (Set.eq_of_subset_of_ncard_le sub ?_ (Set.toFinite _)).symm
    rw [Set.ncard_coe_finset, (four_groups _ m).1, ← Nat.card_coe_set_eq]
    change Nat.card H ≤ 4
    rw [Nat.card_congr e.toEquiv]
    simp
  have bwd : ∀ s ∈ four, ∃ H : Subgroup (Perm (Fin 4)), Nonempty (H ≃* K4) ∧
      (H : Set (Perm (Fin 4))) = s := by
    intro s hs
    obtain ⟨c, o, m, i⟩ := four_groups s hs
    let H : Subgroup (Perm (Fin 4)) :=
      { carrier := s
        one_mem' := o
        mul_mem' := fun ha hb => m _ ha _ hb
        inv_mem' := fun {a} ha => by
          rw [inv_eq_of_mul_eq_one_right (i a ha)]; exact ha }
    refine ⟨H, iso_of H ?_ i, rfl⟩
    change Nat.card (s : Set (Perm (Fin 4))) = 4
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, c]
  have iff : ∀ H : Subgroup (Perm (Fin 4)),
      Nonempty (H ≃* K4) ↔ ∃ s ∈ four, (H : Set (Perm (Fin 4))) = s := by
    intro H
    refine ⟨fwd H, ?_⟩
    rintro ⟨s, hs, e⟩
    obtain ⟨H', hH', e'⟩ := bwd s hs
    rwa [SetLike.coe_injective (e.trans e'.symm)]
  refine ⟨?_, ?_, ?_, ?_, by decide +kernel, ?_, ?_, iff, by decide +kernel, no_swap⟩
  · let S : Set (Subgroup (Perm (Fin 4))) := {H | Nonempty (H ≃* K4)}
    have img : (fun H : Subgroup (Perm (Fin 4)) => (H : Set (Perm (Fin 4)))) '' S =
        (fun s : Finset (Perm (Fin 4)) => (s : Set (Perm (Fin 4)))) '' (four : Set _) := by
      ext t
      constructor
      · rintro ⟨H, hH, rfl⟩
        obtain ⟨s, hs, e⟩ := fwd H hH
        exact ⟨s, hs, e.symm⟩
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨H, hH, e⟩ := bwd s hs
        exact ⟨H, hH, e⟩
    change Nat.card S = 4
    rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective S SetLike.coe_injective, img,
      Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, four_card]
  · have : (Finset.univ.filter fun σ : Perm (Fin 4) => σ.IsSwap) =
        Finset.univ.filter fun σ : Perm (Fin 4) => ∃ x y, x ≠ y ∧ σ = swap x y :=
      Finset.filter_congr fun σ _ => sw σ
    rw [this]; decide
  · rw [Finset.filter_congr fun σ _ => ct σ]; decide
  · intro σ
    rw [sw, ct, orderOf_eq_prime_iff]
    revert σ; decide +kernel
  · intro a b hab p hp
    rw [ct] at hp
    revert hp hab p b a
    decide +kernel
  · intro p q hp hq
    rw [ct] at hp hq
    revert hq hp q p
    decide +kernel

/-! ### Free groups: the largest elementary abelian 2-quotient -/

abbrev C2 := Multiplicative (ZMod 2)

def sq (G : Type*) [Group G] : Set G := Set.range fun x : G => x ^ 2

def N (G : Type*) [Group G] : Subgroup G := commutator G ⊔ Subgroup.closure (sq G)

instance (G : Type*) [Group G] : (N G).Normal := by
  have : (Subgroup.closure (sq G)).Normal := by
    constructor
    intro n hn g
    have : Subgroup.closure (sq G) ≤ (Subgroup.closure (sq G)).comap (MulAut.conj g).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      refine Subgroup.subset_closure ⟨g * x * g⁻¹, ?_⟩
      simp [conj_pow]
    exact this hn
  unfold N
  infer_instance

/-- exponent-sum parity -/
def par (n : ℕ) : FreeGroup (Fin n) →* (Fin n → C2) :=
  FreeGroup.lift fun i => Pi.mulSingle i (Multiplicative.ofAdd 1)

theorem c2_sq (x : C2) : x ^ 2 = 1 := by revert x; decide

theorem prod_single (n : ℕ) (v : Fin n → C2) :
    v = ∏ i, (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2)) : Fin n → C2) ^ (v i).toAdd.val := by
  conv_lhs => rw [← Finset.univ_prod_mulSingle v]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Pi.mulSingle_pow]
  congr 1
  have : ∀ x : C2, x = Multiplicative.ofAdd (1 : ZMod 2) ^ x.toAdd.val := by decide
  exact this _

theorem par_surj (n : ℕ) : Function.Surjective (par n) := by
  intro v
  refine MonoidHom.mem_range.1 ?_
  rw [prod_single n v]
  refine prod_mem fun i _ => pow_mem ?_ _
  exact ⟨FreeGroup.of i, by simp [par]⟩

theorem ker_par (n : ℕ) : (par n).ker = N (FreeGroup (Fin n)) := by
  apply le_antisymm
  · intro w hw
    let Q := FreeGroup (Fin n) ⧸ N (FreeGroup (Fin n))
    let π : FreeGroup (Fin n) →* Q := QuotientGroup.mk' _
    have q2 : ∀ q : Q, q ^ 2 = 1 := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (N (FreeGroup (Fin n))) q
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).2
        (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨g, rfl⟩))
    have inv : ∀ a : Q, a⁻¹ = a := fun a => inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact q2 a)
    have comm : ∀ a b : Q, a * b = b * a := by
      intro a b
      rw [← inv (a * b), mul_inv_rev, inv, inv]
    let _ : CommGroup Q := { (inferInstance : Group Q) with mul_comm := comm }
    let f : Fin n → C2 →* Q := fun i =>
      { toFun := fun x => π (FreeGroup.of i) ^ x.toAdd.val
        map_one' := by simp
        map_mul' := by
          intro a b
          rw [← pow_add, toAdd_mul, ZMod.val_add]
          exact (pow_eq_pow_mod _ (q2 _)).symm }
    let F : (Fin n → C2) →* Q := ∏ i, (f i).comp (Pi.evalMonoidHom (fun _ => C2) i)
    have hF : F.comp (par n) = π := by
      refine FreeGroup.ext_hom _ _ fun j => ?_
      have : par n (FreeGroup.of j) = Pi.mulSingle j (Multiplicative.ofAdd 1) := by simp [par]
      rw [MonoidHom.comp_apply, this]
      simp only [F, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
      rw [Finset.prod_eq_single j]
      · rw [Pi.mulSingle_eq_same]
        change π (FreeGroup.of j) ^ 1 = _
        rw [pow_one]
      · intro i _ hij
        rw [Pi.mulSingle_eq_of_ne hij, map_one]
      · simp
    have : π w = 1 := by
      rw [← hF, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hw, map_one]
    exact (QuotientGroup.eq_one_iff _).1 this
  · refine sup_le (Group.Abelianization.commutator_le_ker _) ?_
    rw [Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
    funext i
    exact c2_sq _

theorem quotient_free (n : ℕ) : Nonempty (FreeGroup (Fin n) ⧸ N (FreeGroup (Fin n)) ≃* (Fin n → C2)) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq (ker_par n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (par_surj n))⟩

/-! ### Exercise 7 -/

def a : FreeGroup (Fin 3) := FreeGroup.of 0
def b : FreeGroup (Fin 3) := FreeGroup.of 1
def c : FreeGroup (Fin 3) := FreeGroup.of 2

def H7 : Subgroup (FreeGroup (Fin 3)) := Subgroup.closure {a * b, b * c, c * a}

def tot : FreeGroup (Fin 3) →* C2 := FreeGroup.lift fun _ => Multiplicative.ofAdd 1

theorem H7_ne_top : H7 ≠ ⊤ := by
  intro h
  have le : H7 ≤ tot.ker := by
    rw [H7, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl) <;>
      · rw [SetLike.mem_coe, MonoidHom.mem_ker]
        simp only [a, b, c, map_mul, tot, FreeGroup.lift_apply_of]
        decide
  have := le (h ▸ Subgroup.mem_top a)
  simp only [MonoidHom.mem_ker, a, tot, FreeGroup.lift_apply_of] at this
  revert this; decide

theorem images_two : par 3 (a * b) * par 3 (b * c) * par 3 (c * a) = 1 ∧
    par 3 a = (Pi.mulSingle 0 (Multiplicative.ofAdd 1) : Fin 3 → C2) ∧
    par 3 b = (Pi.mulSingle 1 (Multiplicative.ofAdd 1) : Fin 3 → C2) ∧
    par 3 c = (Pi.mulSingle 2 (Multiplicative.ofAdd 1) : Fin 3 → C2) := by
  have ha : par 3 a = (Pi.mulSingle 0 (Multiplicative.ofAdd 1) : Fin 3 → C2) := by simp [par, a]
  have hb : par 3 b = (Pi.mulSingle 1 (Multiplicative.ofAdd 1) : Fin 3 → C2) := by simp [par, b]
  have hc : par 3 c = (Pi.mulSingle 2 (Multiplicative.ofAdd 1) : Fin 3 → C2) := by simp [par, c]
  refine ⟨?_, ha, hb, hc⟩
  rw [map_mul, map_mul, map_mul, ha, hb, hc]
  decide

theorem image_small : Nat.card (H7.map (par 3)) ≤ 4 := by
  have le : H7.map (par 3) ≤ Subgroup.closure {par 3 (a * b), par 3 (b * c)} := by
    rw [H7, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨x, (rfl | rfl | rfl), rfl⟩
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · have e : par 3 (c * a) = par 3 (a * b) * par 3 (b * c) := by
        have ⟨_, ha, hb, hc⟩ := images_two
        rw [map_mul, map_mul, map_mul, ha, hb, hc]
        decide
      rw [e]
      exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have le2 : Subgroup.closure {par 3 (a * b), par 3 (b * c)} ≤
      (Pi.evalMonoidHom (fun _ : Fin 3 => C2) 0 * Pi.evalMonoidHom (fun _ : Fin 3 => C2) 1 *
        Pi.evalMonoidHom (fun _ : Fin 3 => C2) 2).ker := by
    rw [Subgroup.closure_le]
    have ⟨_, ha, hb, hc⟩ := images_two
    rintro x (rfl | rfl) <;>
      · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul (par 3)]
        simp only [ha, hb, hc]
        decide
  refine (Subgroup.card_le_of_le (le.trans le2)).trans ?_
  rw [Nat.card_eq_fintype_card]
  decide

/-- The images of the three words in `(ZMod p)³`, or `ℤ³`. -/
def mat (R : Type*) [CommRing R] : (Fin 3 → R) →+ (Fin 3 → R) where
  toFun v := ![v 0 + v 2, v 0 + v 1, v 1 + v 2]
  map_zero' := by
    funext i; fin_cases i <;> simp
  map_add' x y := by
    funext i; fin_cases i <;> simp <;> ring

theorem mat_basis (R : Type*) [CommRing R] :
    mat R (Pi.single 0 1) = ![1, 1, 0] ∧ mat R (Pi.single 1 1) = ![0, 1, 1] ∧
    mat R (Pi.single 2 1) = ![1, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [mat]

theorem mod3 : Function.Surjective (mat (ZMod 3)) := by
  unfold mat
  change ∀ w : Fin 3 → ZMod 3, ∃ v : Fin 3 → ZMod 3, ![v 0 + v 2, v 0 + v 1, v 1 + v 2] = w
  decide +kernel

def parZ : (Fin 3 → ℤ) →+ ZMod 2 where
  toFun v := ((v 0 + v 1 + v 2 : ℤ) : ZMod 2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, Int.cast_add]; ring

theorem index_two : (mat ℤ).range.index = 2 := by
  have e : (mat ℤ).range = parZ.ker := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [AddMonoidHom.mem_ker]
      change (((v 0 + v 2) + (v 0 + v 1) + (v 1 + v 2) : ℤ) : ZMod 2) = 0
      rw [show (v 0 + v 2) + (v 0 + v 1) + (v 1 + v 2) = 2 * (v 0 + v 1 + v 2) by ring,
        Int.cast_mul]
      rw [show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
    · intro w hw
      rw [AddMonoidHom.mem_ker] at hw
      change (((w 0 + w 1 + w 2 : ℤ)) : ZMod 2) = 0 at hw
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hw
      refine ⟨![k - w 2, k - w 0, k - w 1], ?_⟩
      funext i
      push_cast at hk
      fin_cases i <;> simp [mat] <;> omega
  have surj : Function.Surjective parZ := by
    intro z
    refine ⟨Pi.single 0 (z.val : ℤ), ?_⟩
    change ((_ : ℤ) : ZMod 2) = z
    simp
  rw [e, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 surj, AddSubgroup.card_top,
    Nat.card_zmod]

theorem H7_index : H7.index = 0 := by
  by_contra h
  have : H7.FiniteIndex := ⟨h⟩
  obtain ⟨α, ⟨bas⟩, hfin, -⟩ :=
    (Arche.Lessons.Astra.FreeSchreierIndexFormula1.Index.generators (X := Fin 3)
      (FreeGroupBasis.ofFreeGroup (Fin 3)) H7).1
  obtain ⟨_, hcard⟩ := hfin inferInstance
  rw [Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at hcard
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : H7 →* Multiplicative (α → ZMod 2) :=
    bas.lift fun i => Multiplicative.ofAdd (Pi.single i 1)
  let g : Set H7 := Subtype.val ⁻¹' {a * b, b * c, c * a}
  have gtop : Subgroup.closure g = ⊤ := Subgroup.closure_closure_coe_preimage
  let T : Finset (α → ZMod 2) :=
    { (f ⟨a * b, Subgroup.subset_closure (by simp)⟩).toAdd,
      (f ⟨b * c, Subgroup.subset_closure (by simp)⟩).toAdd,
      (f ⟨c * a, Subgroup.subset_closure (by simp)⟩).toAdd }
  have le : Subgroup.closure g ≤
      (AddSubgroup.toSubgroup (Submodule.span (ZMod 2) (T : Set (α → ZMod 2))).toAddSubgroup).comap f := by
    rw [Subgroup.closure_le]
    rintro ⟨x, hx⟩ hg
    apply Submodule.subset_span
    rcases hg with rfl | rfl | rfl <;> simp [T]
  have hT : Submodule.span (ZMod 2) (T : Set (α → ZMod 2)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun (ZMod 2) α).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have := le (gtop ▸ Subgroup.mem_top (bas (i)))
    rw [Pi.basisFun_apply]
    have e : f (bas i) = Multiplicative.ofAdd (Pi.single i 1) := by
      simp [f, FreeGroupBasis.lift_apply_apply]
    rw [Subgroup.mem_comap, e] at this
    exact this
  have h1 := finrank_span_finset_le_card (R := ZMod 2) T
  rw [Set.finrank, hT, finrank_top, Module.finrank_pi] at h1
  have h2 : T.card ≤ 3 := Finset.card_le_three
  rw [Nat.card_eq_fintype_card] at hcard
  have : H7.index = 1 := by
    have := Nat.pos_of_ne_zero h
    omega
  exact H7_ne_top (Subgroup.index_eq_one.1 this)

/-- `x.tech.do-linear-algebra-over-fp.07.solution` -/
theorem not_generate :
    Subgroup.closure ({a * b, b * c, c * a} : Set (FreeGroup (Fin 3))) ≠ ⊤ ∧
    Nonempty (FreeGroup (Fin 3) ⧸ N (FreeGroup (Fin 3)) ≃* (Fin 3 → C2)) ∧
    (par 3 (a * b) * par 3 (b * c) * par 3 (c * a) = 1 ∧ Nat.card (H7.map (par 3)) ≤ 4) ∧
    Function.Surjective (mat (ZMod 3)) ∧
    (mat ℤ).range.index = 2 ∧
    (Subgroup.closure ({a * b, b * c, c * a} : Set (FreeGroup (Fin 3)))).index = 0 ∧
    Matrix.det !![(1 : ℤ), 1, 0; 0, 1, 1; 1, 0, 1] = 2 ∧
    IsFreeGroup H7 ∧
    (∀ K : Subgroup (FreeGroup (Fin 3)), K.FiniteIndex →
      ∃ α : Type, Nonempty (FreeGroupBasis α K) ∧ Finite α ∧ Nat.card α = 2 * K.index + 1) := by
  refine ⟨H7_ne_top, quotient_free 3, ⟨images_two.1, image_small⟩, mod3, index_two, H7_index,
    by simp [Matrix.det_fin_three], inferInstance, fun K _ => ?_⟩
  obtain ⟨α, hb, hfin, -⟩ :=
    (Arche.Lessons.Astra.FreeSchreierIndexFormula1.Index.generators (X := Fin 3)
      (FreeGroupBasis.ofFreeGroup (Fin 3)) K).1
  obtain ⟨h1, h2⟩ := hfin inferInstance
  rw [Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at h2
  exact ⟨α, hb, h1, by omega⟩

/-! ### Exercise 8 -/

abbrev F2 := FreeGroup (Fin 2)
abbrev F3 := FreeGroup (Fin 3)

def ψ : F3 →* F2 :=
  FreeGroup.lift ![FreeGroup.of 1, FreeGroup.of 0 ^ 2,
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹]

def p : F2 →* C2 := FreeGroup.lift ![Multiplicative.ofAdd 1, 1]

def swapAct : C2 →* MulAut (F3 × F3) where
  toFun s := if s = 1 then 1 else MulEquiv.prodComm
  map_one' := by simp
  map_mul' := by
    intro s t
    have h : ∀ s : C2, s = 1 ∨ s = Multiplicative.ofAdd 1 := by decide
    have n : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    have m : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
    rcases h s with rfl | rfl <;> rcases h t with rfl | rfl
    · simp
    · simp [n]
    · simp [n]
    · rw [m, ite_eq_left rfl, ite_eq_right n]
      exact MulEquiv.ext fun _ => rfl

abbrev W := (F3 × F3) ⋊[swapAct] C2

def Φ : F2 →* W :=
  FreeGroup.lift ![⟨(1, FreeGroup.of 1), Multiplicative.ofAdd 1⟩, ⟨(FreeGroup.of 0, FreeGroup.of 2), 1⟩]

theorem swapAct_t (x : F3 × F3) : swapAct (Multiplicative.ofAdd 1) x = (x.2, x.1) := by
  have n : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  change (if _ then _ else _ : MulAut (F3 × F3)) x = _
  rw [ite_eq_right n]
  rfl

theorem Φψ : ∀ w, (Φ (ψ w)).right = 1 ∧ (Φ (ψ w)).left.1 = w := by
  have m : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  have gen : ∀ i : Fin 3, (Φ (ψ (FreeGroup.of i))).right = 1 ∧
      (Φ (ψ (FreeGroup.of i))).left.1 = FreeGroup.of i := by
    intro i
    fin_cases i
    · simp [ψ, Φ]
    · simp [ψ, Φ, pow_two, SemidirectProduct.mul_left, SemidirectProduct.mul_right, swapAct_t, m]
    · have m' : ∀ z : C2, z * 1 * z⁻¹ = 1 := by intro z; simp
      simp [ψ, Φ, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.inv_left, SemidirectProduct.inv_right, swapAct_t]
  intro w
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => exact gen i
  | inv_of i ih =>
    change (Φ (ψ (FreeGroup.of i)⁻¹)).right = 1 ∧ (Φ (ψ (FreeGroup.of i)⁻¹)).left.1 = (FreeGroup.of i)⁻¹
    rw [map_inv, map_inv, SemidirectProduct.inv_right, SemidirectProduct.inv_left, ih.1]
    simp [ih.2]
  | mul x y hx hy =>
    rw [map_mul, map_mul, SemidirectProduct.mul_right, SemidirectProduct.mul_left, hx.1, hy.1]
    simp [hx.2, hy.2]

theorem ψ_inj : Function.Injective ψ := by
  intro x y h
  rw [← (Φψ x).2, ← (Φψ y).2, h]

theorem range_ψ : ψ.range = p.ker := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    have : p.comp ψ = 1 := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      have k : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
      fin_cases i <;> simp [p, ψ, k]
    exact DFunLike.congr_fun this w
  · intro w hw
    let A : F2 := FreeGroup.of 0
    let B : F2 := FreeGroup.of 1
    have hb : B ∈ ψ.range := ⟨FreeGroup.of 0, by simp [ψ, B]⟩
    have ha2 : A ^ 2 ∈ ψ.range := ⟨FreeGroup.of 1, by simp [ψ, A]⟩
    have hc : A * B * A⁻¹ ∈ ψ.range := ⟨FreeGroup.of 2, by simp [ψ, A, B]⟩
    let S : F2 → Prop := fun w => w ∈ ψ.range ∨ w * A⁻¹ ∈ ψ.range
    have stepA : ∀ w, S w → S (w * A) := by
      rintro w (h | h)
      · exact Or.inr (by simpa using h)
      · left
        have := mul_mem h ha2
        rwa [show w * A⁻¹ * A ^ 2 = w * A by group] at this
    have stepA' : ∀ w, S w → S (w * A⁻¹) := by
      rintro w (h | h)
      · right
        have := mul_mem h (inv_mem ha2)
        rwa [show w * (A ^ 2)⁻¹ = w * A⁻¹ * A⁻¹ by group] at this
      · exact Or.inl h
    have stepB : ∀ (C : F2), C ∈ ψ.range → A * C * A⁻¹ ∈ ψ.range → ∀ w, S w → S (w * C) := by
      intro C h1 h2 w h
      rcases h with h | h
      · exact Or.inl (mul_mem h h1)
      · right
        have := mul_mem h h2
        rwa [show w * A⁻¹ * (A * C * A⁻¹) = w * C * A⁻¹ by group] at this
    have all : ∀ v w, S w → S (w * v) := by
      intro v
      induction v using FreeGroup.induction_on with
      | one => intro w h; simpa using h
      | of i =>
        intro w h
        fin_cases i
        · exact stepA w h
        · exact stepB B hb hc w h
      | inv_of i _ =>
        intro w h
        fin_cases i
        · exact stepA' w h
        · refine stepB B⁻¹ (inv_mem hb) ?_ w h
          have := inv_mem hc
          rwa [show (A * B * A⁻¹)⁻¹ = A * B⁻¹ * A⁻¹ by group] at this
      | mul x y hx hy =>
        intro w h
        rw [← mul_assoc]
        exact hy _ (hx _ h)
    have := all w 1 (Or.inl (one_mem _))
    rw [one_mul] at this
    rcases this with h | h
    · exact h
    · exfalso
      have le : ∀ z ∈ ψ.range, p z = 1 := by
        rintro _ ⟨u, rfl⟩
        have : p.comp ψ = 1 := by
          refine FreeGroup.ext_hom _ _ fun i => ?_
          have k : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
          fin_cases i <;> simp [p, ψ, k]
        exact DFunLike.congr_fun this u
      have h1 := le _ h
      rw [map_mul, map_inv, MonoidHom.mem_ker.1 hw, one_mul, inv_eq_one] at h1
      simp only [A, p, FreeGroup.lift_apply_of] at h1
      revert h1; decide

/-- `x.tech.do-linear-algebra-over-fp.08.solution` -/
theorem free_three_in_free_two :
    (∃ K : Subgroup (FreeGroup (Fin 2)), Nonempty (FreeGroup (Fin 3) ≃* K)) ∧
    (∃ (K : Subgroup F2) (e : F3 ≃* K), K = p.ker ∧ K.index = 2 ∧
      (e (FreeGroup.of 0) : F2) = FreeGroup.of 1 ∧
      (e (FreeGroup.of 1) : F2) = FreeGroup.of 0 ^ 2 ∧
      (e (FreeGroup.of 2) : F2) = FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ ∧
      Nonempty (K ⧸ N K ≃* (Fin 3 → C2)) ∧
      Nonempty (F2 ⧸ N F2 ≃* (Fin 2 → C2)) ∧
      (N K).map K.subtype < K ⊓ N F2) := by
  let e : F3 ≃* ψ.range := MonoidHom.ofInjective ψ_inj
  refine ⟨⟨_, ⟨e⟩⟩, ψ.range, e, range_ψ, ?_, ?_, ?_, ?_, ?_, quotient_free 2, ?_⟩
  · have surj : Function.Surjective p := by
      intro z
      have h : ∀ s : C2, s = 1 ∨ s = Multiplicative.ofAdd 1 := by decide
      rcases h z with rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact ⟨FreeGroup.of 0, by simp [p]⟩
    rw [range_ψ, Subgroup.index_ker, MonoidHom.range_eq_top.2 surj, Subgroup.card_top]
    simp
  · change ψ (FreeGroup.of 0) = _
    simp [ψ]
  · change ψ (FreeGroup.of 1) = _
    simp [ψ]
  · change ψ (FreeGroup.of 2) = _
    simp [ψ]
  · have mapN : (N F3).map e.toMonoidHom = N ψ.range := by
      have s : Function.Surjective e.toMonoidHom := e.surjective
      have c : (commutator F3).map e.toMonoidHom = commutator ψ.range := by
        rw [commutator_def, commutator_def, Subgroup.map_commutator,
          Subgroup.map_top_of_surjective _ s]
      have q : e.toMonoidHom '' sq F3 = sq ψ.range := by
        ext z
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨e x, (map_pow e.toMonoidHom x 2).symm⟩
        · rintro ⟨y, rfl⟩
          obtain ⟨x, rfl⟩ := e.surjective y
          exact ⟨x ^ 2, ⟨x, rfl⟩, map_pow e.toMonoidHom x 2⟩
      unfold N
      rw [Subgroup.map_sup, MonoidHom.map_closure, c, q]
    obtain ⟨f⟩ := quotient_free 3
    exact ⟨(QuotientGroup.congr (N F3) (N ψ.range) e mapN).symm.trans f⟩
  · have le : (N ψ.range).map ψ.range.subtype ≤ N F2 := by
      unfold N
      rw [Subgroup.map_sup, MonoidHom.map_closure]
      refine sup_le_sup ?_ (Subgroup.closure_mono ?_)
      · rw [commutator_def, commutator_def, Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
      · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨(x : F2), rfl⟩
    refine lt_of_le_of_ne (le_inf (Subgroup.map_subtype_le _) le) fun h => ?_
    have mem : (FreeGroup.of 0 : F2) ^ 2 ∈ ψ.range ⊓ N F2 :=
      ⟨⟨FreeGroup.of 1, by simp [ψ]⟩, Subgroup.mem_sup_right (Subgroup.subset_closure ⟨_, rfl⟩)⟩
    rw [← h] at mem
    obtain ⟨z, hz, ez⟩ := mem
    have hz' : z = e (FreeGroup.of 1) := by
      apply Subtype.ext
      change (z : F2) = ψ (FreeGroup.of 1)
      rw [show (z : F2) = FreeGroup.of 0 ^ 2 from ez]
      simp [ψ]
    let g : ψ.range →* (Fin 3 → C2) := (par 3).comp e.symm.toMonoidHom
    have le' : N ψ.range ≤ g.ker := by
      refine sup_le (Group.Abelianization.commutator_le_ker _) ?_
      rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
      funext i
      exact c2_sq _
    have h1 := le' hz
    rw [hz', MonoidHom.mem_ker] at h1
    have h2 : g (e (FreeGroup.of 1)) = (Pi.mulSingle 1 (Multiplicative.ofAdd 1) : Fin 3 → C2) := by
      change par 3 (e.symm (e _)) = _
      rw [e.symm_apply_apply]
      simp [par]
    rw [h2] at h1
    have h3 := congrFun h1 1
    rw [Pi.mulSingle_eq_same] at h3
    revert h3; decide

end Arche.Lessons.Sol.L8.B71
