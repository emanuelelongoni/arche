import Mathlib

/-!
Certificates for eight witnesses of false claims about permutations.
-/

namespace Arche.Lessons.Sol.L3.B24

open Equiv Equiv.Perm MulAction

/-- `grp.permutations.false-power-of-a-cycle-is-a-cycle.witness`. -/
theorem powerOfCycle :
    ((c[(0 : Fin 4), 1, 2, 3]).IsCycle ∧
      (c[(0 : Fin 4), 1, 2, 3]) ^ 2 = swap 0 2 * swap 1 3 ∧
      Perm.Disjoint (swap (0 : Fin 4) 2) (swap 1 3) ∧
      (swap (0 : Fin 4) 2).IsSwap ∧ (swap (1 : Fin 4) 3).IsSwap ∧
      ¬ ((c[(0 : Fin 4), 1, 2, 3]) ^ 2).IsCycle ∧ (c[(0 : Fin 4), 1, 2, 3]) ^ 2 ≠ 1) ∧
    (¬ ∀ (n : ℕ) (c : Perm (Fin n)), c.IsCycle → ∀ m : ℕ, (c ^ m).IsCycle ∨ c ^ m = 1) ∧
    (∀ (n : ℕ) (c : Perm (Fin n)), c.IsCycle → ∀ m : ℕ,
      ((c ^ m).IsCycle ↔ Nat.Coprime m c.supportFinset.card) ∧
      (c ^ m = 1 ↔ c.supportFinset.card ∣ m)) ∧
    (∀ (n : ℕ) (c : Perm (Fin n)), c.IsCycle → c.supportFinset.card.Prime → ∀ m : ℕ,
      (c ^ m).IsCycle ∨ c ^ m = 1) := by
  have key : ∀ (n : ℕ) (c : Perm (Fin n)), c.IsCycle → ∀ m : ℕ,
      ((c ^ m).IsCycle ↔ Nat.Coprime m c.supportFinset.card) ∧
      (c ^ m = 1 ↔ c.supportFinset.card ∣ m) := by
    intro n c hc m
    rw [← hc.orderOf]
    exact ⟨hc.pow_iff, orderOf_dvd_iff_pow_eq_one.symm⟩
  have h1 : (c[(0 : Fin 4), 1, 2, 3]).IsCycle :=
    List.isCycle_formPerm (l := [(0 : Fin 4), 1, 2, 3]) (by decide) (by decide)
  have h2 : (c[(0 : Fin 4), 1, 2, 3]) ^ 2 = swap 0 2 * swap 1 3 := by decide
  have h3 : ¬ ((c[(0 : Fin 4), 1, 2, 3]) ^ 2).IsCycle := by
    rw [(key 4 _ h1 2).1]
    have : (c[(0 : Fin 4), 1, 2, 3]).supportFinset.card = 4 := by decide
    rw [this]
    decide
  have h4 : (c[(0 : Fin 4), 1, 2, 3]) ^ 2 ≠ 1 := by decide
  refine ⟨⟨h1, h2, ?_, ⟨0, 2, by decide, rfl⟩, ⟨1, 3, by decide, rfl⟩, h3, h4⟩, ?_, key, ?_⟩
  · unfold Perm.Disjoint; decide
  · intro h
    rcases h 4 _ h1 2 with h | h
    · exact h3 h
    · exact h4 h
  · intro n c hc hp m
    rcases Nat.coprime_or_dvd_of_prime hp m with h | h
    · exact Or.inl ((key n c hc m).1.2 h.symm)
    · exact Or.inr ((key n c hc m).2.2 h)

/-- `grp.permutations.false-primitive-is-2-transitive.witness`. -/
theorem primitiveNotTwoTransitive :
    (IsPretransitive (Multiplicative (ZMod 3)) (ZMod 3) ∧
      FaithfulSMul (Multiplicative (ZMod 3)) (ZMod 3) ∧
      (Nat.card (ZMod 3)).Prime ∧
      (∀ B : Set (ZMod 3), IsBlock (Multiplicative (ZMod 3)) B → B.Nonempty →
        B.ncard = 1 ∨ B.ncard = 3) ∧
      IsPreprimitive (Multiplicative (ZMod 3)) (ZMod 3) ∧
      Nat.card (Multiplicative (ZMod 3)) = 3 ∧
      Nat.card {p : ZMod 3 × ZMod 3 // p.1 ≠ p.2} = 6 ∧
      ¬ (∀ a b c d : ZMod 3, a ≠ b → c ≠ d →
          ∃ g : Multiplicative (ZMod 3), g • a = c ∧ g • b = d) ∧
      ¬ IsMultiplyPretransitive (Multiplicative (ZMod 3)) (ZMod 3) 2) ∧
    ¬ (∀ (G X : Type) [Group G] [MulAction G X] [FaithfulSMul G X] [IsPreprimitive G X],
        IsMultiplyPretransitive G X 2) := by
  have htr : IsPretransitive (Multiplicative (ZMod 3)) (ZMod 3) :=
    ⟨fun x y => ⟨Multiplicative.ofAdd (y - x), by
      change (y - x) + x = y
      ring⟩⟩
  have hf : FaithfulSMul (Multiplicative (ZMod 3)) (ZMod 3) := by
    refine ⟨fun {a b} h => ?_⟩
    have h0 : a.toAdd + 0 = b.toAdd + 0 := h 0
    simpa using h0
  have hp : (Nat.card (ZMod 3)).Prime := by
    rw [Nat.card_zmod]; norm_num
  have hprim : IsPreprimitive (Multiplicative (ZMod 3)) (ZMod 3) :=
    IsPreprimitive.of_prime_card hp
  have hblock : ∀ B : Set (ZMod 3), IsBlock (Multiplicative (ZMod 3)) B → B.Nonempty →
      B.ncard = 1 ∨ B.ncard = 3 := by
    intro B hB hne
    have h := hB.ncard_dvd_card hne
    rw [Nat.card_zmod] at h
    exact (Nat.dvd_prime (by norm_num)).1 h
  have hnot : ¬ (∀ a b c d : ZMod 3, a ≠ b → c ≠ d →
      ∃ g : Multiplicative (ZMod 3), g • a = c ∧ g • b = d) := by
    intro h
    obtain ⟨g, h1, h2⟩ := h 0 1 1 0 (by decide) (by decide)
    have key : ∀ t : ZMod 3, t + 0 = 1 → t + 1 = 0 → False := by decide
    exact key g.toAdd h1 h2
  have h2t : ¬ IsMultiplyPretransitive (Multiplicative (ZMod 3)) (ZMod 3) 2 := by
    intro h
    rw [is_two_pretransitive_iff] at h
    exact hnot (fun a b c d hab hcd => h hab hcd)
  refine ⟨⟨htr, hf, hp, hblock, hprim, by simp, ?_, hnot, h2t⟩, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · intro h
    exact h2t (h (Multiplicative (ZMod 3)) (ZMod 3))

/-- `grp.permutations.false-product-of-cycles-is-its-decomposition.witness`. -/
theorem productOfCycles :
    (swap (0 : Fin 3) 1 * swap 0 2 = c[0, 2, 1] ∧
      (swap (0 : Fin 3) 1 * swap 0 2 : Perm (Fin 3)) 0 = 2 ∧
      (swap (0 : Fin 3) 1 * swap 0 2 : Perm (Fin 3)) 2 = 1 ∧
      (swap (0 : Fin 3) 1 * swap 0 2 : Perm (Fin 3)) 1 = 0 ∧
      (swap (0 : Fin 3) 1 * swap 0 2).IsThreeCycle ∧
      c[(0 : Fin 3), 1, 2] = swap 0 2 * swap 0 1 ∧
      c[(0 : Fin 3), 1, 2] = swap 0 1 * swap 1 2 ∧
      (c[(0 : Fin 3), 1, 2]).IsThreeCycle ∧
      (swap (0 : Fin 3) 2, swap (0 : Fin 3) 1) ≠ (swap 0 1, swap 1 2)) ∧
    (¬ ∀ (n : ℕ) (l : List (Perm (Fin n))), (∀ c ∈ l, c.IsCycle) →
      l.prod.cycleType = (l.map fun c => c.supportFinset.card : Multiset ℕ)) ∧
    (¬ ∀ (n : ℕ) (s t : Perm (Fin n)), s.IsSwap → t.IsSwap →
      (s * t).supportFinset.card = 4 ∧ (s * t).cycleType = {2, 2}) := by
  have h3 : (swap (0 : Fin 3) 1 * swap 0 2).IsThreeCycle :=
    isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have h3' : (c[(0 : Fin 3), 1, 2]).IsThreeCycle := by
    have e : c[(0 : Fin 3), 1, 2] = swap 0 2 * swap 0 1 := by decide
    rw [e]
    exact isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  refine ⟨⟨by decide, by decide, by decide, by decide, h3, by decide, by decide, h3', by decide⟩,
    ?_, ?_⟩
  · intro h
    have := h 3 [swap 0 1, swap 0 2] (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact isCycle_swap (by decide)
      · exact isCycle_swap (by decide))
    have e : [swap (0 : Fin 3) 1, swap 0 2].prod = swap 0 1 * swap 0 2 := by simp
    rw [e, h3.cycleType] at this
    have := congrArg Multiset.card this
    simp at this
  · intro h
    have := (h 3 (swap 0 1) (swap 0 2) ⟨0, 1, by decide, rfl⟩ ⟨0, 2, by decide, rfl⟩).1
    rw [h3.card_supportFinset] at this
    exact absurd this (by decide)

/-- `grp.permutations.false-regular-image-is-normal.witness`. -/
theorem regularImage :
    -- the witness, on `C₄`, with the points labelled by `Fin 4`
    ((∀ x : Fin 4, toPermHom (Multiplicative (Fin 4)) (Multiplicative (Fin 4))
        (Multiplicative.ofAdd 1) (Multiplicative.ofAdd x)
          = Multiplicative.ofAdd (c[(0 : Fin 4), 1, 2, 3] x)) ∧
      (∀ σ : Perm (Fin 4), (∃ g : Fin 4, ∀ x, σ x = g + x) ↔
        σ = 1 ∨ σ = c[0, 1, 2, 3] ∨ σ = swap 0 2 * swap 1 3 ∨ σ = c[0, 3, 2, 1]) ∧
      swap (0 : Fin 4) 1 * c[0, 1, 2, 3] * (swap 0 1)⁻¹ = c[1, 0, 2, 3] ∧
      c[(1 : Fin 4), 0, 2, 3] = c[0, 2, 3, 1] ∧
      (¬ ∃ g : Fin 4, ∀ x, c[(0 : Fin 4), 2, 3, 1] x = g + x) ∧
      ¬ (toPermHom (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4))).range.Normal) ∧
    (¬ ∀ (G : Type) [Group G], (toPermHom G G).range.Normal) ∧
    -- smaller groups and the Klein four-group
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 → (toPermHom G G).range.Normal) ∧
    (∀ (G : Type) [Group G], Nat.card G = 4 → ¬ IsCyclic G → (toPermHom G G).range.Normal) ∧
    -- which subgroup the image is
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 2 → (toPermHom G G).range = ⊤) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], Nat.card G = 3 →
      (toPermHom G G).range = alternatingGroup G) ∧
    (∀ (G : Type) [Group G], Nat.card G = 4 → ¬ IsCyclic G → ∀ (e : G ≃ Fin 4) (σ : Perm (Fin 4)),
      (∃ g : G, e.permCongr (toPermHom G G g) = σ) ↔
        σ = 1 ∨ σ = swap 0 1 * swap 2 3 ∨ σ = swap 0 2 * swap 1 3 ∨
          σ = swap 0 3 * swap 1 2) ∧
    -- conjugating the image relabels the points
    (∀ (G : Type) [Group G] (β : Perm G) (g x : G),
      (β * toPermHom G G g * β⁻¹) (β x) = β (g * x)) := by
  have hbad : ¬ (toPermHom (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4))).range.Normal := by
    intro h
    let a : Perm (Multiplicative (ZMod 4)) := toPermHom _ _ (Multiplicative.ofAdd (1 : ZMod 4))
    let b : Perm (Multiplicative (ZMod 4)) :=
      swap (Multiplicative.ofAdd (0 : ZMod 4)) (Multiplicative.ofAdd (1 : ZMod 4))
    have hm := h.conj_mem a ⟨_, rfl⟩ b
    obtain ⟨g, hg⟩ := hm
    have key : ∀ g : Multiplicative (ZMod 4),
        ¬ ∀ x, g * x = (b * a * b⁻¹) x := by decide
    exact key g (fun x => by rw [← hg]; rfl)
  have idx : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 →
      (Nat.card G ≤ 2 → (toPermHom G G).range = ⊤) ∧
      (Nat.card G = 3 → (toPermHom G G).range.index = 2) := by
    intro G _ _ h
    have hinj : Function.Injective (toPermHom G G) := by
      intro a b hab
      have := congrArg (fun p : Perm G => p 1) hab
      simpa using this
    have hr : Nat.card (toPermHom G G).range = Nat.card G :=
      (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
    have hS : Nat.card (Perm G) = (Nat.card G).factorial := Nat.card_perm
    have hi := (toPermHom G G).range.card_mul_index
    rw [hr, hS] at hi
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hcases : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
    rcases hcases with h1 | h1 | h1
    · rw [h1] at hi
      have : (toPermHom G G).range.index = 1 := by simpa [Nat.factorial] using hi
      exact ⟨fun _ => Subgroup.index_eq_one.1 this, fun _ => by omega⟩
    · rw [h1] at hi
      have : (toPermHom G G).range.index = 1 := by
        rw [show Nat.factorial 2 = 2 from rfl] at hi; omega
      exact ⟨fun _ => Subgroup.index_eq_one.1 this, fun _ => by omega⟩
    · rw [h1] at hi
      have : (toPermHom G G).range.index = 2 := by
        rw [show Nat.factorial 3 = 6 from rfl] at hi; omega
      exact ⟨fun _ => by omega, fun _ => this⟩
  have small : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 →
      (toPermHom G G).range.Normal := by
    intro G _ _ h
    by_cases h3 : Nat.card G = 3
    · exact Subgroup.normal_of_index_eq_two ((idx G h).2 h3)
    · rw [(idx G h).1 (by omega)]; infer_instance
  have squares : ∀ (G : Type) [Group G], Nat.card G = 4 → ¬ IsCyclic G →
      ∀ g : G, g * g = 1 := by
    intro G _ h4 hc g
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have hd : orderOf g ∣ 2 ^ 2 := by
      have := orderOf_dvd_natCard g
      rwa [h4] at this
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have : k ≠ 2 := by
      intro h2
      apply hc
      exact isCyclic_of_orderOf_eq_card g (by rw [hk', h2, h4]; norm_num)
    have : orderOf g ∣ 2 := by
      rw [hk']
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> norm_num
    have := orderOf_dvd_iff_pow_eq_one.1 this
    rwa [pow_two] at this
  have klein : ∀ (G : Type) [Group G], Nat.card G = 4 → ¬ IsCyclic G →
      (toPermHom G G).range.Normal := by
    intro G _ h4 hc
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype G := Fintype.ofFinite G
    have sq : ∀ g : G, g * g = 1 := squares G h4 hc
    have comm : ∀ a b : G, a * b = b * a := by
      intro a b
      have inv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_left (sq g)
      calc a * b = (a * b)⁻¹ := (inv _).symm
        _ = b * a := by rw [mul_inv_rev, inv, inv]
    refine ⟨fun n hn s => ?_⟩
    obtain ⟨g, rfl⟩ := hn
    by_cases hg : g = 1
    · subst hg
      refine ⟨1, ?_⟩
      apply Equiv.ext
      intro x
      simp
    refine ⟨s (g * s⁻¹ 1), ?_⟩
    -- the conjugate is a fixed-point-free involution commuting with every translation
    set t : Perm G := s * toPermHom G G g * s⁻¹ with ht
    have tap : ∀ x, t x = s (g * s⁻¹ x) := fun x => rfl
    have t1 : s (g * s⁻¹ 1) = t 1 := (tap 1).symm
    have tt : ∀ x, t (t x) = x := by
      intro x
      rw [tap, tap]
      simp [← mul_assoc, sq]
    have tne : ∀ x, t x ≠ x := by
      intro x hx
      rw [tap] at hx
      have := congrArg (fun y => s⁻¹ y) hx
      simp at this
      exact hg this
    have four : ∀ a b c d : G, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ∀ y, y = a ∨ y = b ∨ y = c ∨ y = d := by
      intro a b c d hab hac had hbc hbd hcd y
      classical
      have hu : ({a, b, c, d} : Finset G) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [← Nat.card_eq_fintype_card, h4]
        simp [hab, hac, had, hbc, hbd, hcd]
      have := Finset.mem_univ y
      rw [← hu] at this
      simpa using this
    have main : ∀ x, t x = t 1 * x := by
      intro x
      set a := t 1 with ha
      have a1 : a ≠ 1 := tne 1
      have ta : t a = 1 := tt 1
      by_cases x1 : x = 1
      · subst x1; rw [mul_one]
      by_cases xa : x = a
      · subst xa; rw [ta, sq]
      -- `x` lies outside `{1, a}`
      have tx1 : t x ≠ 1 := by
        intro h
        apply xa
        rw [← tt x, h]
      have txa : t x ≠ a := by
        intro h
        apply x1
        rw [← tt x, h, ta]
      have ax1 : a * x ≠ 1 := by
        intro h
        apply xa
        calc x = (a * a) * x := by rw [sq, one_mul]
          _ = a := by rw [mul_assoc, h, mul_one]
      have axa : a * x ≠ a := fun h => x1 (mul_left_cancel (h.trans (mul_one a).symm))
      have axx : a * x ≠ x := fun h => a1 (mul_right_cancel (h.trans (one_mul x).symm))
      rcases four 1 a x (a * x) (Ne.symm a1) (Ne.symm x1) (Ne.symm ax1) (Ne.symm xa)
          (Ne.symm axa) (Ne.symm axx) (t x) with h | h | h | h
      · exact absurd h tx1
      · exact absurd h txa
      · exact absurd h (tne x)
      · exact h
    apply Equiv.ext
    intro x
    change s (g * s⁻¹ 1) * x = t x
    rw [t1, main x]
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, hbad⟩, ?_, small, klein,
    ?_, ?_, ?_, ?_⟩
  · intro h
    exact hbad (h _)
  · intro G _ _ h
    exact (idx G (by omega)).1 h
  · intro G _ _ _ h
    exact eq_alternatingGroup_of_index_eq_two ((idx G (by omega)).2 h)
  · intro G _ h4 hc e σ
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype G := Fintype.ofFinite G
    classical
    set V : Finset (Perm (Fin 4)) :=
      {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} with hV
    set f : G → Perm (Fin 4) := fun g => e.permCongr (toPermHom G G g) with hf
    have fap : ∀ g x, f g x = e (g * e.symm x) := fun g x => rfl
    have inj : Function.Injective f := by
      intro a b hab
      have := congrArg (fun p : Perm (Fin 4) => p (e 1)) hab
      simpa [fap] using this
    have sub : Finset.univ.image f ⊆ V := by
      intro τ hτ
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hτ
      by_cases hg : g = 1
      · have : f g = 1 := by
          apply Equiv.ext
          intro x
          simp [fap, hg]
        rw [this, hV]; simp
      · have fix : ∀ τ : Perm (Fin 4), (∀ x, τ (τ x) = x) → (∀ x, τ x ≠ x) →
            τ = swap 0 1 * swap 2 3 ∨ τ = swap 0 2 * swap 1 3 ∨ τ = swap 0 3 * swap 1 2 := by
          decide
        have h1 : ∀ x, f g (f g x) = x := by
          intro x
          simp [fap, ← mul_assoc, squares G h4 hc]
        have h2 : ∀ x, f g x ≠ x := by
          intro x hx
          rw [fap] at hx
          have := congrArg e.symm hx
          simp at this
          exact hg this
        have := fix (f g) h1 h2
        rw [hV]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr this
    have eqV : Finset.univ.image f = V := by
      apply Finset.eq_of_subset_of_card_le sub
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ, ← Nat.card_eq_fintype_card, h4,
        hV]
      decide
    have : (∃ g, f g = σ) ↔ σ ∈ V := by rw [← eqV]; simp
    rw [hV] at this
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  · intro G _ β g x
    simp

/-- `grp.permutations.false-right-multiplication-is-a-homomorphism.witness`. -/
theorem rightMultiplication :
    (∀ (G : Type) [Group G],
      (∀ g h x : G, Equiv.mulRight (g * h) x = x * g * h ∧
        Equiv.mulRight (g * h) x = Equiv.mulRight h (Equiv.mulRight g x)) ∧
      (∀ g h : G, Equiv.mulRight (g * h) = Equiv.mulRight h * Equiv.mulRight g) ∧
      (∀ g h : G, Equiv.mulRight g * Equiv.mulRight h = Equiv.mulRight (h * g)) ∧
      Function.Injective (fun g : G => (Equiv.mulRight g : Perm G))) ∧
    (let g : Perm (Fin 3) := swap 0 1
     let h : Perm (Fin 3) := swap 0 2
     g * h = c[0, 2, 1] ∧ h * g = c[0, 1, 2] ∧ h * g ≠ g * h ∧
       Equiv.mulRight (g * h) ≠ Equiv.mulRight g * Equiv.mulRight h) ∧
    (¬ ∀ (G : Type) [Group G], ∀ g h : G,
      Equiv.mulRight (g * h) = Equiv.mulRight g * Equiv.mulRight h) ∧
    (∀ (G : Type) [CommGroup G] (g h : G),
      Equiv.mulRight (g * h) = Equiv.mulRight g * Equiv.mulRight h) ∧
    (Nat.card (Perm (Fin 3)) = 6 ∧ (∃ a b : Perm (Fin 3), a * b ≠ b * a) ∧
      ∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 → ∀ a b : G, a * b = b * a) ∧
    (∀ (G : Type) [Group G],
      (∃ ρ : G →* Perm G, ∀ g x, ρ g x = x * g⁻¹) ∧
      (∃ ρ : G →* Perm G, ∀ g, ρ g = Equiv.mulRight g⁻¹)) := by
  have all : ∀ (G : Type) [Group G],
      (∀ g h x : G, Equiv.mulRight (g * h) x = x * g * h ∧
        Equiv.mulRight (g * h) x = Equiv.mulRight h (Equiv.mulRight g x)) ∧
      (∀ g h : G, Equiv.mulRight (g * h) = Equiv.mulRight h * Equiv.mulRight g) ∧
      (∀ g h : G, Equiv.mulRight g * Equiv.mulRight h = Equiv.mulRight (h * g)) ∧
      Function.Injective (fun g : G => (Equiv.mulRight g : Perm G)) := by
    intro G _
    refine ⟨fun g h x => ⟨?_, ?_⟩, fun g h => ?_, fun g h => ?_, fun a b hab => ?_⟩
    · simp [mul_assoc]
    · simp [mul_assoc]
    · ext x; simp [mul_assoc]
    · ext x; simp [mul_assoc]
    · have := congrArg (fun p : Perm G => p 1) hab
      simpa using this
  have s3 : swap (0 : Fin 3) 2 * swap 0 1 ≠ swap 0 1 * swap 0 2 := by decide
  have bad : Equiv.mulRight (swap (0 : Fin 3) 1 * swap 0 2)
      ≠ Equiv.mulRight (swap (0 : Fin 3) 1) * Equiv.mulRight (swap 0 2) := by
    intro h
    rw [(all (Perm (Fin 3))).2.2.1] at h
    exact s3 ((all (Perm (Fin 3))).2.2.2 h).symm
  refine ⟨all, ⟨by decide, by decide, s3, bad⟩, ?_, ?_, ⟨?_, ⟨_, _, s3⟩, ?_⟩, ?_⟩
  · intro h
    exact bad (h (Perm (Fin 3)) _ _)
  · intro G _ g h
    rw [(all G).2.2.1, mul_comm]
  · rw [Nat.card_eq_fintype_card]; decide
  · intro G _ _ hG a b
    have hpos : 0 < Nat.card G := Nat.card_pos
    have cyc : IsCyclic G → a * b = b * a := by
      intro _
      let _ := IsCyclic.commGroup (α := G)
      exact mul_comm a b
    have hc : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
        Nat.card G = 5 := by omega
    rcases hc with h | h | h | h | h
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h).1
      exact Subsingleton.elim _ _
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact cyc (isCyclic_of_prime_card h)
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact cyc (isCyclic_of_prime_card h)
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [h]; norm_num)
      exact this.is_comm.comm a b
    · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      exact cyc (isCyclic_of_prime_card h)
  · intro G _
    refine ⟨⟨MonoidHom.mk' (fun g => Equiv.mulRight g⁻¹) ?_, fun g x => rfl⟩,
      ⟨MonoidHom.mk' (fun g => Equiv.mulRight g⁻¹) ?_, fun g => rfl⟩⟩
    all_goals
      intro g h
      rw [(all G).2.2.1, mul_inv_rev]

/-- Elements of the same order in `Sₙ`, `n ≤ 3`, are conjugate. -/
theorem smallConj (n : ℕ) (hn : n ≤ 3) (σ τ : Perm (Fin n)) (h : orderOf σ = orderOf τ) :
    IsConj σ τ := by
  have hp : ∀ k : ℕ, (σ ^ k = 1 ↔ τ ^ k = 1) := fun k => by
    rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, h]
  have h2 := hp 2
  have h3 := hp 3
  have h1 := hp 1
  have key : ∀ m ≤ 3, ∀ σ τ : Perm (Fin m), (σ ^ 1 = 1 ↔ τ ^ 1 = 1) → (σ ^ 2 = 1 ↔ τ ^ 2 = 1) →
      (σ ^ 3 = 1 ↔ τ ^ 3 = 1) → ∃ c : Perm (Fin m), c * σ * c⁻¹ = τ := by
    intro m hm
    interval_cases m <;> decide
  exact isConj_iff.2 (key n hn σ τ h1 h2 h3)

/-- The two elements of `S₄` used by two of the witnesses. -/
theorem twoInvolutions :
    orderOf (swap (0 : Fin 4) 1) = 2 ∧ orderOf (swap (0 : Fin 4) 1 * swap 2 3) = 2 ∧
    (swap (0 : Fin 4) 1).cycleType = {2} ∧ (swap (0 : Fin 4) 1 * swap 2 3).cycleType = {2, 2} ∧
    (swap (0 : Fin 4) 1).partition.parts = {2, 1, 1} ∧
    (swap (0 : Fin 4) 1 * swap 2 3).partition.parts = {2, 2} ∧
    (swap (0 : Fin 4) 1).cycleType ≠ (swap (0 : Fin 4) 1 * swap 2 3).cycleType ∧
    ¬ IsConj (swap (0 : Fin 4) 1) (swap 0 1 * swap 2 3) := by
  have hd : Perm.Disjoint (swap (0 : Fin 4) 1) (swap 2 3) := by unfold Perm.Disjoint; decide
  have c1 : (swap (0 : Fin 4) 1).cycleType = {2} :=
    (isCycle_swap (by decide : (0 : Fin 4) ≠ 1)).cycleType.trans (by
      rw [card_supportFinset_swap (by decide)])
  have c2 : (swap (2 : Fin 4) 3).cycleType = {2} :=
    (isCycle_swap (by decide : (2 : Fin 4) ≠ 3)).cycleType.trans (by
      rw [card_supportFinset_swap (by decide)])
  have c3 : (swap (0 : Fin 4) 1 * swap 2 3).cycleType = {2, 2} := by
    rw [hd.cycleType_mul, c1, c2]; rfl
  have o1 : orderOf (swap (0 : Fin 4) 1) = 2 := by
    rw [← lcm_cycleType, c1]; decide
  have o2 : orderOf (swap (0 : Fin 4) 1 * swap 2 3) = 2 := by
    rw [← lcm_cycleType, c3]; decide
  have ne : (swap (0 : Fin 4) 1).cycleType ≠ (swap (0 : Fin 4) 1 * swap 2 3).cycleType := by
    rw [c1, c3]; decide
  refine ⟨o1, o2, c1, c3, ?_, ?_, ne, fun h => ne (isConj_iff_cycleType_eq.1 h)⟩
  · rw [parts_partition, c1]
    have : (swap (0 : Fin 4) 1).supportFinset.card = 2 := by decide
    rw [this]; decide
  · rw [parts_partition, c3]
    have : (swap (0 : Fin 4) 1 * swap 2 3).supportFinset.card = 4 := by decide
    rw [this]; decide

/-- `grp.permutations.false-same-order-conjugate.witness`. -/
theorem sameOrderConjugate :
    (orderOf (swap (0 : Fin 4) 1) = 2 ∧ orderOf (swap (0 : Fin 4) 1 * swap 2 3) = 2 ∧
      (swap (0 : Fin 4) 1).partition.parts = {2, 1, 1} ∧
      (swap (0 : Fin 4) 1 * swap 2 3).partition.parts = {2, 2} ∧
      ¬ IsConj (swap (0 : Fin 4) 1) (swap 0 1 * swap 2 3)) ∧
    (¬ ∀ (n : ℕ) (σ τ : Perm (Fin n)), orderOf σ = orderOf τ → IsConj σ τ) ∧
    (∀ n ≤ 3, ∀ σ τ : Perm (Fin n), orderOf σ = orderOf τ → IsConj σ τ) ∧
    (∀ (n : ℕ) (σ : Perm (Fin n)), σ.cycleType.lcm = orderOf σ) ∧
    (∀ (n : ℕ) (σ τ : Perm (Fin n)), IsConj σ τ ↔ σ.partition = τ.partition) := by
  obtain ⟨o1, o2, _, _, p1, p2, _, nc⟩ := twoInvolutions
  refine ⟨⟨o1, o2, p1, p2, nc⟩, ?_, smallConj, fun n σ => lcm_cycleType σ,
    fun n σ τ => partition_eq_of_isConj⟩
  intro h
  exact nc (h 4 _ _ (o1.trans o2.symm))

/-- `grp.permutations.false-same-order-same-type.witness`. -/
theorem sameOrderSameType :
    (orderOf (swap (0 : Fin 4) 1) = 2 ∧ orderOf (swap (0 : Fin 4) 1 * swap 2 3) = 2 ∧
      (swap (0 : Fin 4) 1).partition.parts = {2, 1, 1} ∧
      (swap (0 : Fin 4) 1 * swap 2 3).partition.parts = {2, 2} ∧
      (swap (0 : Fin 4) 1).partition.parts ≠ (swap (0 : Fin 4) 1 * swap 2 3).partition.parts) ∧
    (¬ ∀ (n : ℕ) (σ τ : Perm (Fin n)), orderOf σ = orderOf τ → σ.cycleType = τ.cycleType) ∧
    (∀ n ≤ 3, ∀ σ τ : Perm (Fin n), orderOf σ = orderOf τ → σ.cycleType = τ.cycleType) ∧
    (({2, 1, 1} : Multiset ℕ).lcm = 2 ∧ ({2, 2} : Multiset ℕ).lcm = 2) ∧
    ¬ IsConj (swap (0 : Fin 4) 1) (swap 0 1 * swap 2 3) ∧
    (∀ (n : ℕ) (σ : Perm (Fin n)),
      σ.partition.parts.lcm = orderOf σ ∧ σ.cycleType.lcm = orderOf σ) := by
  obtain ⟨o1, o2, _, _, p1, p2, ne, nc⟩ := twoInvolutions
  have parts : ∀ (n : ℕ) (σ : Perm (Fin n)), σ.partition.parts.lcm = orderOf σ := by
    intro n σ
    have one : ∀ k : ℕ, (Multiset.replicate k 1).lcm = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => simp [Multiset.replicate_succ, ih]
    rw [parts_partition, Multiset.lcm_add, one, lcm_cycleType]
    simp
  refine ⟨⟨o1, o2, p1, p2, ?_⟩, ?_, ?_, by decide, nc, fun n σ => ⟨parts n σ, lcm_cycleType σ⟩⟩
  · rw [p1, p2]; decide
  · intro h
    exact ne (h 4 _ _ (o1.trans o2.symm))
  · intro n hn σ τ h
    exact isConj_iff_cycleType_eq.1 (smallConj n hn σ τ h)

/-- `grp.permutations.false-same-type-conjugate-in-a-subgroup.witness`. -/
theorem sameTypeInSubgroup :
    (let a : Perm (Fin 3) := c[0, 1, 2]
     let b : Perm (Fin 3) := c[0, 2, 1]
     let H := Subgroup.zpowers a
     (∀ x, x ∈ H ↔ x = 1 ∨ x = a ∨ x = b) ∧
     a.IsThreeCycle ∧ b.IsThreeCycle ∧ a.cycleType = b.cycleType ∧
     (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
     (∀ x ∈ H, ∀ y ∈ H, ∀ s ∈ H, s * x * s⁻¹ = y → x = y) ∧
     a ≠ b ∧
     swap (1 : Fin 3) 2 * a * (swap 1 2)⁻¹ = b ∧ swap (1 : Fin 3) 2 ∉ H ∧
     (∀ s : Perm (Fin 3), s * a * s⁻¹ = b → s ∉ H)) ∧
    (∀ (n : ℕ) (s t τ ρ : Perm (Fin n)), s * τ * s⁻¹ = ρ → (t * τ * t⁻¹ = ρ ↔
      s⁻¹ * t ∈ Subgroup.centralizer {τ})) ∧
    ¬ (∀ (n : ℕ) (H : Subgroup (Perm (Fin n))) (x y : H),
        (x : Perm (Fin n)).cycleType = (y : Perm (Fin n)).cycleType → IsConj x y) := by
  have mem : ∀ x, x ∈ Subgroup.zpowers (c[(0 : Fin 3), 1, 2]) ↔
      x = 1 ∨ x = c[0, 1, 2] ∨ x = c[0, 2, 1] := by
    intro x
    constructor
    · intro hx
      have h3 : orderOf (c[(0 : Fin 3), 1, 2]) = 3 :=
        orderOf_eq_prime (by decide) (by decide)
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1
        ((isOfFinOrder_of_finite _).mem_zpowers_iff_mem_range_orderOf.1 hx)
      rw [h3, Finset.mem_range] at hk
      interval_cases k <;> decide
    · rintro (rfl | rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
      · have e : c[(0 : Fin 3), 2, 1] = c[(0 : Fin 3), 1, 2] * c[0, 1, 2] := by decide
        rw [e]
        exact mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
  have ta : (c[(0 : Fin 3), 1, 2]).IsThreeCycle := by
    have e : c[(0 : Fin 3), 1, 2] = swap 0 2 * swap 0 1 := by decide
    rw [e]
    exact isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have tb : (c[(0 : Fin 3), 2, 1]).IsThreeCycle := by
    have e : c[(0 : Fin 3), 2, 1] = swap 0 1 * swap 0 2 := by decide
    rw [e]
    exact isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have type : (c[(0 : Fin 3), 1, 2]).cycleType = (c[(0 : Fin 3), 2, 1]).cycleType :=
    ta.cycleType.trans tb.cycleType.symm
  have comm : ∀ x ∈ Subgroup.zpowers (c[(0 : Fin 3), 1, 2]),
      ∀ y ∈ Subgroup.zpowers (c[(0 : Fin 3), 1, 2]), x * y = y * x := by
    intro x hx y hy
    rw [mem] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  have only : ∀ x ∈ Subgroup.zpowers (c[(0 : Fin 3), 1, 2]),
      ∀ y ∈ Subgroup.zpowers (c[(0 : Fin 3), 1, 2]),
      ∀ s ∈ Subgroup.zpowers (c[(0 : Fin 3), 1, 2]), s * x * s⁻¹ = y → x = y := by
    intro x hx y _ s hs h
    rw [comm s hs x hx, mul_inv_cancel_right] at h
    exact h
  have ne : c[(0 : Fin 3), 1, 2] ≠ c[0, 2, 1] := by decide
  have out : ∀ s : Perm (Fin 3), s * c[0, 1, 2] * s⁻¹ = c[0, 2, 1] →
      s ∉ Subgroup.zpowers (c[(0 : Fin 3), 1, 2]) := by
    intro s hs hm
    exact ne (only _ ((mem _).2 (Or.inr (Or.inl rfl))) _ ((mem _).2 (Or.inr (Or.inr rfl))) s hm hs)
  have conj : swap (1 : Fin 3) 2 * c[0, 1, 2] * (swap 1 2)⁻¹ = c[0, 2, 1] := by decide
  refine ⟨⟨mem, ta, tb, type, comm, only, ne, conj, out _ conj, out⟩, ?_, ?_⟩
  · intro n s t τ ρ hs
    rw [Subgroup.mem_centralizer_singleton_iff]
    subst hs
    constructor
    · intro h
      have h' : t * τ = s * τ * s⁻¹ * t := by
        rw [← h]; group
      change s⁻¹ * t * τ = τ * (s⁻¹ * t)
      rw [mul_assoc, h']; group
    · intro h
      have h' : s⁻¹ * t * τ = τ * (s⁻¹ * t) := h
      have : t * τ = s * τ * s⁻¹ * t := by
        calc t * τ = s * (s⁻¹ * t * τ) := by group
          _ = s * τ * s⁻¹ * t := by rw [h']; group
      rw [this]; group
  · intro h
    have hx : c[(0 : Fin 3), 1, 2] ∈ Subgroup.zpowers (c[(0 : Fin 3), 1, 2]) :=
      (mem _).2 (Or.inr (Or.inl rfl))
    have hy : c[(0 : Fin 3), 2, 1] ∈ Subgroup.zpowers (c[(0 : Fin 3), 1, 2]) :=
      (mem _).2 (Or.inr (Or.inr rfl))
    obtain ⟨s, hs⟩ := isConj_iff.1 (h 3 _ ⟨_, hx⟩ ⟨_, hy⟩ type)
    exact out s (congrArg Subtype.val hs) s.2

end Arche.Lessons.Sol.L3.B24
