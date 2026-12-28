import Mathlib

/-!
Certificates for solutions of exercises on group actions: the bound on the number of subgroups of
index `n`, and Exercises 3, 4, 7, 8, 10, 11 and 12 of orbit counting.
-/

namespace Arche.Lessons.Sol.L3.B12

open MulAction Finset
open scoped Nat

/-! ## Subgroups of bounded index -/

theorem indexBound {G : Type*} [Group G] {d n : ℕ} (hn : 1 ≤ n) (s : Fin d → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    {H : Subgroup G | H.index = n}.Finite ∧ {H : Subgroup G | H.index = n}.ncard ≤ (n !) ^ d := by
  classical
  have : NeZero n := ⟨by omega⟩
  have key : ∀ H : {H : Subgroup G | H.index = n}, ∃ ψ : G →* Equiv.Perm (Fin n),
      ∀ g, ψ g 0 = 0 ↔ g ∈ H.1 := by
    rintro ⟨H, hH⟩
    have hH' : H.index = n := hH
    have : H.FiniteIndex := ⟨by omega⟩
    have : Finite (G ⧸ H) := inferInstance
    have hc : Nat.card (G ⧸ H) = n := hH'
    let e0 : G ⧸ H ≃ Fin n := Finite.equivFinOfCardEq hc
    let e : G ⧸ H ≃ Fin n := e0.trans (Equiv.swap (e0 ((1 : G) : G ⧸ H)) 0)
    have he : e ((1 : G) : G ⧸ H) = 0 := by simp [e]
    refine ⟨(e.permCongrHom.toMonoidHom).comp (toPermHom G (G ⧸ H)), fun g => ?_⟩
    have h1 : (e.permCongrHom.toMonoidHom).comp (toPermHom G (G ⧸ H)) g 0
        = e (g • e.symm 0) := rfl
    have h2 : e.symm 0 = ((1 : G) : G ⧸ H) := by rw [← he, Equiv.symm_apply_apply]
    rw [h1, h2, ← he, e.apply_eq_iff_eq]
    change ((g * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H
    rw [mul_one, QuotientGroup.eq]
    simp
  choose ψ hψ using key
  let Φ : {H : Subgroup G | H.index = n} → (Fin d → Equiv.Perm (Fin n)) := fun H i => ψ H (s i)
  have inj : Function.Injective Φ := by
    intro H K h
    have hhom : ψ H = ψ K := by
      refine MonoidHom.eq_of_eqOn_dense hs ?_
      rintro _ ⟨i, rfl⟩
      exact congrFun h i
    apply Subtype.ext
    ext g
    rw [← hψ H g, ← hψ K g, hhom]
  have fin : Finite {H : Subgroup G | H.index = n} := Finite.of_injective Φ inj
  refine ⟨Set.toFinite _, ?_⟩
  have := Nat.card_le_card_of_injective Φ inj
  rw [Nat.card_coe_set_eq] at this
  simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using this

theorem indexIntersection {G : Type*} [Group G] {d n : ℕ} (s : Fin d → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    (sInf {H : Subgroup G | H.index ≠ 0 ∧ H.index ≤ n}).Normal ∧
      (sInf {H : Subgroup G | H.index ≠ 0 ∧ H.index ≤ n}).FiniteIndex := by
  set T := {H : Subgroup G | H.index ≠ 0 ∧ H.index ≤ n} with hT
  have finT : T.Finite := by
    have : T ⊆ ⋃ k ∈ Finset.Icc 1 n, {H : Subgroup G | H.index = k} := by
      intro H hH
      simp only [Set.mem_iUnion, Finset.mem_Icc]
      exact ⟨H.index, ⟨Nat.one_le_iff_ne_zero.2 hH.1, hH.2⟩, rfl⟩
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) ?_) this
    intro k hk
    exact (indexBound (Finset.mem_Icc.1 hk).1 s hs).1
  constructor
  · constructor
    intro x hx g
    rw [Subgroup.mem_sInf] at hx ⊢
    intro H hH
    have hmem : H.comap (MulAut.conj g).toMonoidHom ∈ T := by
      have : (H.comap (MulAut.conj g).toMonoidHom).index = H.index :=
        Subgroup.index_comap_of_surjective H (MulAut.conj g).surjective
      exact ⟨this ▸ hH.1, this ▸ hH.2⟩
    exact hx _ hmem
  · have : Finite T := finT
    rw [sInf_eq_iInf']
    exact Subgroup.finiteIndex_iInf (fun H : T => ⟨H.2.1⟩)

/-- The finite sets of positive integers, to be multiplied by symmetric difference. -/
def V : Type := Finset ℕ+

namespace V

/-- The underlying finite set. -/
def set (A : V) : Finset ℕ+ := A

/-- A finite set seen as an element of `V`. -/
def mk (s : Finset ℕ+) : V := s

instance : CommGroup V where
  mul A B := mk (symmDiff A.set B.set)
  one := mk ∅
  inv A := A
  mul_assoc A B C := symmDiff_assoc A.set B.set C.set
  one_mul A := by
    change symmDiff (⊥ : Finset ℕ+) A.set = A.set
    exact bot_symmDiff _
  mul_one A := by
    change symmDiff A.set (⊥ : Finset ℕ+) = A.set
    exact symmDiff_bot _
  inv_mul_cancel A := symmDiff_self A.set
  mul_comm A B := symmDiff_comm A.set B.set

lemma set_mul (A B : V) : (A * B).set = symmDiff A.set B.set := rfl

lemma not_mem_mul {A B : V} {i : ℕ+} : i ∉ (A * B).set ↔ (i ∈ A.set ↔ i ∈ B.set) := by
  rw [set_mul, Finset.mem_symmDiff]
  tauto

/-- The sets not containing `i`. -/
def without (i : ℕ+) : Subgroup V where
  carrier := {A | i ∉ A.set}
  one_mem' := Finset.notMem_empty i
  mul_mem' := by
    intro A B hA hB
    exact not_mem_mul.2 (iff_of_false hA hB)
  inv_mem' := fun h => h

end V

theorem symmDiffExample :
    (∀ A B : V, (A * B).set = symmDiff A.set B.set) ∧ (1 : V).set = ∅ ∧ (∀ A : V, A⁻¹ = A) ∧
    (∀ (i : ℕ+) (A : V), A ∈ V.without i ↔ i ∉ A.set) ∧
    (∀ i : ℕ+, (V.without i).index = 2) ∧
    (∀ i j : ℕ+, V.mk {i} ∈ V.without j ↔ j ≠ i) ∧
    Function.Injective V.without ∧
    {H : Subgroup V | H.index = 2}.Infinite ∧ ¬ Group.FG V := by
  have mem : ∀ (i : ℕ+) (A : V), A ∈ V.without i ↔ i ∉ A.set := fun _ _ => Iff.rfl
  have single : ∀ i j : ℕ+, V.mk {i} ∈ V.without j ↔ j ≠ i := by
    intro i j
    rw [mem]
    change j ∉ ({i} : Finset ℕ+) ↔ j ≠ i
    rw [Finset.mem_singleton]
  have two : ∀ i : ℕ+, (V.without i).index = 2 := by
    intro i
    rw [Subgroup.index_eq_two_iff]
    refine ⟨V.mk {i}, fun B => ?_⟩
    have hi : i ∈ (V.mk {i}).set := Finset.mem_singleton_self i
    have h1 : B * V.mk {i} ∈ V.without i ↔ i ∈ B.set := by
      rw [mem, V.not_mem_mul]
      exact iff_true_right hi
    rw [xor_iff_not_iff, h1, mem]
    tauto
  have inj : Function.Injective V.without := by
    intro i j h
    by_contra hij
    have h1 : V.mk {i} ∈ V.without j := (single i j).2 (Ne.symm hij)
    rw [← h] at h1
    exact (single i i).1 h1 rfl
  have infin : {H : Subgroup V | H.index = 2}.Infinite :=
    Set.infinite_of_injective_forall_mem inj two
  refine ⟨V.set_mul, rfl, fun _ => rfl, mem, two, single, inj, infin, fun hfg => ?_⟩
  obtain ⟨T, hS, hT⟩ := Group.fg_iff.1 hfg
  obtain ⟨S, rfl⟩ := hT.exists_finset_coe
  have hr : Subgroup.closure (Set.range (fun i : Fin S.card => (S.equivFin.symm i).1)) = ⊤ := by
    have : Set.range (fun i : Fin S.card => (S.equivFin.symm i).1) = (S : Set _) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (S.equivFin.symm i).2
      · intro hx
        exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
    rw [this]
    exact hS
  exact infin (indexBound (n := 2) (by norm_num) _ hr).1

/-- Atom: `x.grp.actions.n-factorial.18.solution`. -/
theorem nFactorial18 :
    (∀ (G : Type*) [Group G] (d n : ℕ), 1 ≤ n → ∀ s : Fin d → G,
        Subgroup.closure (Set.range s) = ⊤ →
        {H : Subgroup G | H.index = n}.Finite ∧
          {H : Subgroup G | H.index = n}.ncard ≤ (n !) ^ d) ∧
    (∀ (G : Type*) [Group G] (d n : ℕ) (s : Fin d → G),
        Subgroup.closure (Set.range s) = ⊤ →
        (sInf {H : Subgroup G | H.index ≠ 0 ∧ H.index ≤ n}).Normal ∧
          (sInf {H : Subgroup G | H.index ≠ 0 ∧ H.index ≤ n}).FiniteIndex) ∧
    ((∀ A B : V, (A * B).set = symmDiff A.set B.set) ∧ (1 : V).set = ∅ ∧ (∀ A : V, A⁻¹ = A) ∧
      (∀ (i : ℕ+) (A : V), A ∈ V.without i ↔ i ∉ A.set) ∧
      (∀ i : ℕ+, (V.without i).index = 2) ∧
      (∀ i j : ℕ+, V.mk {i} ∈ V.without j ↔ j ≠ i) ∧
      Function.Injective V.without ∧
      {H : Subgroup V | H.index = 2}.Infinite ∧ ¬ Group.FG V) :=
  ⟨fun _ _ _ _ hn s hs => indexBound hn s hs, fun _ _ _ _ s hs => indexIntersection s hs,
    symmDiffExample⟩

/-! ## Exercise 3: the proof of the counting theorem in order -/

/-- Atom: `x.grp.actions.orbit-counting.04.solution`. -/
theorem orbitCounting04 {G X : Type*} [Group G] [Finite G] [MulAction G X] (x : X) :
    (∑ᶠ y ∈ orbit G x, Nat.card (stabilizer G y))
        = Nat.card (orbit G x) * Nat.card (stabilizer G x) ∧
    Nat.card (orbit G x) * Nat.card (stabilizer G x) = Nat.card G ∧
    (∀ y ∈ orbit G x, Nat.card (stabilizer G y) = Nat.card (stabilizer G x)) ∧
    Nat.card (orbit G x) * (Nat.card G / Nat.card (orbit G x)) = Nat.card G := by
  have h2 : Nat.card (orbit G x) * Nat.card (stabilizer G x) = Nat.card G := by
    rw [← Nat.card_prod, Nat.card_congr (orbitProdStabilizerEquivGroup G x)]
  have h1 : ∀ y ∈ orbit G x, Nat.card (stabilizer G y) = Nat.card (stabilizer G x) := by
    rintro y ⟨g, rfl⟩
    exact (Nat.card_congr (stabilizerEquivStabilizer (G := G) (a := x) (b := g • x) (g := g)
      rfl).toEquiv).symm
  refine ⟨?_, h2, h1, ?_⟩
  · have fin : (orbit G x).Finite := Set.finite_range _
    rw [finsum_mem_congr rfl h1, finsum_mem_eq_finite_toFinset_sum _ fin, sum_const,
      smul_eq_mul, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ fin]
  · have pos : 0 < Nat.card (orbit G x) := by
      have : Finite (orbit G x) := Set.finite_range _
      have : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
      exact Nat.card_pos
    exact Nat.mul_div_cancel' ⟨_, h2.symm⟩

/-- Atom: `x.grp.actions.orbit-counting.03.solution`. -/
theorem orbitCounting03 :
    (∀ (G X : Type*) [Group G] [Fintype G] [MulAction G X] [Fintype X] [DecidableEq X]
        [Fintype (orbitRel.Quotient G X)],
      let F := {p : G × X | p.1 • p.2 = p.2}
      Nat.card F = ∑ g : G, Nat.card (fixedBy X g) ∧
      Nat.card F = ∑ x : X, Nat.card (stabilizer G x) ∧
      (∀ x : X, Nat.card (stabilizer G x) = Nat.card G / Nat.card (orbit G x)) ∧
      (∀ x : X, (∑ᶠ y ∈ orbit G x, Nat.card G / Nat.card (orbit G x)) = Nat.card G) ∧
      Nat.card F = Fintype.card (orbitRel.Quotient G X) * Nat.card G ∧
      (Fintype.card (orbitRel.Quotient G X) : ℚ)
        = (∑ g : G, (Nat.card (fixedBy X g) : ℚ)) / Nat.card G) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G) (X : Type) (_ : MulAction G X) (_ : Finite X)
        (x : X), Nat.card (orbit G x) ≠ Nat.card G ∧
        (Nat.card (orbitRel.Quotient G X) : ℚ) ≠ (Nat.card X : ℚ) / Nat.card G) ∧
    (∃ (R : Finset (Equiv.Perm (Fin 3))),
      (∀ g, ∃! r, r ∈ R ∧ IsConj r g) ∧
      ∑ r ∈ R, (univ.filter fun i => r i = i).card
        ≠ ∑ g : Equiv.Perm (Fin 3), (univ.filter fun i => g i = i).card) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G X _ _ _ _ _ _ F
    classical
    have h1 : Nat.card F = ∑ g : G, Nat.card (fixedBy X g) := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (g : G) (x : X) => g • x = x)
    have h2 : Nat.card F = ∑ x : X, Nat.card (stabilizer G x) := by
      rw [← Nat.card_sigma]
      refine Nat.card_congr (((Equiv.prodComm G X).subtypeEquiv
        (q := fun q : X × G => q.2 • q.1 = q.1) fun _ => Iff.rfl).trans
        (Equiv.subtypeProdEquivSigmaSubtype fun (x : X) (g : G) => g • x = x))
    have os (x : X) : Nat.card (orbit G x) * Nat.card (stabilizer G x) = Nat.card G :=
      (orbitCounting04 x).2.1
    have opos (x : X) : 0 < Nat.card (orbit G x) := by
      have : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
      exact Nat.card_pos
    have h3 (x : X) : Nat.card (stabilizer G x) = Nat.card G / Nat.card (orbit G x) := by
      rw [← os x, Nat.mul_div_cancel_left _ (opos x)]
    have h4 (x : X) : (∑ᶠ y ∈ orbit G x, Nat.card G / Nat.card (orbit G x)) = Nat.card G := by
      have : (∑ᶠ y ∈ orbit G x, Nat.card G / Nat.card (orbit G x))
          = ∑ᶠ y ∈ orbit G x, Nat.card (stabilizer G y) := by
        refine finsum_mem_congr rfl fun y hy => ?_
        rw [(orbitCounting04 x).2.2.1 y hy, h3 x]
      rw [this, (orbitCounting04 x).1, os x]
    have h5 : Nat.card F = Fintype.card (orbitRel.Quotient G X) * Nat.card G := by
      have hb := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
      rw [h1, Nat.card_eq_fintype_card (α := G), ← hb]
      exact sum_congr rfl fun g _ => Nat.card_eq_fintype_card
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rw [eq_div_iff hG, ← Nat.cast_sum, ← h1, h5, Nat.cast_mul]
  · let act : MulAction (Multiplicative (ZMod 2)) Unit :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, Unit, act, inferInstance,
      (), ?_, ?_⟩
    · have : Subsingleton (orbit (Multiplicative (ZMod 2)) ()) := inferInstance
      have : Nonempty (orbit (Multiplicative (ZMod 2)) ()) := ⟨⟨(), mem_orbit_self _⟩⟩
      rw [Nat.card_unique, show Nat.card (Multiplicative (ZMod 2)) = 2 from Nat.card_zmod 2]
      decide
    · have : Unique (orbitRel.Quotient (Multiplicative (ZMod 2)) Unit) :=
        { default := Quotient.mk'' ()
          uniq := fun q => by
            induction q using Quotient.inductionOn
            rfl }
      rw [Nat.card_unique, Nat.card_unique,
        show Nat.card (Multiplicative (ZMod 2)) = 2 from Nat.card_zmod 2]
      norm_num
  · refine ⟨{1, Equiv.swap 0 1, finRotate 3}, ?_, by decide⟩
    unfold ExistsUnique
    simp only [isConj_iff]
    decide

/-! ## Exercise 7: the average of the square of the number of fixed points -/

/-- The symmetries of a square with corners `0, 1, 2, 3` in order: the permutations that keep
opposite corners opposite. -/
def squareGroup : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | ∀ i, σ (i + 2) = σ i + 2}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb i
    simp only [Equiv.Perm.mul_apply]
    rw [hb i, ha]
  inv_mem' := by
    intro a ha i
    apply a.injective
    rw [ha]
    simp

instance : DecidablePred (· ∈ squareGroup) := fun σ =>
  inferInstanceAs (Decidable (∀ i, σ (i + 2) = σ i + 2))

/-- The maps `x ↦ a x + b` of the field with five elements, `a ≠ 0`. -/
def affineGroup : Subgroup (Equiv.Perm (ZMod 5)) where
  carrier := {σ | ∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x, σ x = a * x + b}
  one_mem' := ⟨1, 0, by decide, fun x => by simp⟩
  mul_mem' := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rintro s t ⟨a, b, ha, hs⟩ ⟨c, d, hc, ht⟩
    refine ⟨a * c, a * d + b, mul_ne_zero ha hc, fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, ht, hs]
    ring
  inv_mem' := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rintro s ⟨a, b, ha, hs⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun y => ?_⟩
    apply s.injective
    rw [hs (a⁻¹ * y + -(a⁻¹ * b))]
    change s (s.symm y) = _
    rw [s.apply_symm_apply]
    field_simp
    ring

instance : DecidablePred (· ∈ affineGroup) := fun σ =>
  inferInstanceAs (Decidable (∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x, σ x = a * x + b))

/-- The number of fixed points of a permutation of a finite set. -/
def fx {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : ℕ :=
  (univ.filter fun i => σ i = i).card

set_option maxRecDepth 20000 in
theorem squarePart :
    Nat.card squareGroup = 8 ∧
    (∑ g : squareGroup, fx g.1 ^ 2) = 24 ∧
    (24 : ℚ) / 8 = 3 ∧
    (∀ a b : Fin 4, ∃ g ∈ squareGroup, g a = b) ∧
    (∀ g : Equiv.Perm (Fin 4), (g ∈ squareGroup ∧ g 0 = 0) ↔ g = 1 ∨ g = Equiv.swap 1 3) ∧
    Equiv.swap (1 : Fin 4) 3 ∈ squareGroup ∧
    (∀ a b : Fin 4, (∃ g ∈ squareGroup, g 0 = 0 ∧ g a = b) ↔
      a = b ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧
    (∀ g ∈ squareGroup, fx g = if g = 1 then 4 else
      if g = Equiv.swap 1 3 ∨ g = Equiv.swap 0 2 then 2 else 0) ∧
    Equiv.swap (0 : Fin 4) 2 ∈ squareGroup ∧
    (¬ ∃ g ∈ squareGroup, g 0 = 0 ∧ g 1 = 2) ∧
    (¬ ∀ a b c d : Fin 4, a ≠ b → c ≠ d → ∃ g ∈ squareGroup, g a = c ∧ g b = d) := by
  have no : ¬ ∃ g ∈ squareGroup, g 0 = 0 ∧ g 1 = 2 := by decide +kernel
  refine ⟨?_, by decide +kernel, by norm_num, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, no,
    fun h => no (h 0 1 0 2 (by decide) (by decide))⟩
  rw [Nat.card_eq_fintype_card]
  decide +kernel

set_option maxRecDepth 20000 in
theorem alternatingPart :
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    (∑ g : alternatingGroup (Fin 4), fx g.1 ^ 2) = 24 ∧
    (24 : ℚ) / 12 = 2 ∧
    (∀ a b : Fin 4, ∃ g ∈ alternatingGroup (Fin 4), g a = b) ∧
    (∀ g : Equiv.Perm (Fin 4), (g ∈ alternatingGroup (Fin 4) ∧ g 3 = 3) ↔
      g = 1 ∨ g = Equiv.swap 0 2 * Equiv.swap 0 1 ∨ g = Equiv.swap 0 1 * Equiv.swap 0 2) ∧
    (∀ a b : Fin 4, (∃ g ∈ alternatingGroup (Fin 4), g 3 = 3 ∧ g a = b) ↔ (a = 3 ↔ b = 3)) ∧
    (∀ a b c d : Fin 4, a ≠ b → c ≠ d → ∃ g ∈ alternatingGroup (Fin 4), g a = c ∧ g b = d) ∧
    (∀ g ∈ alternatingGroup (Fin 4), fx g = if g = 1 then 4 else
      if orderOf g = 3 then 1 else 0) := by
  simp only [Equiv.Perm.mem_alternatingGroup]
  refine ⟨?_, by decide +kernel, by norm_num, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  rotate_left
  · have h3 : ∀ g : Equiv.Perm (Fin 4), orderOf g = 3 ↔ g ^ 3 = 1 ∧ g ≠ 1 := by
      intro g
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime_iff
    simp only [h3]
    decide +kernel
  rw [Nat.card_eq_fintype_card]
  decide +kernel

set_option maxRecDepth 100000 in
theorem affinePart :
    Nat.card affineGroup = 20 ∧
    (∑ g : affineGroup, fx g.1) = 20 ∧
    (∑ g : affineGroup, fx g.1 ^ 2) = 40 ∧
    (40 : ℚ) / 20 = 2 ∧
    (∀ a b : ZMod 5, ∃ g ∈ affineGroup, g a = b) ∧
    (∀ g : Equiv.Perm (ZMod 5), (g ∈ affineGroup ∧ g 0 = 0) ↔
      ∃ a : ZMod 5, a ≠ 0 ∧ ∀ x, g x = a * x) ∧
    (∀ a b : ZMod 5, (∃ g ∈ affineGroup, g 0 = 0 ∧ g a = b) ↔ (a = 0 ↔ b = 0)) ∧
    (∀ a b c d : ZMod 5, a ≠ b → c ≠ d → ∃ g ∈ affineGroup, g a = c ∧ g b = d) ∧
    (∀ g ∈ affineGroup, fx g = if g = 1 then 5 else
      if (∀ x, g (x + 1) = g x + 1) then 0 else 1) := by
  have hcard : Nat.card affineGroup = 20 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  refine ⟨hcard, by decide +kernel, by decide +kernel, by norm_num, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Atom: `x.grp.actions.orbit-counting.07.solution`. -/
theorem orbitCounting07 :
    (Nat.card squareGroup = 8 ∧
      (∑ g : squareGroup, fx g.1 ^ 2) = 24 ∧
      (24 : ℚ) / 8 = 3 ∧
      (∀ a b : Fin 4, ∃ g ∈ squareGroup, g a = b) ∧
      (∀ g : Equiv.Perm (Fin 4), (g ∈ squareGroup ∧ g 0 = 0) ↔ g = 1 ∨ g = Equiv.swap 1 3) ∧
      Equiv.swap (1 : Fin 4) 3 ∈ squareGroup ∧
      (∀ a b : Fin 4, (∃ g ∈ squareGroup, g 0 = 0 ∧ g a = b) ↔
        a = b ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧
      (∀ g ∈ squareGroup, fx g = if g = 1 then 4 else
        if g = Equiv.swap 1 3 ∨ g = Equiv.swap 0 2 then 2 else 0) ∧
      Equiv.swap (0 : Fin 4) 2 ∈ squareGroup ∧
      (¬ ∃ g ∈ squareGroup, g 0 = 0 ∧ g 1 = 2) ∧
      (¬ ∀ a b c d : Fin 4, a ≠ b → c ≠ d → ∃ g ∈ squareGroup, g a = c ∧ g b = d)) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      (∑ g : alternatingGroup (Fin 4), fx g.1 ^ 2) = 24 ∧
      (24 : ℚ) / 12 = 2 ∧
      (∀ a b : Fin 4, ∃ g ∈ alternatingGroup (Fin 4), g a = b) ∧
      (∀ g : Equiv.Perm (Fin 4), (g ∈ alternatingGroup (Fin 4) ∧ g 3 = 3) ↔
        g = 1 ∨ g = Equiv.swap 0 2 * Equiv.swap 0 1 ∨ g = Equiv.swap 0 1 * Equiv.swap 0 2) ∧
      (∀ a b : Fin 4, (∃ g ∈ alternatingGroup (Fin 4), g 3 = 3 ∧ g a = b) ↔ (a = 3 ↔ b = 3)) ∧
      (∀ a b c d : Fin 4, a ≠ b → c ≠ d →
        ∃ g ∈ alternatingGroup (Fin 4), g a = c ∧ g b = d) ∧
      (∀ g ∈ alternatingGroup (Fin 4), fx g = if g = 1 then 4 else
        if orderOf g = 3 then 1 else 0)) ∧
    (Nat.card affineGroup = 20 ∧
      (∑ g : affineGroup, fx g.1) = 20 ∧
      (∑ g : affineGroup, fx g.1 ^ 2) = 40 ∧
      (40 : ℚ) / 20 = 2 ∧
      (∀ a b : ZMod 5, ∃ g ∈ affineGroup, g a = b) ∧
      (∀ g : Equiv.Perm (ZMod 5), (g ∈ affineGroup ∧ g 0 = 0) ↔
      ∃ a : ZMod 5, a ≠ 0 ∧ ∀ x, g x = a * x) ∧
      (∀ a b : ZMod 5, (∃ g ∈ affineGroup, g 0 = 0 ∧ g a = b) ↔ (a = 0 ↔ b = 0)) ∧
      (∀ a b c d : ZMod 5, a ≠ b → c ≠ d → ∃ g ∈ affineGroup, g a = c ∧ g b = d) ∧
      (∀ g ∈ affineGroup, fx g = if g = 1 then 5 else
        if (∀ x, g (x + 1) = g x + 1) then 0 else 1)) :=
  ⟨squarePart, alternatingPart, affinePart⟩

/-! ## Exercise 8: commuting pairs -/

theorem commutingCount {G : Type} [Group G] [Finite G] {p o c : ℕ}
    (ho : Nat.card G = o) (hp : Nat.card {q : G × G // q.1 * q.2 = q.2 * q.1} = p)
    (h : c * o = p) (ho0 : o ≠ 0) : Nat.card (ConjClasses G) = c := by
  have := card_comm_eq_card_conjClasses_mul_card G
  have e : Nat.card {q : G × G // Commute q.1 q.2} = p := hp
  rw [e, ho, ← h] at this
  exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ho0) this).symm

/-- Atom: `x.grp.actions.orbit-counting.08.solution`. -/
theorem orbitCounting08 :
    (Nat.card {q : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // q.1 * q.2 = q.2 * q.1} = 18 ∧
      Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 ∧
      (18 : ℚ) / (Nat.card (Equiv.Perm (Fin 3)) : ℚ) ^ 2 = 1 / 2) ∧
    (Nat.card {q : DihedralGroup 4 × DihedralGroup 4 // q.1 * q.2 = q.2 * q.1} = 40 ∧
      Nat.card (ConjClasses (DihedralGroup 4)) = 5 ∧
      (40 : ℚ) / (Nat.card (DihedralGroup 4) : ℚ) ^ 2 = 5 / 8) ∧
    (Nat.card {q : alternatingGroup (Fin 4) × alternatingGroup (Fin 4) //
        q.1 * q.2 = q.2 * q.1} = 48 ∧
      Nat.card (ConjClasses (alternatingGroup (Fin 4))) = 4 ∧
      (48 : ℚ) / (Nat.card (alternatingGroup (Fin 4)) : ℚ) ^ 2 = 1 / 3) ∧
    (Nat.card {q : QuaternionGroup 2 × QuaternionGroup 2 // q.1 * q.2 = q.2 * q.1} = 40 ∧
      Nat.card (ConjClasses (QuaternionGroup 2)) = 5 ∧
      (40 : ℚ) / (Nat.card (QuaternionGroup 2) : ℚ) ^ 2 = 5 / 8) := by
  have c1 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c2 : Nat.card (DihedralGroup 4) = 8 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c3 : Nat.card (alternatingGroup (Fin 4)) = 12 := alternatingPart.1
  have c4 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card]; decide
  have p1 : Nat.card {q : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // q.1 * q.2 = q.2 * q.1}
      = 18 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have p2 : Nat.card {q : DihedralGroup 4 × DihedralGroup 4 // q.1 * q.2 = q.2 * q.1} = 40 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have p3 : Nat.card {q : alternatingGroup (Fin 4) × alternatingGroup (Fin 4) //
      q.1 * q.2 = q.2 * q.1} = 48 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have p4 : Nat.card {q : QuaternionGroup 2 × QuaternionGroup 2 // q.1 * q.2 = q.2 * q.1}
      = 40 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  refine ⟨⟨p1, commutingCount c1 p1 (by norm_num) (by norm_num), by rw [c1]; norm_num⟩,
    ⟨p2, commutingCount c2 p2 (by norm_num) (by norm_num), by rw [c2]; norm_num⟩,
    ⟨p3, commutingCount c3 p3 (by norm_num) (by norm_num), by rw [c3]; norm_num⟩,
    ⟨p4, commutingCount c4 p4 (by norm_num) (by norm_num), by rw [c4]; norm_num⟩⟩

/-! ## Exercise 11: orbits on a product -/

/-- Atom: `x.grp.actions.orbit-counting.11.solution`. -/
theorem orbitCounting11 {G X Y : Type*} [Group G] [Finite G] [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y] [Fintype (orbitRel.Quotient G X)] :
    (∀ (g : G) (x : X), Nat.card (orbitRel.Quotient (stabilizer G (g • x)) Y)
        = Nat.card (orbitRel.Quotient (stabilizer G x) Y)) ∧
    ∀ c : orbitRel.Quotient G X → X, (∀ O, Quotient.mk'' (c O) = O) →
      Nat.card (orbitRel.Quotient G (X × Y))
        = ∑ O, Nat.card (orbitRel.Quotient (stabilizer G (c O)) Y) := by
  constructor
  · intro g x
    refine Nat.card_congr (Quotient.congr (MulAction.toPerm g⁻¹) fun a b => ?_)
    change (∃ h : stabilizer G (g • x), h • b = a)
      ↔ ∃ h : stabilizer G x, h • (g⁻¹ • b) = g⁻¹ • a
    constructor
    · rintro ⟨⟨h, hh⟩, hab⟩
      have hh' : h • g • x = g • x := hh
      have hab' : h • b = a := hab
      refine ⟨⟨g⁻¹ * h * g, ?_⟩, ?_⟩
      · change (g⁻¹ * h * g) • x = x
        rw [mul_smul, mul_smul, hh', inv_smul_smul]
      · change (g⁻¹ * h * g) • (g⁻¹ • b) = g⁻¹ • a
        rw [mul_smul, mul_smul, smul_inv_smul, hab']
    · rintro ⟨⟨h, hh⟩, hab⟩
      have hh' : h • x = x := hh
      have hab' : h • (g⁻¹ • b) = g⁻¹ • a := hab
      refine ⟨⟨g * h * g⁻¹, ?_⟩, ?_⟩
      · change (g * h * g⁻¹) • (g • x) = g • x
        rw [mul_smul, mul_smul, inv_smul_smul, hh']
      · change (g * h * g⁻¹) • b = a
        rw [mul_smul, mul_smul, hab', smul_inv_smul]
  · intro c hc
    have wd : ∀ (O : orbitRel.Quotient G X) (a b : Y),
        (orbitRel (stabilizer G (c O)) Y) a b →
          (Quotient.mk'' (c O, a) : orbitRel.Quotient G (X × Y)) = Quotient.mk'' (c O, b) := by
      rintro O a b ⟨⟨h, hh⟩, hab⟩
      refine Quotient.sound' ⟨h, ?_⟩
      exact Prod.ext hh hab
    let f : (Σ O, orbitRel.Quotient (stabilizer G (c O)) Y) → orbitRel.Quotient G (X × Y) :=
      fun p => Quotient.liftOn' p.2 (fun y => Quotient.mk'' (c p.1, y)) (wd p.1)
    have bij : Function.Bijective f := by
      constructor
      · rintro ⟨O, q⟩ ⟨O', q'⟩ h
        induction q using Quotient.inductionOn with | h a => ?_
        induction q' using Quotient.inductionOn with | h b => ?_
        change (Quotient.mk'' (c O, a) : orbitRel.Quotient G (X × Y))
          = Quotient.mk'' (c O', b) at h
        obtain ⟨g, hg⟩ := Quotient.exact' h
        have h1 : g • c O' = c O := congrArg Prod.fst hg
        have h2 : g • b = a := congrArg Prod.snd hg
        have hO : O = O' := by
          rw [← hc O, ← hc O']
          exact Quotient.sound' ⟨g, h1⟩
        subst hO
        have : (Quotient.mk'' a : orbitRel.Quotient (stabilizer G (c O)) Y) = Quotient.mk'' b :=
          Quotient.sound' ⟨⟨g, h1⟩, h2⟩
        exact congrArg (Sigma.mk O) this
      · intro q
        induction q using Quotient.inductionOn with | h p => ?_
        obtain ⟨x, y⟩ := p
        have : (Quotient.mk'' x : orbitRel.Quotient G X)
            = Quotient.mk'' (c (Quotient.mk'' x)) := (hc _).symm
        obtain ⟨g, hg⟩ := Quotient.exact' this
        refine ⟨⟨Quotient.mk'' x, Quotient.mk'' (g⁻¹ • y)⟩, ?_⟩
        change (Quotient.mk'' (c (Quotient.mk'' x), g⁻¹ • y) : orbitRel.Quotient G (X × Y))
          = Quotient.mk'' (x, y)
        refine Quotient.sound' ⟨g⁻¹, Prod.ext ?_ rfl⟩
        change g⁻¹ • x = c (Quotient.mk'' x)
        rw [inv_smul_eq_iff]
        exact hg.symm
    rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sigma]

/-! ## Exercise 12: moments of the number of fixed points -/

theorem moment (n k : ℕ) :
    ∑ g : Equiv.Perm (Fin n), fx g ^ k
      = Nat.card {s : Setoid (Fin k) // Nat.card (Quotient s) ≤ n} * n ! := by
  classical
  have key : Nat.card (orbitRel.Quotient (Equiv.Perm (Fin n)) (Fin k → Fin n))
      = Nat.card {s : Setoid (Fin k) // Nat.card (Quotient s) ≤ n} := by
    have hle : ∀ x : Fin k → Fin n, Nat.card (Quotient (Setoid.ker x)) ≤ n := by
      intro x
      have := Nat.card_le_card_of_injective _ (Setoid.kerLift_injective x)
      simpa using this
    have wd : ∀ x y : Fin k → Fin n, (orbitRel (Equiv.Perm (Fin n)) (Fin k → Fin n)) x y →
        (⟨Setoid.ker x, hle x⟩ : {s : Setoid (Fin k) // Nat.card (Quotient s) ≤ n})
          = ⟨Setoid.ker y, hle y⟩ := by
      rintro x y ⟨g, rfl⟩
      apply Subtype.ext
      apply Setoid.ext
      intro i j
      change g (y i) = g (y j) ↔ y i = y j
      exact g.injective.eq_iff
    let f : orbitRel.Quotient (Equiv.Perm (Fin n)) (Fin k → Fin n) →
        {s : Setoid (Fin k) // Nat.card (Quotient s) ≤ n} :=
      fun q => Quotient.liftOn' q (fun x => ⟨Setoid.ker x, hle x⟩) wd
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · intro p q h
      induction p using Quotient.inductionOn with | h x => ?_
      induction q using Quotient.inductionOn with | h y => ?_
      have hk : Setoid.ker x = Setoid.ker y := congrArg Subtype.val h
      have iff : ∀ i j, x i = x j ↔ y i = y j := fun i j => by
        change Setoid.ker x i j ↔ Setoid.ker y i j
        rw [hk]
      -- the bijection between the two sets of values
      let e : Set.range y ≃ Set.range x :=
        (Setoid.quotientKerEquivRange y).symm.trans
          ((Quotient.congr (Equiv.refl _) fun i j => (iff i j).symm).trans
            (Setoid.quotientKerEquivRange x))
      have he : ∀ i, (e ⟨y i, i, rfl⟩ : Fin n) = x i := by
        intro i
        have : (Setoid.quotientKerEquivRange y).symm ⟨y i, i, rfl⟩ = Quotient.mk _ i := by
          rw [Equiv.symm_apply_eq]
          rfl
        simp only [e, Equiv.trans_apply, this]
        rfl
      apply Quotient.sound'
      refine ⟨(e.extendSubtype : Equiv.Perm (Fin n)), funext fun i => ?_⟩
      change e.extendSubtype (y i) = x i
      rw [e.extendSubtype_apply_of_mem (y i) ⟨i, rfl⟩, he]
    · rintro ⟨s, hs⟩
      have : Finite (Quotient s) := Quotient.finite s
      let emb : Quotient s ↪ Fin n :=
        (Finite.equivFin (Quotient s)).toEmbedding.trans (Fin.castLEEmb hs)
      refine ⟨Quotient.mk'' (fun i => emb (Quotient.mk s i)), ?_⟩
      apply Subtype.ext
      apply Setoid.ext
      intro i j
      change emb (Quotient.mk s i) = emb (Quotient.mk s j) ↔ s i j
      rw [emb.injective.eq_iff]
      exact Quotient.eq
  have fixed : ∀ g : Equiv.Perm (Fin n), Nat.card (fixedBy (Fin k → Fin n) g) = fx g ^ k := by
    intro g
    have e : fixedBy (Fin k → Fin n) g ≃ (Fin k → {i : Fin n // g i = i}) :=
      { toFun := fun x i => ⟨x.1 i, congrFun x.2 i⟩
        invFun := fun y => ⟨fun i => (y i).1, funext fun i => (y i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := {i : Fin n // g i = i}),
      Fintype.card_subtype, Nat.card_fin]
    rfl
  have : Fintype (orbitRel.Quotient (Equiv.Perm (Fin n)) (Fin k → Fin n)) := Fintype.ofFinite _
  have : ∀ g : Equiv.Perm (Fin n), Fintype (fixedBy (Fin k → Fin n) g) :=
    fun _ => Fintype.ofFinite _
  have hb := sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin n)) (Fin k → Fin n)
  rw [← key, Nat.card_eq_fintype_card, show n ! = Fintype.card (Equiv.Perm (Fin n)) by
    rw [Fintype.card_perm, Fintype.card_fin], ← hb]
  exact sum_congr rfl fun g _ => by rw [← fixed g, Nat.card_eq_fintype_card]

theorem momentSmall (n k : ℕ) (h : k ≤ n) :
    ∑ g : Equiv.Perm (Fin n), fx g ^ k = Nat.card (Setoid (Fin k)) * n ! := by
  rw [moment]
  congr 1
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun s => ?_)
  have := Nat.card_le_card_of_surjective (Quotient.mk s) Quotient.mk_surjective
  rw [Nat.card_fin] at this
  exact this.trans h

set_option maxRecDepth 20000 in
theorem momentValues :
    (∑ g : Equiv.Perm (Fin 4), fx g = 24 ∧ ∑ g : Equiv.Perm (Fin 4), fx g ^ 2 = 48 ∧
      ∑ g : Equiv.Perm (Fin 4), fx g ^ 3 = 120) ∧
    (∑ g : Equiv.Perm (Fin 5), fx g = 120 ∧ ∑ g : Equiv.Perm (Fin 5), fx g ^ 2 = 240 ∧
      ∑ g : Equiv.Perm (Fin 5), fx g ^ 3 = 600 ∧ ∑ g : Equiv.Perm (Fin 5), fx g ^ 4 = 1800) := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Atom: `x.grp.actions.orbit-counting.12.solution`. -/
theorem orbitCounting12 :
    ((∑ g : Equiv.Perm (Fin 4), fx g = 1 * 4 ! ∧ ∑ g : Equiv.Perm (Fin 4), fx g ^ 2 = 2 * 4 ! ∧
        ∑ g : Equiv.Perm (Fin 4), fx g ^ 3 = 5 * 4 !) ∧
      (∑ g : Equiv.Perm (Fin 5), fx g = 1 * 5 ! ∧ ∑ g : Equiv.Perm (Fin 5), fx g ^ 2 = 2 * 5 ! ∧
        ∑ g : Equiv.Perm (Fin 5), fx g ^ 3 = 5 * 5 ! ∧
        ∑ g : Equiv.Perm (Fin 5), fx g ^ 4 = 15 * 5 !)) ∧
    (∀ n k : ℕ, k ≤ n →
      ∑ g : Equiv.Perm (Fin n), fx g ^ k = Nat.card (Setoid (Fin k)) * n !) ∧
    (Nat.card (Setoid (Fin 1)) = 1 ∧ Nat.card (Setoid (Fin 2)) = 2 ∧
      Nat.card (Setoid (Fin 3)) = 5 ∧ Nat.card (Setoid (Fin 4)) = 15) ∧
    (∀ n k : ℕ, n < k →
      ∑ g : Equiv.Perm (Fin n), fx g ^ k
          = Nat.card {s : Setoid (Fin k) // Nat.card (Quotient s) ≤ n} * n ! ∧
        Nat.card {s : Setoid (Fin k) // Nat.card (Quotient s) ≤ n} < Nat.card (Setoid (Fin k))) ∧
    (∑ g : Equiv.Perm (Fin 1), fx g ^ 2 = 1 * 1 ! ∧
      ∑ g : Equiv.Perm (Fin 2), fx g ^ 3 = 4 * 2 !) := by
  have v := momentValues
  have f4 : 4 ! = 24 := rfl
  have f5 : 5 ! = 120 := rfl
  have B : ∀ k m, k ≤ 5 → ∑ g : Equiv.Perm (Fin 5), fx g ^ k = m * 120 →
      Nat.card (Setoid (Fin k)) = m := by
    intro k m hk h
    rw [momentSmall 5 k hk, f5] at h
    omega
  refine ⟨?_, momentSmall, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · simp only [f4, f5]
    exact v
  · refine ⟨B 1 1 (by omega) ?_, B 2 2 (by omega) ?_, B 3 5 (by omega) ?_, B 4 15 (by omega) ?_⟩
    · simpa using v.2.1
    · exact v.2.2.1
    · exact v.2.2.2.1
    · exact v.2.2.2.2
  · intro n k hnk
    refine ⟨moment n k, ?_⟩
    classical
    have : Finite (Setoid (Fin k)) :=
      Finite.of_injective (fun s : Setoid (Fin k) => fun i j => s i j) fun s t h =>
        Setoid.ext fun i j => Iff.of_eq (congrFun (congrFun h i) j)
    refine Finite.card_subtype_lt (x := (⊥ : Setoid (Fin k))) ?_
    have : Nat.card (Quotient (⊥ : Setoid (Fin k))) = k := by
      have e : Quotient (⊥ : Setoid (Fin k)) ≃ Fin k :=
        { toFun := Quotient.lift id fun _ _ h => h
          invFun := Quotient.mk _
          left_inv := fun q => by
            induction q using Quotient.inductionOn
            rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_fin]
    omega

/-! ## Exercise 10: `S₅` on the two-element subsets -/

/-- The two-element subsets of a set of five points. -/
def Two : Type := {s : Finset (Fin 5) // s.card = 2}

instance : DecidableEq Two := inferInstanceAs (DecidableEq {s : Finset (Fin 5) // s.card = 2})
instance : Fintype Two := inferInstanceAs (Fintype {s : Finset (Fin 5) // s.card = 2})

instance : MulAction (Equiv.Perm (Fin 5)) Two where
  smul g s := ⟨s.1.map g.toEmbedding, (card_map _).trans s.2⟩
  one_smul s := Subtype.ext (by
    change s.1.map (Equiv.toEmbedding 1) = s.1
    exact map_refl)
  mul_smul g h s := Subtype.ext (by
    change s.1.map (g * h).toEmbedding = (s.1.map h.toEmbedding).map g.toEmbedding
    rw [map_map]
    rfl)

/-- Two two-element subsets, seen through the number of points they share. -/
def meet (s t : Two) : ℕ := (s.1 ∩ t.1).card

theorem meet_smul (g : Equiv.Perm (Fin 5)) (s t : Two) : meet (g • s) (g • t) = meet s t := by
  change (s.1.map g.toEmbedding ∩ t.1.map g.toEmbedding).card = _
  rw [← map_inter, card_map]
  rfl

def base : Two := ⟨{0, 1}, rfl⟩

def partner (m : ℕ) : Two :=
  if m = 2 then base else if m = 1 then ⟨{0, 2}, rfl⟩ else ⟨{2, 3}, rfl⟩

set_option maxRecDepth 20000 in
theorem toNormal : ∀ s t : Two, ∃ g : Equiv.Perm (Fin 5),
    g • s = base ∧ g • t = partner (meet s t) := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem classTable :
    (∀ σ : Equiv.Perm (Fin 5), (univ.filter fun s : Two => σ • s = s).card
        = (fx σ).choose 2 + σ.cycleType.count 2) ∧
    (∀ x ∈ ([(0, 1, 5, 10), (1, 10, 3, 4), (2, 15, 1, 2), (3, 20, 2, 1), (4, 20, 0, 1),
        (5, 30, 1, 0), (6, 24, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ)),
      let T : Multiset ℕ := ([0, {2}, {2, 2}, {3}, {3, 2}, {4}, {5}] :
        List (Multiset ℕ)).getD x.1 0
      (univ.filter fun σ : Equiv.Perm (Fin 5) => σ.cycleType = T).card = x.2.1 ∧
      ∀ σ : Equiv.Perm (Fin 5), σ.cycleType = T →
        fx σ = x.2.2.1 ∧ (univ.filter fun s : Two => σ • s = s).card = x.2.2.2) ∧
    1 + 10 + 15 + 20 + 20 + 30 + 24 = 120 := by
  refine ⟨by decide +kernel, by decide +kernel, by norm_num⟩

set_option maxRecDepth 20000 in
theorem fixedSums :
    (∑ σ : Equiv.Perm (Fin 5), (univ.filter fun s : Two => σ • s = s).card) = 120 ∧
    (∑ σ : Equiv.Perm (Fin 5), (univ.filter fun s : Two => σ • s = s).card ^ 2) = 360 := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- Atom: `x.grp.actions.orbit-counting.10.solution`. -/
theorem orbitCounting10 :
    Fintype.card Two = 10 ∧
    ((∀ σ : Equiv.Perm (Fin 5), (univ.filter fun s : Two => σ • s = s).card
          = (fx σ).choose 2 + σ.cycleType.count 2) ∧
      (∀ x ∈ ([(0, 1, 5, 10), (1, 10, 3, 4), (2, 15, 1, 2), (3, 20, 2, 1), (4, 20, 0, 1),
          (5, 30, 1, 0), (6, 24, 0, 0)] : List (ℕ × ℕ × ℕ × ℕ)),
        let T : Multiset ℕ := ([0, {2}, {2, 2}, {3}, {3, 2}, {4}, {5}] :
          List (Multiset ℕ)).getD x.1 0
        (univ.filter fun σ : Equiv.Perm (Fin 5) => σ.cycleType = T).card = x.2.1 ∧
        ∀ σ : Equiv.Perm (Fin 5), σ.cycleType = T →
          fx σ = x.2.2.1 ∧ (univ.filter fun s : Two => σ • s = s).card = x.2.2.2) ∧
      1 + 10 + 15 + 20 + 20 + 30 + 24 = 120) ∧
    (∑ σ : Equiv.Perm (Fin 5), (univ.filter fun s : Two => σ • s = s).card) = 120 ∧
    Nat.card (orbitRel.Quotient (Equiv.Perm (Fin 5)) Two) = 1 ∧
    (∑ σ : Equiv.Perm (Fin 5), (univ.filter fun s : Two => σ • s = s).card ^ 2) = 360 ∧
    Nat.card (orbitRel.Quotient (Equiv.Perm (Fin 5)) (Two × Two)) = 3 ∧
    (∀ s t s' t' : Two,
      (∃ g : Equiv.Perm (Fin 5), g • (s, t) = (s', t')) ↔ meet s t = meet s' t') ∧
    (∀ s t : Two, (meet s t = 2 ↔ s = t) ∧ meet s t ≤ 2) ∧
    (∀ m ≤ 2, ∃ s t : Two, meet s t = m) ∧
    ((univ.filter fun t : Two => meet base t = 2).card = 1 ∧
      (univ.filter fun t : Two => meet base t = 1).card = 6 ∧
      (univ.filter fun t : Two => meet base t = 0).card = 3) := by
  have same : ∀ s t s' t' : Two,
      (∃ g : Equiv.Perm (Fin 5), g • (s, t) = (s', t')) ↔ meet s t = meet s' t' := by
    intro s t s' t'
    constructor
    · rintro ⟨g, hg⟩
      have h1 : g • s = s' := congrArg Prod.fst hg
      have h2 : g • t = t' := congrArg Prod.snd hg
      rw [← h1, ← h2, meet_smul]
    · intro h
      obtain ⟨g, g1, g2⟩ := toNormal s t
      obtain ⟨k, k1, k2⟩ := toNormal s' t'
      refine ⟨k⁻¹ * g, Prod.ext ?_ ?_⟩
      · change (k⁻¹ * g) • s = s'
        rw [mul_smul, g1, ← k1, inv_smul_smul]
      · change (k⁻¹ * g) • t = t'
        rw [mul_smul, g2, h, ← k2, inv_smul_smul]
  have range : ∀ s t : Two, (meet s t = 2 ↔ s = t) ∧ meet s t ≤ 2 := by
    decide +kernel
  have occur : ∀ m ≤ 2, ∃ s t : Two, meet s t = m := by
    intro m hm
    have : ∀ m : Fin 3, ∃ s t : Two, meet s t = m.val := by decide +kernel
    exact this ⟨m, by omega⟩
  have one : Nat.card (orbitRel.Quotient (Equiv.Perm (Fin 5)) Two) = 1 := by
    have trans : ∀ s : Two, ∃ g : Equiv.Perm (Fin 5), g • base = s := by
      intro s
      obtain ⟨g, g1, _⟩ := toNormal s s
      exact ⟨g⁻¹, by rw [← g1, inv_smul_smul]⟩
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk'' base⟩⟩
    induction p using Quotient.inductionOn with | h a => ?_
    induction q using Quotient.inductionOn with | h b => ?_
    obtain ⟨g, hg⟩ := trans a
    obtain ⟨k, hk⟩ := trans b
    apply Quotient.sound'
    exact ⟨g * k⁻¹, by change (g * k⁻¹) • b = a; rw [← hk, mul_smul, inv_smul_smul, hg]⟩
  have three : Nat.card (orbitRel.Quotient (Equiv.Perm (Fin 5)) (Two × Two)) = 3 := by
    have wd : ∀ p q : Two × Two, (orbitRel (Equiv.Perm (Fin 5)) (Two × Two)) p q →
        (⟨meet p.1 p.2, Nat.lt_succ_of_le (range _ _).2⟩ : Fin 3)
          = ⟨meet q.1 q.2, Nat.lt_succ_of_le (range _ _).2⟩ := by
      intro p q h
      obtain ⟨g, hg⟩ := h
      exact Fin.ext (((same _ _ _ _).1 ⟨g, hg⟩).symm)
    let f : orbitRel.Quotient (Equiv.Perm (Fin 5)) (Two × Two) → Fin 3 := fun q =>
      Quotient.liftOn' q (fun p => ⟨meet p.1 p.2, Nat.lt_succ_of_le (range _ _).2⟩) wd
    have bij : Function.Bijective f := by
      constructor
      · intro p q h
        induction p using Quotient.inductionOn with | h a => ?_
        induction q using Quotient.inductionOn with | h b => ?_
        have h' : meet b.1 b.2 = meet a.1 a.2 := (congrArg Fin.val h).symm
        apply Quotient.sound'
        exact (same _ _ _ _).2 h'
      · intro m
        obtain ⟨s, t, h⟩ := occur m.val (by omega)
        exact ⟨Quotient.mk'' (s, t), Fin.ext h⟩
    rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fin]
  exact ⟨by decide +kernel, classTable, fixedSums.1, one, fixedSums.2, three, same, range, occur,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end Arche.Lessons.Sol.L3.B12
