import Arche.Lessons.LieStructure.SerreStructure

/-! `ring.lie-structure.serre.proof`, steps 1 and 8, and the theorem. Step 2 is in `Triangular` and
`Presentation`, steps 3 and 4 are in `SerreIdeal`, steps 5 and 6 in `SerreWeights`, step 7 in
`SerreStructure`. -/
namespace Arche.Lessons.LieStructure.Serre
open Module LieAlgebra LieAlgebras.Semisimple LieAlgebras.Sl2 Shared Toral RootSpaces Roots Base
  Presentation SerreIdeal SerreWeights SerreStructure
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w

section One
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
variable {ι : Type} [Fintype ι] (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H}
  {P : Set (Dual ℂ H)}

omit [Fintype ι] in
/-- Step 1, relation 4: the ladder of `α_i` under the `j`-th copy of `sl₂` begins at `α_i` with
the eigenvalue `a_ij` of `h_j`, so it has `1 - a_ij` terms. -/
theorem ladder_ends {G : Type*} [LieRing G] [LieAlgebra ℂ G] [FiniteDimensional ℂ G]
    {C : ι → ι → ℤ} {e f h : ι → G} (g : Triangular.Rel C e f h) (two : ∀ i, C i i = 2)
    (ne : ∀ i, e i ≠ 0) {i j : ι} (ij : i ≠ j) :
    (ad ℂ G (e j) ^ (1 - C i j).toNat) (e i) = 0 := by
  have hf (x : G) : ad ℂ G (-h j) (ad ℂ G (e j) x) =
      ad ℂ G (e j) (ad ℂ G (-h j) x) + (-2 : ℂ) • ad ℂ G (e j) x := by
    simp only [ad_apply, neg_lie, lie_neg]
    rw [leibniz_lie, g.he, two, smul_lie]; push_cast; module
  obtain ⟨m, hm, -, z, -⟩ := ladder (ad ℂ G (-h j)) (ad ℂ G (f j)) (ad ℂ G (e j)) hf
    (fun x => op_ef g.swap j x) (v := e i) (a := -(C i j : ℂ))
    (by rw [ad_apply, neg_lie, g.he, neg_smul])
    (by rw [ad_apply, ← lie_skew, g.cross i j ij, neg_zero]) (ne i)
  have : (1 - C i j).toNat = m + 1 := by
    have : -(C i j) = (m : ℤ) := by exact_mod_cast hm
    omega
  rw [this, ← Opposite.chain_pow]; exact z

/-- Step 1: the relations 1 to 4 hold in `L`. -/
theorem relations (hb : IsBase a P) {C : ι → ι → ℤ}
    (hC : ∀ i j, a i (cow hL hH (a j)) = C i j) {e f : ι → L}
    (g : IsGen a (fun i => cow hL hH (a i)) e f) :
    Triangular.Rel C e f (fun i => (cow hL hH (a i) : L)) ∧ Rel4 C e f := by
  have rel : Triangular.Rel C e f (fun i => (cow hL hH (a i) : L)) :=
    { hh := fun i j => commutative hH.1 _ _ (cow hL hH (a i)).2 (cow hL hH (a j)).2
      ef := g.ef
      cross := fun i j ij => cross hL hH hb g ij
      he := fun i j => by rw [g.he i, hC]
      hf := fun i j => by rw [g.hf i, LinearMap.neg_apply, hC]
      gen := fun S hS => generate hL hH hb g S hS }
  have two (i : ι) : C i i = 2 := by
    have := cow_simple hL hH hb i
    rw [hC] at this
    exact_mod_cast this
  exact ⟨rel, fun i j ij => ⟨ladder_ends rel two g.ne ij, ladder_ends rel.swap two
    (f_ne hL hH hb g) ij⟩⟩

include hL hH in
/-- The dimension of a semisimple algebra. -/
theorem finrank_eq : finrank ℂ L = finrank ℂ H + (roots H).ncard := by
  classical
  have := (roots_finite hH.1).fintype
  obtain ⟨ind, top⟩ := Toral.decomposition hH.1
  let W : Option (roots H) → Submodule ℂ L := fun o => rootSpace H (o.elim 0 Subtype.val)
  have ind' : iSupIndep W := by
    refine ind.comp (f := fun o : Option (roots H) => o.elim 0 Subtype.val) ?_
    rintro (_ | β) (_ | γ) h
    · rfl
    · exact absurd h.symm γ.2.1
    · exact absurd h β.2.1
    · exact congrArg some (Subtype.ext h)
  have top' : ⨆ o, W o = ⊤ := by
    rw [eq_top_iff, ← top]
    refine iSup_le fun θ => ?_
    by_cases z : θ = 0
    · exact le_iSup_of_le none (by rw [z]; exact le_rfl)
    by_cases b : rootSpace H θ = ⊥
    · rw [b]; exact bot_le
    · exact le_iSup_of_le (some ⟨θ, z, b⟩) le_rfl
  have int := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind' top'
  let T := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) int
  rw [← T.finrank_eq, finrank_directSum, Fintype.sum_option]
  congr 1
  · change finrank ℂ (rootSpace H 0) = _
    rw [zero_space hL hH]; rfl
  · have dm (β : roots H) : finrank ℂ (W (some β)) = 1 := dim_one hL hH β.2
    simp only [dm]
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
end One

section Eight
open RootSystems.Shared
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → ι → ℤ}
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : Set E} {v : E}

/-- Step 8: a semisimple `L` with the root system `Φ` is isomorphic to `L(Φ)`. -/
theorem iso_serre {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {H : LieSubalgebra ℂ L} (hL : NoSolvable L) (hH : IsMaxToral H) (rs : IsRootSystem Φ)
    (reg : Regular Φ v) (a : ι ≃ RootSystems.Shared.simple Φ v)
    (hn : ∀ i j, n (a i : E) (a j : E) = C i j) (hr : HasRoots hL hH Φ) :
    Nonempty (Presentation.Serre C ≃ₗ⁅ℂ⁆ L) := by
  let _ := (core hL hH).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Roots.E H) := InnerProductSpace.ofCore (core hL hH).toCore
  let Φ' : Set (Roots.E H) := {x | (x : Dual ℂ H) ∈ roots H}
  obtain ⟨rs', hn'⟩ := rootSystem hL hH
  have : FiniteDimensional ℝ (Roots.E H) := FiniteDimensional.span_of_finite ℝ (roots_finite hH.1)
  obtain ⟨φ, im, pn⟩ := hr
  have im : φ '' Φ = Φ' := im
  obtain ⟨v', reg', -, sm⟩ := image_simple φ im reg
  let b : ι → Dual ℂ H := fun i => (φ (a i) : Dual ℂ H)
  have hs : IsSimpleSystem hL hH b (Subtype.val '' pos Φ' v') := by
    refine ⟨v', reg', rfl, fun i j h => a.injective (Subtype.ext (φ.injective (Subtype.ext h))), ?_⟩
    change _ = Subtype.val '' RootSystems.Shared.simple Φ' v'
    rw [sm]
    ext θ
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, ⟨a i, (a i).2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨i, hi⟩ := a.surjective ⟨x, hx⟩
      exact ⟨i, by change ((φ (a i) : Roots.E H) : Dual ℂ H) = _; rw [hi]⟩
  have hb := isBase hs
  have mt (i : ι) : (φ (a i) : Dual ℂ H) ∈ roots H := hb.sub (hb.mem i)
  have hC (i j : ι) : b i (cow hL hH (b j)) = C i j := by
    have h1 := hn' (φ (a j)) (φ (a i)) (mt j) (mt i)
    rw [pn _ (simple_subset (a j).2) _ (simple_subset (a i).2), hn] at h1
    rw [← h1]; norm_cast
  obtain ⟨e, f, g⟩ := exists_gen hL hH hb
  obtain ⟨rel, rel4⟩ := relations hL hH hb hC g
  obtain ⟨T, hT⟩ := (lift_rel rel.hh rel.ef rel.cross rel.he rel.hf).2 rel4
  -- the homomorphism is surjective, and the dimensions agree
  have sur : Function.Surjective T := by
    have : T.range = ⊤ := rel.gen _ fun i => ⟨⟨_, (hT i).1⟩, ⟨_, (hT i).2.1⟩⟩
    exact (LieHom.range_eq_top T).mp this
  obtain ⟨fin, dim⟩ := dimension rs reg a hn (rel_pres Set.subset_union_left) rel4_serre
    (indep_serre (isCartan rs reg a hn))
  have same : finrank ℂ (Presentation.Serre C) = finrank ℂ L := by
    rw [dim, finrank_eq hL hH]
    congr 1
    · let B : Basis ι ℂ (Dual ℂ H) := Basis.mk hb.indep hb.span.ge
      rw [← Subspace.dual_finrank_eq, finrank_eq_card_basis B]
    · rw [← Set.ncard_image_of_injective Φ φ.injective, im,
        ← Set.ncard_image_of_injective Φ' Subtype.val_injective]
      congr 1
      ext θ
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun h => ⟨⟨θ, Submodule.subset_span h⟩, h, rfl⟩⟩
  have inj : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (T : _ →ₗ[ℂ] L)) same).mpr sur
  exact ⟨LieEquiv.ofBijective T ⟨inj, sur⟩⟩
end Eight

open RootSystems.Shared in
/-- ring.lie-structure.serre.proof. `Presentation.Serre C` is the Lie algebra with the generators
`e_i`, `f_i`, `h_i` and the relations 1 to 4 for the matrix `C`; `Rel C e f h` are the relations 1
to 3 together with the fact that the `e_i` and `f_i` generate, and `Rel4 C e f` is relation 4. -/
theorem serre :
    -- (a)
    (∀ (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L)
      (hL : NoSolvable L) (hH : IsMaxToral H) (ι : Type) [Fintype ι] (a : ι → Dual ℂ H)
      (P : Set (Dual ℂ H)), IsSimpleSystem hL hH a P → ∀ e f : ι → L,
      IsGen a (fun i => cow hL hH (a i)) e f →
        ∃ C : ι → ι → ℤ, (∀ i j, a i (cow hL hH (a j)) = C i j) ∧
          Triangular.Rel C e f (fun i => (cow hL hH (a i) : L)) ∧ Rel4 C e f) ∧
    -- (b)
    (∀ (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : Set E) (v : E)
      (ι : Type) [Fintype ι] (a : ι ≃ RootSystems.Shared.simple Φ v) (C : ι → ι → ℤ),
      IsRootSystem Φ → Regular Φ v → (∀ i j, n (a i : E) (a j : E) = C i j) →
        ∃ _ : FiniteDimensional ℂ (Presentation.Serre C),
          finrank ℂ (Presentation.Serre C) = Fintype.card ι + Φ.ncard ∧
          LinearIndependent ℂ (fun i => cl (rel3 C ∪ rel4 C) (.h i)) ∧
          ∃ (hG : NoSolvable (Presentation.Serre C)) (H : LieSubalgebra ℂ (Presentation.Serre C))
            (hH : IsMaxToral H),
            H.toSubmodule = Submodule.span ℂ (Set.range fun i => cl (rel3 C ∪ rel4 C) (.h i)) ∧
            HasRoots hG hH Φ) ∧
    -- (c)
    (∀ (L L' : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieRing L']
      [LieAlgebra ℂ L'] [FiniteDimensional ℂ L'] (H : LieSubalgebra ℂ L) (H' : LieSubalgebra ℂ L')
      (hL : NoSolvable L) (hH : IsMaxToral H) (hL' : NoSolvable L') (hH' : IsMaxToral H')
      (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : Set E), IsRootSystem Φ →
      HasRoots hL hH Φ → HasRoots hL' hH' Φ → Nonempty (L ≃ₗ⁅ℂ⁆ L')) ∧
    ∀ (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : Set E), IsRootSystem Φ →
      ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℂ L) (_ : FiniteDimensional ℂ L)
        (H : LieSubalgebra ℂ L) (hL : NoSolvable L) (hH : IsMaxToral H), HasRoots hL hH Φ := by
  classical
  have matrix (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : Set E)
      (rs : IsRootSystem Φ) : ∃ (v : E) (r : ℕ) (a : Fin r ≃ RootSystems.Shared.simple Φ v)
        (C : Fin r → Fin r → ℤ), Regular Φ v ∧ ∀ i j, n (a i : E) (a j : E) = C i j := by
    obtain ⟨v, reg⟩ := rs.exists_regular
    let _ := (RootSystems.Simple.finite_simple (v := v) rs).fintype
    let a := (Fintype.equivFin (RootSystems.Shared.simple Φ v)).symm
    choose C hC using fun i j => rs.int _ (simple_subset (a j).2) _ (simple_subset (a i).2)
    exact ⟨v, _, a, C, reg, hC⟩
  have b (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : Set E) (v : E)
      (ι : Type) [Fintype ι] (a : ι ≃ RootSystems.Shared.simple Φ v) (C : ι → ι → ℤ)
      (rs : IsRootSystem Φ) (reg : Regular Φ v) (hn : ∀ i j, n (a i : E) (a j : E) = C i j) :
      ∃ _ : FiniteDimensional ℂ (Presentation.Serre C),
        finrank ℂ (Presentation.Serre C) = Fintype.card ι + Φ.ncard ∧
        LinearIndependent ℂ (fun i => cl (rel3 C ∪ rel4 C) (.h i)) ∧
        ∃ (hG : NoSolvable (Presentation.Serre C)) (H : LieSubalgebra ℂ (Presentation.Serre C))
          (hH : IsMaxToral H),
          H.toSubmodule = Submodule.span ℂ (Set.range fun i => cl (rel3 C ∪ rel4 C) (.h i)) ∧
          HasRoots hG hH Φ := by
    have hC := isCartan rs reg a hn
    have g := rel_pres (C := C) (R := rel3 C ∪ rel4 C) Set.subset_union_left
    have hi := indep_serre hC
    obtain ⟨fin, dim⟩ := dimension rs reg a hn g rel4_serre hi
    have hG := noSolvable rs reg a hn g rel4_serre hi
    have hT := maxToral rs reg a hn g
    exact ⟨fin, dim, hi, hG, _, hT, Triangular.Wt_zero hC.rows g,
      hasRoots rs reg a hn g rel4_serre hi hG hT⟩
  refine ⟨?_, b, ?_, ?_⟩
  · intro L _ _ _ H hL hH ι _ a P hs e f g
    have hb := isBase hs
    choose C hC using fun i j => reflect hL hH (hb.sub (hb.mem j)) (hb.sub (hb.mem i))
    exact ⟨C, fun i j => (hC i j).1, relations hL hH hb (fun i j => (hC i j).1) g⟩
  · intro L L' _ _ _ _ _ _ H H' hL hH hL' hH' E _ _ Φ rs h h'
    obtain ⟨v, r, a, C, reg, hn⟩ := matrix E Φ rs
    obtain ⟨S⟩ := iso_serre hL hH rs reg a hn h
    obtain ⟨T⟩ := iso_serre hL' hH' rs reg a hn h'
    exact ⟨S.symm.trans T⟩
  · intro E _ _ Φ rs
    obtain ⟨v, r, a, C, reg, hn⟩ := matrix E Φ rs
    obtain ⟨fin, -, -, hG, H, hH, -, hr⟩ := b E Φ v (Fin r) a C rs reg hn
    exact ⟨_, _, _, fin, H, hG, hH, hr⟩

end Arche.Lessons.LieStructure.Serre
