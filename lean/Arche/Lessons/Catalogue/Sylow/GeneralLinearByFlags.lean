import Arche.Lessons.Catalogue.Sylow.SharedS08Flags
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RepresentationTheory.Basic

/-!
# The Sylow `p`-subgroups of `GL_n(𝔽_q)`, second proof: a `p`-group fixes a flag

A `p`-group of matrices fixes a non-zero vector, and so a complete flag. The order of `GL_n(𝔽_q)` is
the number of the complete flags times the order of the stabiliser of one of them. No basis is
counted and no Sylow theorem is used.
-/

namespace Arche.Lessons.Catalogue.Sylow.GeneralLinearByFlags

open Matrix Module Subgroup SharedS08Flags

section Flags

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite V]

instance (L : Submodule F V) : Finite (V ⧸ L) :=
  Finite.of_surjective _ L.mkQ_surjective

theorem finrank_comap_mkQ (L : Submodule F V) (hL : finrank F L = 1) (M : Submodule F (V ⧸ L)) :
    finrank F (M.comap L.mkQ) = finrank F M + 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (L.mkQ.comp (M.comap L.mkQ).subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
    Submodule.map_comap_eq_of_surjective L.mkQ_surjective] at h1
  have h2 : L ≤ M.comap L.mkQ := fun x hx => by
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).2 hx]
    exact M.zero_mem
  rw [(Submodule.comapSubtypeEquivOfLe h2).finrank_eq, hL] at h1
  exact h1.symm

/-- A line `L` and a flag of `V / L` give a flag of `V` that begins with `L`. -/
def cons {n : ℕ} (L : Submodule F V) (hL : finrank F L = 1) (W : CompleteFlag F (V ⧸ L) n) :
    CompleteFlag F V (n + 1) where
  space := Fin.cons ⊥ fun j => (W.space j).comap L.mkQ
  mono := by
    intro i j
    refine Fin.cases (fun _ => ?_) (fun i => ?_) i
    · rw [Fin.cons_zero]
      exact bot_le
    · refine Fin.cases (fun h => ?_) (fun j h => ?_) j
      · exact absurd h (not_le.2 (Fin.succ_pos i))
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact Submodule.comap_mono (W.mono (Fin.succ_le_succ_iff.1 h))
  finrank_space := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.cons_zero, finrank_bot]
      rfl
    · rw [Fin.cons_succ, finrank_comap_mkQ L hL, W.finrank_space, Fin.val_succ]

theorem cons_zero {n : ℕ} (L : Submodule F V) (hL : finrank F L = 1) (W : CompleteFlag F (V ⧸ L) n) :
    (cons L hL W).space 0 = ⊥ := rfl

theorem cons_succ {n : ℕ} (L : Submodule F V) (hL : finrank F L = 1) (W : CompleteFlag F (V ⧸ L) n)
    (j : Fin (n + 1)) : (cons L hL W).space j.succ = (W.space j).comap L.mkQ := rfl

theorem space_zero {n : ℕ} (W : CompleteFlag F V n) : W.space 0 = ⊥ :=
  Submodule.finrank_eq_zero.1 (W.finrank_space 0)

/-- Every flag of `V` comes from its line `W₁` and one flag of `V / W₁`. -/
theorem cons_bijective (n : ℕ) : Function.Bijective
    (fun x : Σ L : {L : Submodule F V // finrank F L = 1}, CompleteFlag F (V ⧸ L.1) n =>
      cons x.1.1 x.1.2 x.2) := by
  have hone : ∀ (L : Submodule F V) (hL : finrank F L = 1) (W : CompleteFlag F (V ⧸ L) n),
      (cons L hL W).space (Fin.succ 0) = L := fun L hL W => by
    rw [cons_succ, space_zero, Submodule.comap_bot, Submodule.ker_mkQ]
  constructor
  · rintro ⟨⟨L, hL⟩, W⟩ ⟨⟨L', hL'⟩, W'⟩ h
    have h' : cons L hL W = cons L' hL' W' := h
    have h1 : L = L' := by rw [← hone L hL W, h', hone]
    subst h1
    have h2 : W = W' := CompleteFlag.ext (funext fun j =>
      Submodule.comap_injective_of_surjective L.mkQ_surjective (by
        change (W.space j).comap L.mkQ = (W'.space j).comap L.mkQ
        rw [← cons_succ L hL, ← cons_succ L hL, h']))
    rw [h2]
  · intro W
    have hL : finrank F (W.space (Fin.succ 0)) = 1 := W.finrank_space _
    have hle : ∀ j : Fin (n + 1), W.space (Fin.succ 0) ≤ W.space j.succ := fun j =>
      W.mono (Fin.succ_le_succ_iff.2 (Fin.zero_le j))
    have hcomap : ∀ j : Fin (n + 1), ((W.space j.succ).map (W.space (Fin.succ 0)).mkQ).comap
        (W.space (Fin.succ 0)).mkQ = W.space j.succ := fun j => by
      rw [Submodule.comap_map_mkQ, sup_eq_right.2 (hle j)]
    refine ⟨⟨⟨_, hL⟩,
      { space := fun j => (W.space j.succ).map (W.space (Fin.succ 0)).mkQ
        mono := fun i j h => Submodule.map_mono (W.mono (Fin.succ_le_succ_iff.2 h))
        finrank_space := fun j => by
          have h1 := finrank_comap_mkQ _ hL ((W.space j.succ).map (W.space (Fin.succ 0)).mkQ)
          rw [hcomap, W.finrank_space, Fin.val_succ] at h1
          exact (Nat.succ_injective h1).symm }⟩, CompleteFlag.ext (funext fun j => ?_)⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (space_zero W).symm
    · exact hcomap j

theorem finrank_quotient {n : ℕ} (hV : finrank F V = n + 1) (L : Submodule F V)
    (hL : finrank F L = 1) : finrank F (V ⧸ L) = n := by
  have := L.finrank_quotient_add_finrank
  omega

end Flags

/-- The flag of a space of dimension `0`. -/
def zeroFlag {F V : Type*} [Field F] [AddCommGroup V] [Module F V] : CompleteFlag F V 0 where
  space _ := ⊥
  mono _ _ _ := le_rfl
  finrank_space j := by rw [finrank_bot]; exact (Nat.lt_one_iff.1 j.2).symm

/-- The number of the complete flags of a space of dimension `n`. -/
theorem card_flag {F : Type*} [Field F] [Finite F] (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module F V] [Finite V], finrank F V = n →
      Nat.card (CompleteFlag F V n) =
        ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1) / (Nat.card F - 1) := by
  induction n with
  | zero =>
    intro V _ _ _ hV
    rw [Finset.prod_range_zero, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun W W' => CompleteFlag.ext (funext fun j => ?_)⟩, ⟨zeroFlag⟩⟩
    have : j = 0 := Fin.fin_one_eq_zero j
    rw [this, space_zero, space_zero]
  | succ n ih =>
    intro V _ _ _ hV
    have : Fintype {L : Submodule F V // finrank F L = 1} := Fintype.ofFinite _
    have h1 : ∀ L : {L : Submodule F V // finrank F L = 1}, Nat.card (CompleteFlag F (V ⧸ L.1) n) =
        ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1) / (Nat.card F - 1) :=
      fun L => ih (V ⧸ L.1) (finrank_quotient hV L.1 L.2)
    rw [← Nat.card_congr (Equiv.ofBijective _ (cons_bijective (F := F) (V := V) n)), Nat.card_sigma,
      Finset.sum_congr rfl fun L _ => h1 L,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.prod_range_succ, mul_comm]
    congr 1
    -- The lines: each holds `q - 1` of the `q ^ (n + 1) - 1` non-zero vectors.
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Projectivization.equivSubmodule F V),
      Projectivization.card'', Module.natCard_eq_pow_finrank (K := F), hV]

/-- Step 1: a `p`-group that acts linearly on a space over a finite field of characteristic `p`
fixes a complete flag. -/
theorem exists_fixed_flag {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {Q : Type*} [Group Q] (hQ : IsPGroup p Q) (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module F V] [Finite V] (_ : finrank F V = n)
      (ρ : Representation F Q V),
      ∃ W : CompleteFlag F V n, ∀ (g : Q) (j : Fin (n + 1)), ∀ v ∈ W.space j, ρ g v ∈ W.space j := by
  induction n with
  | zero =>
    intro V _ _ _ _ ρ
    refine ⟨zeroFlag, fun g j v hv => ?_⟩
    have hv' : v = 0 := hv
    rw [hv', map_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro V _ _ _ hV ρ
    let _ : MulAction Q V :=
      { smul := fun g v => ρ g v
        one_smul := fun v => by change ρ 1 v = v; rw [map_one]; rfl
        mul_smul := fun g h v => by change ρ (g * h) v = ρ g (ρ h v); rw [map_mul]; rfl }
    have hdvd : p ∣ Nat.card V := by
      rw [Module.natCard_eq_pow_finrank (K := F), hV]
      exact dvd_card.trans (dvd_pow_self _ (Nat.succ_ne_zero n))
    obtain ⟨v, hv, hv0⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hdvd
      (a := 0) (fun g => map_zero (ρ g))
    have hfix : ∀ g, ρ g v = v := hv
    have hL : finrank F (Submodule.span F {v}) = 1 := finrank_span_singleton hv0.symm
    have hinv : ∀ g, Submodule.span F {v} ≤ (Submodule.span F {v}).comap (ρ g) := fun g => by
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, hfix]
      exact Submodule.mem_span_singleton_self v
    obtain ⟨W, hW⟩ := ih (V ⧸ Submodule.span F {v}) (finrank_quotient hV _ hL)
      (ρ.quotient (Submodule.span F {v}) hinv)
    refine ⟨cons _ hL W, fun g j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · intro w hw
      have hw' : w = 0 := hw
      rw [hw', map_zero]
      exact Submodule.zero_mem _
    · intro w hw
      exact hW g j _ hw

variable {F : Type*} [Field F] {n : ℕ}

/-- Step 1 for matrices. -/
theorem exists_fixes [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {Q : Subgroup (GL (Fin n) F)} (hQ : IsPGroup p Q) : ∃ W, Fixes Q W := by
  let ρ : Representation F Q (Fin n → F) :=
    { toFun := fun g => mulVecLin g.1.1
      map_one' := mulVecLin_one
      map_mul' := fun g h => mulVecLin_mul g.1.1 h.1.1 }
  obtain ⟨W, hW⟩ := exists_fixed_flag hQ n (Fin n → F) (finrank_fin_fun F) ρ
  exact ⟨W, fun g hg => smul_eq_of_le fun j v hv => hW ⟨g, hg⟩ j v hv⟩

/-- Step 2: `U` fixes only the standard flag. A vector of `W_j` with a non-zero entry `m ≥ j` would
give `e_1, …, e_j` in `W_j`, by the matrices `1 + E_{l,m}`. -/
theorem fixes_only (W : CompleteFlag F (Fin n → F) n) (hW : Fixes (U F n) W) : W = std F n := by
  refine CompleteFlag.ext (funext fun j => ?_)
  change W.space j = stdSpace F n j
  have hj : j.val ≤ n := Nat.lt_succ_iff.1 j.2
  have hle : W.space j ≤ stdSpace F n j := by
    intro v hv
    refine mem_stdSpace.2 fun m hm => ?_
    by_contra h0
    have he : ∀ l : Fin n, l < m → (Pi.single l 1 : Fin n → F) ∈ W.space j := by
      intro l hl
      have hdet : (transvection l m (1 : F)).det ≠ 0 := by
        rw [det_transvection_of_ne l m hl.ne]
        exact one_ne_zero
      have hu : GeneralLinearGroup.mkOfDetNeZero _ hdet ∈ U F n := by
        constructor
        · intro a b hab
          change (1 + Matrix.single l m (1 : F)) a b = 0
          rw [Matrix.add_apply, Matrix.one_apply_ne hab.ne', zero_add]
          refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
          rintro ⟨rfl, rfl⟩
          exact lt_asymm hl hab
        · intro a
          change (1 + Matrix.single l m (1 : F)) a a = 1
          rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply_of_ne, add_zero]
          rintro ⟨rfl, h⟩
          exact hl.ne h.symm
      have h1 : transvection l m (1 : F) *ᵥ v ∈ W.space j := mulVec_mem_of_smul_eq (hW _ hu) j hv
      have h2 : transvection l m (1 : F) *ᵥ v = v + v m • Pi.single l 1 := by
        rw [transvection, add_mulVec, one_mulVec, single_mulVec, one_mul]
        congr 1
        funext a
        by_cases ha : a = l
        · subst ha; simp
        · simp [ha]
      rw [h2] at h1
      have h3 := (Submodule.add_mem_iff_right _ hv).1 h1
      exact (Submodule.smul_mem_iff _ h0).1 h3
    have h1 : stdSpace F n j ≤ W.space j := by
      rw [stdSpace, Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      have hl' : l.val < j.val := hl
      exact he l (Fin.lt_def.2 (lt_of_lt_of_le hl' hm))
    have h2 := Submodule.eq_of_le_of_finrank_eq h1 (by rw [finrank_stdSpace hj, W.finrank_space])
    rw [← h2] at hv
    exact h0 (mem_stdSpace.1 hv m hm)
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_stdSpace hj, W.finrank_space])

/-- Step 3: the order of `GL_n(𝔽_q)` is the number of the flags times `|B|`. -/
theorem card_GL [Finite F] : Nat.card (GL (Fin n) F) =
    Nat.card F ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1) := by
  have h1 : MulAction.stabilizer (GL (Fin n) F) (std F n) = B F n := by
    ext g
    exact smul_std_iff
  have h2 : MulAction.orbit (GL (Fin n) F) (std F n) = Set.univ :=
    Set.eq_univ_of_forall fun W => exists_smul_std W
  have h3 := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (GL (Fin n) F) (std F n))
  rw [Nat.card_prod, h1, h2, Nat.card_univ, card_flag n _ (finrank_fin_fun F), card_B] at h3
  rw [← h3, ← mul_assoc, mul_comm]
  congr 1
  rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Nat.div_mul_cancel ?_
  simpa using Nat.sub_dvd_pow_sub_pow (Nat.card F) 1 (i + 1)

/-- Steps 4 and 5: every Sylow `p`-subgroup is a conjugate of `U`, by the flag that it fixes. -/
theorem exists_conj [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p] (S : Sylow p (GL (Fin n) F))
    (hS : (S : Subgroup _) = U F n) (P : Sylow p (GL (Fin n) F)) :
    ∃ g : GL (Fin n) F, P = g • S := by
  obtain ⟨W, hW⟩ := exists_fixes (p := p) P.isPGroup
  obtain ⟨g, rfl⟩ := exists_smul_std W
  refine ⟨g, ?_⟩
  have h1 : Fixes ((g⁻¹ • P : Sylow p _) : Subgroup (GL (Fin n) F)) (std F n) := by
    rw [fixes_smul, inv_inv]
    exact hW
  have h2 : ((g⁻¹ • P : Sylow p _) : Subgroup (GL (Fin n) F)) ≤ U F n :=
    le_U_of_le_B (g⁻¹ • P).isPGroup fun x hx => smul_std_iff.1 (h1 x hx)
  have h3 : g⁻¹ • P = S :=
    Sylow.ext ((g⁻¹ • P).maximal_isPGroup.eq_of_ge S.isPGroup (hS ▸ h2)).symm
  rw [← h3, smul_inv_smul]

/-- Atom: `grp.sylow.sylow-of-gl.proof-flag-stabiliser`. -/
theorem sylow_of_gl (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p] (n : ℕ) :
    SylowOfGL F n p := by
  obtain ⟨S, hS⟩ := exists_sylow_U (F := F) (n := n) (p := p) card_GL
  obtain ⟨h1, φ, h2, h3⟩ := flags_of_sylow S hS (exists_conj S hS) fixes_only
  have hflags := card_flag n (Fin n → F) (finrank_fin_fun F)
  have hcount : Nat.card (Sylow p (GL (Fin n) F)) =
      ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1) / (Nat.card F - 1) :=
    (Nat.card_congr φ).trans hflags
  -- `h` normalises `U` exactly when it fixes the flag of `U`.
  have hnorm : normalizer (U F n : Set (GL (Fin n) F)) = B F n := by
    have h4 : φ S = std F n := fixes_only _ (hS ▸ h2 S)
    ext h
    rw [← smul_std_iff, ← h4, ← h3, φ.apply_eq_iff_eq, Sylow.smul_eq_iff_mem_normalizer, ← hS]
    rfl
  exact
    { card_GL := card_GL
      not_dvd := not_dvd_prod
      card_U := card_U
      sylow_U := ⟨S, hS⟩
      normalizer_U := hnorm
      fixes_one := h1
      U_fixes := U_fixes_std
      bijection := ⟨φ, h2, h3⟩
      card_sylow := hcount
      card_sylow_sum := hcount.trans (Finset.prod_congr rfl fun i _ => quotient_eq_sum i)
      card_flags := (Nat.card_congr φ).symm }

end Arche.Lessons.Catalogue.Sylow.GeneralLinearByFlags
