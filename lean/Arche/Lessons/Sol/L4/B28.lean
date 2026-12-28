import Mathlib
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Classes
import Arche.Lessons.Catalogue.Sylow.GeneralLinearByOrder

/-!
Certificates for the solutions of the exercises `x.grp.linear.order-of-gl.10` to `.17`.
-/

namespace Arche.Lessons.Sol.L4.B28

open Matrix Module

/-! ### Exercise 10: automorphisms of `C₃ × C₃` -/

abbrev C3C3 := Multiplicative (ZMod 3) × Multiplicative (ZMod 3)

def rot : MulAut C3C3 where
  toFun x := (x.2⁻¹, x.1)
  invFun x := (x.2, x.1⁻¹)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by simp [mul_comm]

/-- `x.grp.linear.order-of-gl.10.solution` -/
theorem automorphisms_c3c3 :
    (∃ φ : MulAut C3C3, orderOf φ = 2 ∧ Nat.card {x : C3C3 // φ x = x} = 3) ∧
    (∀ φ : MulAut C3C3, orderOf φ = 3 → 3 ≤ Nat.card {x : C3C3 // φ x = x}) ∧
    (¬ ∃ φ : MulAut C3C3, orderOf φ = 3 ∧ ∀ x, φ x = x → x = 1) ∧
    (∃ φ : MulAut C3C3, orderOf φ = 4 ∧ ∀ x, φ x = x → x = 1) ∧
    (Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 3) // A * A = 1 ∧ A ≠ 1 ∧ A ≠ -1} = 12) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) (ZMod 3), A * A = 1 → A ≠ 1 → A ≠ -1 →
      Nat.card {v : Fin 2 → ZMod 3 // A *ᵥ v = v} = 3) := by
  have three : ∀ φ : MulAut C3C3, orderOf φ = 3 → 3 ≤ Nat.card {x : C3C3 // φ x = x} := by
    intro φ hφ
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hP : IsPGroup 3 (Subgroup.zpowers φ) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hφ, pow_one])
    have h := hP.card_modEq_card_fixedPoints C3C3
    have e : MulAction.fixedPoints (Subgroup.zpowers φ) C3C3 ≃ {x : C3C3 // φ x = x} := by
      refine Equiv.subtypeEquivRight fun x => ?_
      constructor
      · intro hx
        exact hx ⟨φ, Subgroup.mem_zpowers φ⟩
      · rintro hx ⟨ψ, hψ⟩
        have : Subgroup.zpowers φ ≤ MulAction.stabilizer (MulAut C3C3) x :=
          Subgroup.zpowers_le.2 hx
        exact this hψ
    rw [Nat.card_congr e] at h
    have h9 : Nat.card C3C3 = 9 := by
      rw [Nat.card_eq_fintype_card]; rfl
    rw [h9] at h
    have pos : 0 < Nat.card {x : C3C3 // φ x = x} := by
      haveI : Nonempty {x : C3C3 // φ x = x} := ⟨⟨1, map_one φ⟩⟩
      exact Nat.card_pos
    have h0 : Nat.card {x : C3C3 // φ x = x} % 3 = 0 := by
      have := h.symm
      unfold Nat.ModEq at this
      omega
    omega
  refine ⟨?_, three, ?_, ?_, ?_, ?_⟩
  · refine ⟨(MulEquiv.refl _).prodCongr (MulEquiv.inv _), ?_, ?_⟩
    · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine orderOf_eq_prime ?_ ?_
      · refine MulEquiv.ext fun x => ?_
        rw [pow_two]
        change (x.1, (x.2⁻¹)⁻¹) = x
        rw [inv_inv]
      · intro h
        have := DFunLike.congr_fun h ((1 : Multiplicative (ZMod 3)), Multiplicative.ofAdd (1 : ZMod 3))
        revert this
        decide
    · rw [Nat.card_eq_fintype_card]
      decide
  · rintro ⟨φ, h3, hfix⟩
    have h := three φ h3
    have : Subsingleton {x : C3C3 // φ x = x} :=
      ⟨fun a b => Subtype.ext ((hfix _ a.2).trans (hfix _ b.2).symm)⟩
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  · refine ⟨rot, ?_, ?_⟩
    · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
      · intro h
        have := DFunLike.congr_fun h ((1 : Multiplicative (ZMod 3)), Multiplicative.ofAdd (1 : ZMod 3))
        revert this
        decide
      · refine MulEquiv.ext fun x => ?_
        change rot (rot (rot (rot x))) = x
        change (((x.1⁻¹)⁻¹), ((x.2⁻¹)⁻¹)) = x
        simp
    · change ∀ x : C3C3, (x.2⁻¹, x.1) = x → x = 1
      decide
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · simp only [Nat.card_eq_fintype_card]
    decide +kernel

/-! ### Exercise 11: ordering the lines of the count of `GL_n` -/

/-- `x.grp.linear.order-of-gl.11.solution` -/
theorem order_lines (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    -- line C
    ((∀ A : Matrix (Fin n) (Fin n) F, IsUnit A ↔ LinearIndependent F A.col) ∧
      Nat.card (GL (Fin n) F) =
        Nat.card {v : Fin n → (Fin n → F) // LinearIndependent F v}) ∧
    -- lines E and H
    (∀ i < n, ∀ v : Fin i → (Fin n → F), LinearIndependent F v → ∀ x,
      (LinearIndependent F (Fin.snoc v x : Fin (i + 1) → (Fin n → F)) ↔
        x ∉ Submodule.span F (Set.range v))) ∧
    -- lines A and D
    (∀ i < n, ∀ v : Fin i → (Fin n → F), LinearIndependent F v →
      finrank F (Submodule.span F (Set.range v)) = i ∧
      Nat.card (Submodule.span F (Set.range v)) = Fintype.card F ^ i ∧
      Nat.card {x // x ∉ Submodule.span F (Set.range v)}
        = Fintype.card F ^ n - Fintype.card F ^ i) ∧
    -- line G and the conclusion
    (Nat.card {v : Fin n → (Fin n → F) // LinearIndependent F v}
        = ∏ i : Fin n, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) ∧
      Nat.card (GL (Fin n) F) = ∏ i : Fin n, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ))) := by
  have G : Nat.card {v : Fin n → (Fin n → F) // LinearIndependent F v}
        = ∏ i : Fin n, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) := by
    have := card_linearIndependent (K := F) (V := Fin n → F) (k := n) (by simp)
    simpa using this
  have GL' := Matrix.card_GL_field (𝔽 := F) n
  refine ⟨⟨fun A => Matrix.linearIndependent_col_iff_isUnit.symm, GL'.trans G.symm⟩, ?_, ?_, G, GL'⟩
  · intro i _ v hv x
    rw [linearIndependent_finSnoc]
    simp [hv]
  · intro i _ v hv
    have h1 : finrank F (Submodule.span F (Set.range v)) = i := by
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    have h2 : Nat.card (Submodule.span F (Set.range v)) = Fintype.card F ^ i := by
      rw [Module.natCard_eq_pow_finrank (K := F), h1, Nat.card_eq_fintype_card]
    refine ⟨h1, h2, ?_⟩
    classical
    have h3 := Fintype.card_subtype_compl (fun x => x ∈ Submodule.span F (Set.range v))
    rw [Nat.card_eq_fintype_card, h3, ← Nat.card_eq_fintype_card (α := {x // _}), h2,
      Fintype.card_fun, Fintype.card_fin]

/-- `x.grp.linear.order-of-gl.11.solution`: line B is false and line F is true. -/
theorem order_lines_extra :
    (∃ v x : Fin 2 → ZMod 3, v ≠ 0 ∧ x ≠ 0 ∧ x ≠ v ∧ ¬ LinearIndependent (ZMod 3) ![v, x]) ∧
    ((2 ^ 2 - 1) * (2 ^ 2 - 2) = Nat.card (GL (Fin 2) (ZMod 2))) ∧
    ((3 ^ 2 - 1) * (3 ^ 2 - 2) = 56 ∧ Nat.card (GL (Fin 2) (ZMod 3)) = 48) ∧
    (∀ (F : Type) [Field F] [Fintype F] (n : ℕ),
      Function.Surjective (GeneralLinearGroup.det : GL (Fin (n + 1)) F →* Fˣ) ∧
      ∀ a b : Fˣ, Nat.card {g : GL (Fin (n + 1)) F // g.det = a}
        = Nat.card {g : GL (Fin (n + 1)) F // g.det = b}) := by
  refine ⟨⟨![1, 0], ![2, 0], by decide, by decide, by decide, ?_⟩, ?_, ⟨rfl, ?_⟩, ?_⟩
  · intro h
    have := (LinearIndependent.pair_iff.1 h) 1 1 (by decide)
    exact one_ne_zero this.1
  · rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_succ]
  · rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_succ]
  · intro F _ _ n
    have surj : Function.Surjective (GeneralLinearGroup.det : GL (Fin (n + 1)) F →* Fˣ) := by
      intro a
      have hd : (Matrix.diagonal (Function.update (1 : Fin (n + 1) → F) 0 (a : F))).det = a := by
        rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
        simp
      refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (by rw [hd]; exact a.ne_zero), ?_⟩
      exact Units.ext hd
    refine ⟨surj, fun a b => ?_⟩
    obtain ⟨c, hc⟩ := surj (b * a⁻¹)
    refine Nat.card_congr ((Equiv.mulLeft c).subtypeEquiv fun g => ?_)
    change _ ↔ GeneralLinearGroup.det (c * g) = b
    rw [map_mul, hc]
    constructor
    · intro h; rw [h]; exact inv_mul_cancel_right _ _
    · intro h
      exact mul_left_cancel (h.trans (inv_mul_cancel_right b a).symm)

/-! ### Exercise 12: complements of a subspace -/

/-- `x.grp.linear.order-of-gl.12.solution` -/
theorem complements (F : Type*) [Field F] [Fintype F] (V : Type*) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (n k : ℕ) (hn : finrank F V = n) (W : Submodule F V)
    (hk : finrank F W = k) :
    (∃ U₀ : Submodule F V, IsCompl W U₀) ∧
    (∀ U₀ : Submodule F V, IsCompl W U₀ →
      ∃ φ : (U₀ →ₗ[F] W) ≃ {U : Submodule F V // IsCompl W U},
        ∀ f, (φ f).1 = LinearMap.range (U₀.subtype + W.subtype ∘ₗ f)) ∧
    Nat.card {U : Submodule F V // IsCompl W U} = Fintype.card F ^ (k * (n - k)) := by
  have key : ∀ U₀ : Submodule F V, IsCompl W U₀ →
      (∃ φ : (U₀ →ₗ[F] W) ≃ {U : Submodule F V // IsCompl W U},
        ∀ f, (φ f).1 = LinearMap.range (U₀.subtype + W.subtype ∘ₗ f)) ∧
      Nat.card {U : Submodule F V // IsCompl W U} = Fintype.card F ^ (k * (n - k)) := by
    intro U₀ h0
    have hU : finrank F U₀ = n - k := by
      have := Submodule.finrank_add_eq_of_isCompl h0
      omega
    have inW : ∀ (u : U₀), (u : V) ∈ W → u = 0 := by
      intro u hu
      have : (u : V) ∈ W ⊓ U₀ := ⟨hu, u.2⟩
      rw [h0.inf_eq_bot] at this
      exact Subtype.ext ((Submodule.mem_bot F).1 this)
    have compl : ∀ f : U₀ →ₗ[F] W, IsCompl W (LinearMap.range (U₀.subtype + W.subtype ∘ₗ f)) := by
      intro f
      have inj : Function.Injective (U₀.subtype + W.subtype ∘ₗ f) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro u hu
        change (u : V) + (f u : V) = 0 at hu
        refine inW u ?_
        rw [eq_neg_of_add_eq_zero_left hu]
        exact W.neg_mem (f u).2
      have disj : Disjoint W (LinearMap.range (U₀.subtype + W.subtype ∘ₗ f)) := by
        rw [Submodule.disjoint_def]
        rintro x hx ⟨u, rfl⟩
        change (u : V) + (f u : V) ∈ W at hx
        have : u = 0 := inW u ((W.add_mem_iff_left (f u).2).1 hx)
        rw [this, map_zero]
      refine ⟨disj, ?_⟩
      rw [codisjoint_iff]
      apply Submodule.eq_top_of_finrank_eq
      have := Submodule.finrank_sup_add_finrank_inf_eq W
        (LinearMap.range (U₀.subtype + W.subtype ∘ₗ f))
      rw [disj.eq_bot, finrank_bot, LinearMap.finrank_range_of_inj inj, hU, hk] at this
      have h2 := Submodule.finrank_le W
      omega
    let Φ : (U₀ →ₗ[F] W) → {U : Submodule F V // IsCompl W U} := fun f => ⟨_, compl f⟩
    have Φinj : Function.Injective Φ := by
      intro f g h
      have h' : LinearMap.range (U₀.subtype + W.subtype ∘ₗ f)
          = LinearMap.range (U₀.subtype + W.subtype ∘ₗ g) := congrArg Subtype.val h
      refine LinearMap.ext fun u => ?_
      have : (u : V) + (f u : V) ∈ LinearMap.range (U₀.subtype + W.subtype ∘ₗ g) := by
        rw [← h']; exact ⟨u, rfl⟩
      obtain ⟨u', hu'⟩ := this
      change (u' : V) + (g u' : V) = (u : V) + (f u : V) at hu'
      have e : ((u - u' : U₀) : V) = (g u' : V) - (f u : V) := by
        rw [Submodule.coe_sub, sub_eq_sub_iff_add_eq_add, ← hu', add_comm]
      have : u - u' = 0 := inW _ (by rw [e]; exact W.sub_mem (g u').2 (f u).2)
      have huu : u = u' := sub_eq_zero.1 this
      subst huu
      exact Subtype.ext (add_left_cancel hu').symm
    -- the number of complements, through the projections onto `W`
    let E : {f : V →ₗ[F] W // ∀ x : W, f x = x} ≃ (U₀ →ₗ[F] W) :=
      { toFun := fun f => f.1 ∘ₗ U₀.subtype
        invFun := fun g => ⟨W.projectionOnto U₀ h0 + g ∘ₗ U₀.projectionOnto W h0.symm, fun x => by
          simp⟩
        left_inv := fun f => by
          refine Subtype.ext (LinearMap.ext fun x => ?_)
          have hx := Submodule.projection_add_projection_eq_self h0 x
          conv_rhs => rw [← hx]
          rw [map_add]
          change W.projectionOnto U₀ h0 x + f.1 (U₀.projectionOnto W h0.symm x : V)
            = f.1 (W.projectionOnto U₀ h0 x : V) + f.1 (U₀.projectionOnto W h0.symm x : V)
          rw [f.2]
        right_inv := fun g => by
          refine LinearMap.ext fun u => ?_
          simp }
    have hcard : Nat.card (U₀ →ₗ[F] W) = Fintype.card F ^ (k * (n - k)) := by
      rw [Module.natCard_eq_pow_finrank (K := F), Module.finrank_linearMap, hU, hk,
        Nat.card_eq_fintype_card, mul_comm]
    have hc : Nat.card {U : Submodule F V // IsCompl W U} = Nat.card (U₀ →ₗ[F] W) :=
      Nat.card_congr ((Submodule.isComplEquivProj W).trans E)
    haveI : Finite V := Module.finite_of_finite F
    have bij : Function.Bijective Φ :=
      (Nat.bijective_iff_injective_and_card Φ).2 ⟨Φinj, hc.symm⟩
    exact ⟨⟨Equiv.ofBijective Φ bij, fun f => rfl⟩, hc.trans hcard⟩
  obtain ⟨U₀, h0⟩ := Submodule.exists_isCompl W
  exact ⟨⟨U₀, h0⟩, fun U h => (key U h).1, (key U₀ h0).2⟩

/-- `x.grp.linear.order-of-gl.12.solution`, part (b). -/
theorem complements_plane (W : Submodule (ZMod 3) (Fin 4 → ZMod 3))
    (hW : finrank (ZMod 3) W = 2) :
    Nat.card {U : Submodule (ZMod 3) (Fin 4 → ZMod 3) // IsCompl W U} = 81 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := (complements (ZMod 3) (Fin 4 → ZMod 3) 4 2 (by simp) W hW).2.2
  simpa using this

/-! ### Exercise 13: `GL₂` over `ℤ/4`, `ℤ/6`, `ℤ/9` -/

lemma card_mat (R : Type*) [Finite R] :
    Nat.card (Matrix (Fin 2) (Fin 2) R) = Nat.card R ^ 4 := by
  change Nat.card (Fin 2 → Fin 2 → R) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul]

lemma reduction {R S : Type*} [CommRing R] [CommRing S] [Finite R] [Finite S] (f : R →+* S)
    (hf : Function.Surjective f) (hu : ∀ a, IsUnit (f a) → IsUnit a) (N : ℕ)
    (hN : Nat.card R ^ 4 = Nat.card S ^ 4 * N) :
    (∀ B : Matrix (Fin 2) (Fin 2) S,
      Nat.card {A : Matrix (Fin 2) (Fin 2) R // f.mapMatrix A = B} = N) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) R, IsUnit A ↔ IsUnit (f.mapMatrix A)) ∧
    Nat.card (GL (Fin 2) R) = Nat.card (GL (Fin 2) S) * N := by
  let g := f.mapMatrix (m := Fin 2)
  have gs : Function.Surjective g := fun B => by
    choose h hh using hf
    exact ⟨B.map h, Matrix.ext fun i j => hh _⟩
  have fib : ∀ B, Nat.card {A // g A = B} = Nat.card g.toAddMonoidHom.ker := by
    intro B
    obtain ⟨A0, h0⟩ := gs B
    refine Nat.card_congr ((Equiv.subRight A0).subtypeEquiv fun A => ?_)
    change g A = B ↔ g (A - A0) = 0
    rw [map_sub, h0, sub_eq_zero]
  have hk : Nat.card g.toAddMonoidHom.ker = N := by
    have h := g.toAddMonoidHom.ker.card_mul_index
    rw [AddSubgroup.index_ker] at h
    have : g.toAddMonoidHom.range = ⊤ := AddMonoidHom.range_eq_top.2 gs
    rw [this, AddSubgroup.card_top, card_mat, card_mat, hN, mul_comm] at h
    have pos : 0 < Nat.card S ^ 4 := pow_pos Nat.card_pos _
    exact Nat.eq_of_mul_eq_mul_left pos h
  have unit : ∀ A, IsUnit A ↔ IsUnit (g A) := by
    intro A
    refine ⟨fun h => h.map g, fun h => ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
    apply hu
    rwa [RingHom.map_det]
  refine ⟨fun B => (fib B).trans hk, unit, ?_⟩
  have e1 : GL (Fin 2) R ≃ {A : Matrix (Fin 2) (Fin 2) R // IsUnit A} :=
    { toFun := fun u => ⟨u.1, u.isUnit⟩
      invFun := fun A => A.2.unit
      left_inv := fun u => Units.ext rfl
      right_inv := fun A => rfl }
  have e2 : {A : Matrix (Fin 2) (Fin 2) R // IsUnit A} ≃
      Σ B : GL (Fin 2) S, {A // g A = B.1} :=
    { toFun := fun A => ⟨((unit _).1 A.2).unit, A.1, rfl⟩
      invFun := fun x => ⟨x.2.1, (unit _).2 (x.2.2.symm ▸ x.1.isUnit)⟩
      left_inv := fun A => rfl
      right_inv := fun x => by
        obtain ⟨B, A, h⟩ := x
        have hB : ((unit A).1 ((unit A).2 (by rw [h]; exact B.isUnit))).unit = B := Units.ext h
        refine Sigma.ext hB ?_
        exact (Subtype.heq_iff_coe_eq fun x =>
          iff_of_eq (congrArg (fun C : GL (Fin 2) S => g x = C.1) hB)).2 rfl }
  haveI := Fintype.ofFinite (GL (Fin 2) S)
  rw [Nat.card_congr (e1.trans e2), Nat.card_sigma]
  simp only [fib, hk]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card (α := GL (Fin 2) S)]

lemma card_gl2_two : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
  rw [Matrix.card_GL_field]; simp [Fin.prod_univ_succ]

lemma card_gl2_three : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Matrix.card_GL_field]; simp [Fin.prod_univ_succ]

/-- `x.grp.linear.order-of-gl.13.solution` -/
theorem gl2_residues :
    (∀ (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 2) R), IsUnit A ↔ IsUnit A.det) ∧
    Nat.card (GL (Fin 2) (ZMod 4)) = 96 ∧
    Nat.card (GL (Fin 2) (ZMod 6)) = 288 ∧
    Nat.card (GL (Fin 2) (ZMod 9)) = 3888 ∧
    Nonempty (GL (Fin 2) (ZMod 6) ≃* GL (Fin 2) (ZMod 2) × GL (Fin 2) (ZMod 3)) ∧
    ((4 ^ 2 - 1) * (4 ^ 2 - 4) = 180 ∧ (6 ^ 2 - 1) * (6 ^ 2 - 6) = 1050 ∧
      (9 ^ 2 - 1) * (9 ^ 2 - 9) = 5760) := by
  have h4 : Nat.card (GL (Fin 2) (ZMod 4)) = 96 := by
    have h := (reduction (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2))
      (ZMod.castHom_surjective _) (fun a ha => by
        rw [isUnit_iff_exists_inv] at ha ⊢
        revert ha; revert a; decide) 16 (by simp)).2.2
    rw [h, card_gl2_two]
  have h9 : Nat.card (GL (Fin 2) (ZMod 9)) = 3888 := by
    have h := (reduction (ZMod.castHom (show 3 ∣ 9 by norm_num) (ZMod 3))
      (ZMod.castHom_surjective _) (fun a ha => by
        rw [isUnit_iff_exists_inv] at ha ⊢
        revert ha; revert a; decide) 81 (by simp)).2.2
    rw [h, card_gl2_three]
  let m : Matrix (Fin 2) (Fin 2) (ZMod 2 × ZMod 3) ≃*
      Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    { toFun := fun A => ((RingHom.fst _ _).mapMatrix A, (RingHom.snd _ _).mapMatrix A)
      invFun := fun B => Matrix.of fun i j => (B.1 i j, B.2 i j)
      left_inv := fun A => Matrix.ext fun i j => rfl
      right_inv := fun B => Prod.ext (Matrix.ext fun i j => rfl) (Matrix.ext fun i j => rfl)
      map_mul' := fun A B => by simp only [map_mul]; rfl }
  let e : GL (Fin 2) (ZMod 6) ≃* GL (Fin 2) (ZMod 2) × GL (Fin 2) (ZMod 3) :=
    (Units.mapEquiv (ZMod.chineseRemainder (show Nat.Coprime 2 3 by norm_num)).mapMatrix.toMulEquiv).trans
      ((Units.mapEquiv m).trans MulEquiv.prodUnits)
  refine ⟨fun R _ A => Matrix.isUnit_iff_isUnit_det A, h4, ?_, h9, ⟨e⟩, by norm_num⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, card_gl2_two, card_gl2_three]

/-- `x.grp.linear.order-of-gl.13.solution`: the fibres of the two reductions. -/
theorem gl2_residues_fibres :
    (∀ B : Matrix (Fin 2) (Fin 2) (ZMod 2), Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 4) //
      (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).mapMatrix A = B} = 16) ∧
    (∀ B : Matrix (Fin 2) (Fin 2) (ZMod 3), Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 9) //
      (ZMod.castHom (show 3 ∣ 9 by norm_num) (ZMod 3)).mapMatrix A = B} = 81) := by
  refine ⟨(reduction _ (ZMod.castHom_surjective _) (fun a ha => ?_) 16 (by simp)).1,
    (reduction _ (ZMod.castHom_surjective _) (fun a ha => ?_) 81 (by simp)).1⟩
  · rw [isUnit_iff_exists_inv] at ha ⊢
    revert ha; revert a; decide
  · rw [isUnit_iff_exists_inv] at ha ⊢
    revert ha; revert a; decide

/-! ### Exercise 14: elements of orders 7 and 5 over `𝔽₂` -/

abbrev Cm : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0,0,1; 1,0,1; 0,1,0]
abbrev Dm : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0,0,0,1; 1,0,0,1; 0,1,0,1; 0,0,1,1]

def Cg : GL (Fin 3) (ZMod 2) := ⟨Cm, Cm ^ 6, by decide, by decide⟩
def Dg : GL (Fin 4) (ZMod 2) := ⟨Dm, Dm ^ 4, by decide +kernel, by decide +kernel⟩

/-- `x.grp.linear.order-of-gl.14.solution` -/
theorem smallest_degrees :
    IsLeast {n : ℕ | ∃ g : GL (Fin n) (ZMod 2), orderOf g = 7} 3 ∧
    IsLeast {n : ℕ | ∃ g : GL (Fin n) (ZMod 2), orderOf g = 5} 4 ∧
    (Cg.val = Cm ∧ orderOf Cg = 7) ∧ (Dg.val = Dm ∧ orderOf Dg = 5) ∧
    (Cm ^ 3 = Cm + 1 ∧ Cm ^ 6 = Cm ^ 2 + 1 ∧ Cm ^ 7 = 1) ∧
    (Dm ^ 4 + Dm ^ 3 + Dm ^ 2 + Dm + 1 = 0 ∧ Dm ^ 5 = 1) ∧
    (Nat.card (GL (Fin 1) (ZMod 2)) = 1 ∧ Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧
      Nat.card (GL (Fin 3) (ZMod 2)) = 168 ∧ Nat.card (GL (Fin 4) (ZMod 2)) = 20160) := by
  have c0 : Nat.card (GL (Fin 0) (ZMod 2)) = 1 := by
    rw [Matrix.card_GL_field]; simp
  have c1 : Nat.card (GL (Fin 1) (ZMod 2)) = 1 := by
    rw [Matrix.card_GL_field]; simp [Fin.prod_univ_succ]
  have c3 : Nat.card (GL (Fin 3) (ZMod 2)) = 168 := by
    rw [Matrix.card_GL_field]; simp [Fin.prod_univ_succ]
  have c4 : Nat.card (GL (Fin 4) (ZMod 2)) = 20160 := by
    rw [Matrix.card_GL_field]; simp [Fin.prod_univ_succ]
  have hC : orderOf Cg = 7 := by
    haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    refine orderOf_eq_prime (Units.ext ?_) (fun h => ?_)
    · rw [Units.val_pow_eq_pow_val]
      change Cm ^ 7 = 1
      decide
    · have : Cm = 1 := congrArg Units.val h
      revert this; decide
  have hD : orderOf Dg = 5 := by
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    refine orderOf_eq_prime (Units.ext ?_) (fun h => ?_)
    · rw [Units.val_pow_eq_pow_val]
      change Dm ^ 5 = 1
      decide +kernel
    · have : Dm = 1 := congrArg Units.val h
      revert this; decide
  refine ⟨⟨⟨Cg, hC⟩, ?_⟩, ⟨⟨Dg, hD⟩, ?_⟩, ⟨rfl, hC⟩, ⟨rfl, hD⟩,
    ⟨by decide, by decide, by decide⟩, ⟨by decide +kernel, by decide +kernel⟩,
    c1, card_gl2_two, c3, c4⟩
  · rintro n ⟨g, hg⟩
    by_contra h
    have hd := orderOf_dvd_natCard g
    rw [hg] at hd
    have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [c0] at hd; omega
    · rw [c1] at hd; omega
    · rw [card_gl2_two] at hd; omega
  · rintro n ⟨g, hg⟩
    by_contra h
    have hd := orderOf_dvd_natCard g
    rw [hg] at hd
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [c0] at hd; omega
    · rw [c1] at hd; omega
    · rw [card_gl2_two] at hd; omega
    · rw [c3] at hd; omega

/-- `x.grp.linear.order-of-gl.14.solution`: the permutation matrices of the two cycles. -/
theorem cycle_matrices :
    orderOf ((finRotate 5).permMatrix (ZMod 2)) = 5 ∧
    orderOf ((finRotate 7).permMatrix (ZMod 2)) = 7 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact ⟨orderOf_eq_prime (by decide +kernel) (by decide +kernel),
    orderOf_eq_prime (by decide +kernel) (by decide +kernel)⟩

/-! ### Exercise 15: commuting pairs -/

/-- `x.grp.linear.order-of-gl.15.solution` -/
theorem commuting_pairs (F : Type*) [Field F] [Finite F] (q : ℕ) (hq : Nat.card F = q) :
    (∀ (G : Type) [Group G] [Finite G],
      Nat.card {p : G × G // Commute p.1 p.2} = Nat.card (ConjClasses G) * Nat.card G) ∧
    Nat.card {p : GL (Fin 2) F × GL (Fin 2) F // Commute p.1 p.2}
      = (q ^ 2 - 1) * Nat.card (GL (Fin 2) F) ∧
    Nat.card {p : GL (Fin 2) F × GL (Fin 2) F // Commute p.1 p.2}
      = q * (q - 1) ^ 3 * (q + 1) ^ 2 ∧
    (Nat.card {p : GL (Fin 2) F × GL (Fin 2) F // Commute p.1 p.2} : ℚ)
        / (Nat.card (GL (Fin 2) F) : ℚ) ^ 2 = 1 / (q * (q - 1)) := by
  haveI : Fintype F := Fintype.ofFinite F
  have h2 : 2 ≤ q := hq ▸ Finite.one_lt_card (α := F)
  have hG : Nat.card (GL (Fin 2) F) = (q ^ 2 - 1) * (q ^ 2 - q) := by
    rw [Matrix.card_GL_field, ← Nat.card_eq_fintype_card, hq]
    simp [Fin.prod_univ_succ]
  have hP : Nat.card {p : GL (Fin 2) F × GL (Fin 2) F // Commute p.1 p.2}
      = (q ^ 2 - 1) * Nat.card (GL (Fin 2) F) := by
    rw [card_comm_eq_card_conjClasses_mul_card, TauCeti.card_conjClasses_GL2, hq]
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have a : (r + 2) ^ 2 - 1 = (r + 1) * (r + 3) := by
    apply Nat.sub_eq_of_eq_add; ring
  have b : (r + 2) ^ 2 - (r + 2) = (r + 2) * (r + 1) := by
    apply Nat.sub_eq_of_eq_add; ring
  have c : r + 2 - 1 = r + 1 := by omega
  refine ⟨fun G _ _ => card_comm_eq_card_conjClasses_mul_card G, hP, ?_, ?_⟩
  · rw [hP, hG, a, b, c]; ring
  · rw [hP, hG, a, b]
    push_cast
    have x1 : (r : ℚ) + 1 ≠ 0 := by positivity
    have x2 : (r : ℚ) + 2 ≠ 0 := by positivity
    have x3 : (r : ℚ) + 3 ≠ 0 := by positivity
    have x4 : (r : ℚ) + 2 - 1 ≠ 0 := by
      have : (r : ℚ) + 2 - 1 = r + 1 := by ring
      rw [this]; exact x1
    field_simp
    ring

/-- `x.grp.linear.order-of-gl.15.solution`: the direct check for `q = 2`. -/
theorem commuting_pairs_two :
    Nat.card {p : GL (Fin 2) (ZMod 2) × GL (Fin 2) (ZMod 2) // p.1 * p.2 = p.2 * p.1} = 18 ∧
    Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧
    Nat.card {y : GL (Fin 2) (ZMod 2) // 1 * y = y * 1} = 6 ∧
    Nat.card {x : GL (Fin 2) (ZMod 2) // x ≠ 1 ∧ x * x = 1} = 3 ∧
    (∀ x : GL (Fin 2) (ZMod 2), x ≠ 1 → x * x = 1 →
      Nat.card {y : GL (Fin 2) (ZMod 2) // x * y = y * x} = 2) ∧
    Nat.card {x : GL (Fin 2) (ZMod 2) // x ≠ 1 ∧ x * x * x = 1} = 2 ∧
    (∀ x : GL (Fin 2) (ZMod 2), x ≠ 1 → x * x * x = 1 →
      Nat.card {y : GL (Fin 2) (ZMod 2) // x * y = y * x} = 3) := by
  simp only [Nat.card_eq_fintype_card]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### Exercise 16: the Sylow subgroups of `GL_n` -/

open Arche.Lessons.Catalogue.Sylow.SharedS08Flags (U B)
open Arche.Lessons.Catalogue.Sylow

/-- `x.grp.linear.order-of-gl.16.solution`, part (a). -/
theorem unitriangular_sylow (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (n : ℕ) :
    Nat.card (U F n) = Nat.card F ^ (n * (n - 1) / 2) ∧
    (∃ m, Nat.card (U F n) = p ^ m ∧ p ^ m ∣ Nat.card (GL (Fin n) F) ∧
      ¬ p ^ (m + 1) ∣ Nat.card (GL (Fin n) F)) ∧
    ∃ S : Sylow p (GL (Fin n) F), (S : Subgroup (GL (Fin n) F)) = U F n := by
  have h := GeneralLinearByOrder.sylow_of_gl F p n
  refine ⟨h.card_U, ?_, h.sylow_U⟩
  haveI : Fintype F := Fintype.ofFinite F
  obtain ⟨e, hp, he⟩ := FiniteField.card F p
  have hU : Nat.card (U F n) = p ^ (e * (n * (n - 1) / 2)) := by
    rw [h.card_U, Nat.card_eq_fintype_card, he, pow_mul]
  have hG : Nat.card (GL (Fin n) F) = p ^ (e * (n * (n - 1) / 2))
      * ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1) := by
    rw [h.card_GL, pow_mul, ← he, ← Nat.card_eq_fintype_card]
  refine ⟨_, hU, hG ▸ dvd_mul_right _ _, fun hd => h.not_dvd ?_⟩
  rw [hG, pow_succ] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hd

/-- The vectors fixed by every element of a subgroup of `GL₂`. -/
def fixedSpace {F : Type*} [Field F] (P : Subgroup (GL (Fin 2) F)) :
    Submodule F (Fin 2 → F) where
  carrier := {v | ∀ g ∈ P, g.val *ᵥ v = v}
  zero_mem' := fun _ _ => mulVec_zero _
  add_mem' := fun a b g hg => by rw [mulVec_add, a g hg, b g hg]
  smul_mem' := fun c v hv g hg => by rw [mulVec_smul, hv g hg]

/-- `x.grp.linear.order-of-gl.16.solution`, part (b). -/
theorem sylow_lines (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    Nat.card (Sylow p (GL (Fin 2) F)) = Nat.card F + 1 ∧
    Subgroup.normalizer (U F 2 : Set (GL (Fin 2) F)) = B F 2 ∧
    Nat.card (B F 2) = (Nat.card F - 1) ^ 2 * Nat.card F ∧
    (∀ P : Sylow p (GL (Fin 2) F), finrank F (fixedSpace (P : Subgroup (GL (Fin 2) F))) = 1) ∧
    Function.Injective (fun P : Sylow p (GL (Fin 2) F) =>
      fixedSpace (P : Subgroup (GL (Fin 2) F))) ∧
    (∀ L : Submodule F (Fin 2 → F), finrank F L = 1 →
      ∃ P : Sylow p (GL (Fin 2) F), fixedSpace (P : Subgroup (GL (Fin 2) F)) = L) ∧
    (∀ (P : Sylow p (GL (Fin 2) F)) (L : Submodule F (Fin 2 → F)), finrank F L = 1 →
      (∀ g ∈ (P : Subgroup (GL (Fin 2) F)), ∀ v ∈ L, g.val *ᵥ v ∈ L) →
      L = fixedSpace (P : Subgroup (GL (Fin 2) F))) := by
  have h := GeneralLinearByOrder.sylow_of_gl F p 2
  obtain ⟨S, hS⟩ := h.sylow_U
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hcount : Nat.card (Sylow p (GL (Fin 2) F)) = Nat.card F + 1 := by
    rw [h.card_sylow_sum]
    simp [Finset.prod_range_succ, Finset.sum_range_succ, add_comm]
  -- the element with `x = 1`
  have hT : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by simp [det_fin_two]
  let t : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero _ hT
  have tv : t.val = !![1, 1; 0, 1] := rfl
  have tU : t ∈ U F 2 := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [tv]; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · rw [tv]; fin_cases i <;> simp
  let e1 : Fin 2 → F := ![1, 0]
  have he1 : e1 ≠ 0 := fun hh => one_ne_zero (congrFun hh 0)
  have vec : ∀ v : Fin 2 → F, v 1 = 0 → v = v 0 • e1 := by
    intro v hv
    ext i; fin_cases i <;> simp [e1, hv]
  have fixU : fixedSpace (U F 2) = F ∙ e1 := by
    refine le_antisymm (fun v hv => ?_) ?_
    · have h0 := congrFun (hv t tU) 0
      rw [tv] at h0
      simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
      rw [vec v h0]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      intro g hg
      ext i
      fin_cases i
      · simp [e1, mulVec, dotProduct, Fin.sum_univ_two, hg.2 0]
      · simp [e1, mulVec, dotProduct, Fin.sum_univ_two, hg.1 1 0 (by decide)]
  -- a line carried to itself by `U` is the first line
  have onlyU : ∀ L : Submodule F (Fin 2 → F), finrank F L = 1 →
      (∀ g ∈ U F 2, ∀ v ∈ L, g.val *ᵥ v ∈ L) → L = F ∙ e1 := by
    intro L hL hinv
    obtain ⟨⟨v, hvL⟩, hv0, hspan⟩ := finrank_eq_one_iff'.1 hL
    have hv1 : v 1 = 0 := by
      obtain ⟨c, hc⟩ := hspan ⟨t.val *ᵥ v, hinv t tU v hvL⟩
      have hc' : c • v = t.val *ᵥ v := congrArg Subtype.val hc
      rw [tv] at hc'
      have a := congrFun hc' 0
      have b := congrFun hc' 1
      simp [mulVec, dotProduct, Fin.sum_univ_two] at a b
      have b' : (c - 1) * v 1 = 0 := by linear_combination b
      rcases mul_eq_zero.1 b' with x | x
      · rw [sub_eq_zero.1 x, one_mul] at a
        exact left_eq_add.1 a
      · exact x
    have hv : v 0 ≠ 0 := by
      intro h0
      apply hv0
      refine Subtype.ext ?_
      change v = 0
      rw [vec v hv1, h0, zero_smul]
    have hle : F ∙ e1 ≤ L := by
      rw [Submodule.span_singleton_le_iff_mem]
      have : e1 = (v 0)⁻¹ • v := (eq_inv_smul_iff₀ hv).2 (vec v hv1).symm
      rw [this]
      exact L.smul_mem _ hvL
    exact (Submodule.eq_of_le_of_finrank_le hle (by rw [hL, finrank_span_singleton he1])).symm
  have inj : ∀ g : GL (Fin 2) F, Function.Injective (mulVecLin g.val) := fun g =>
    mulVec_injective_iff_isUnit.2 g.isUnit
  have fixConj : ∀ g : GL (Fin 2) F,
      fixedSpace ((g • S : Sylow p _) : Subgroup (GL (Fin 2) F))
        = (F ∙ e1).map (mulVecLin g.val) := by
    intro g
    have back : ∀ v : Fin 2 → F, g.val *ᵥ (g⁻¹.val *ᵥ v) = v := fun v => by
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    have fwd : ∀ v : Fin 2 → F, g⁻¹.val *ᵥ (g.val *ᵥ v) = v := fun v => by
      rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    have act : ∀ (u : GL (Fin 2) F) (v : Fin 2 → F),
        (g * u * g⁻¹).val *ᵥ v = g.val *ᵥ (u.val *ᵥ (g⁻¹.val *ᵥ v)) := fun u v => by
      rw [mulVec_mulVec, mulVec_mulVec, Units.val_mul, Units.val_mul]
    rw [← fixU]
    ext v
    constructor
    · intro hv
      refine ⟨g⁻¹.val *ᵥ v, fun u hu => ?_, back v⟩
      have hm : g * u * g⁻¹ ∈ ((g • S : Sylow p _) : Subgroup (GL (Fin 2) F)) :=
        ⟨u, by rw [hS]; exact hu, rfl⟩
      have := hv _ hm
      rw [act] at this
      have := congrArg (g⁻¹.val *ᵥ ·) this
      simpa only [fwd] using this
    · rintro ⟨w, hw, rfl⟩ x ⟨u, hu, rfl⟩
      change (g * u * g⁻¹).val *ᵥ (g.val *ᵥ w) = g.val *ᵥ w
      rw [act, fwd, hw u (by rw [hS] at hu; exact hu)]
  have conj : ∀ P : Sylow p (GL (Fin 2) F), ∃ g : GL (Fin 2) F, g • S = P := fun P =>
    MulAction.exists_smul_eq (GL (Fin 2) F) S P
  have rank : ∀ P : Sylow p (GL (Fin 2) F),
      finrank F (fixedSpace (P : Subgroup (GL (Fin 2) F))) = 1 := by
    intro P
    obtain ⟨g, rfl⟩ := conj P
    rw [fixConj, ← (Submodule.equivMapOfInjective _ (inj g) _).finrank_eq,
      finrank_span_singleton he1]
  have finj : Function.Injective (fun P : Sylow p (GL (Fin 2) F) =>
      fixedSpace (P : Subgroup (GL (Fin 2) F))) := by
    intro P Q hPQ
    obtain ⟨g, rfl⟩ := conj P
    obtain ⟨k, rfl⟩ := conj Q
    simp only [fixConj] at hPQ
    have hB : k⁻¹ * g ∈ B F 2 := by
      have mem : g.val *ᵥ e1 ∈ (F ∙ e1).map (mulVecLin k.val) := by
        rw [← hPQ]
        exact ⟨e1, Submodule.mem_span_singleton_self _, rfl⟩
      obtain ⟨w, hw, hw'⟩ := mem
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      change k.val *ᵥ (c • e1) = g.val *ᵥ e1 at hw'
      have := congrArg (k⁻¹.val *ᵥ ·) hw'
      simp only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at this
      have h10 := congrFun this 1
      simp [e1, mulVec, dotProduct, Fin.sum_univ_two] at h10
      intro i j hij
      have : i = 1 ∧ j = 0 := by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      obtain ⟨rfl, rfl⟩ := this
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h10.symm
    have hn : (k⁻¹ * g) • S = S := by
      rw [Sylow.smul_eq_iff_mem_normalizer]
      change k⁻¹ * g ∈ Subgroup.normalizer ((S : Subgroup (GL (Fin 2) F)) : Set (GL (Fin 2) F))
      rw [hS, h.normalizer_U]
      exact hB
    calc g • S = k • (k⁻¹ * g) • S := by rw [smul_smul, mul_inv_cancel_left]
      _ = k • S := by rw [hn]
  have surj : ∀ L : Submodule F (Fin 2 → F), finrank F L = 1 →
      ∃ P : Sylow p (GL (Fin 2) F), fixedSpace (P : Subgroup (GL (Fin 2) F)) = L := by
    intro L hL
    obtain ⟨⟨v, hvL⟩, hv0, -⟩ := finrank_eq_one_iff'.1 hL
    have hv : v ≠ 0 := fun hh => hv0 (Subtype.ext hh)
    have ex : ∃ g : GL (Fin 2) F, g.val *ᵥ e1 = v := by
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> simp [h0, h1])
        have hd : (!![0, 1; v 1, 0] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
          simp [det_fin_two, h1]
        refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hd, ?_⟩
        change !![0, 1; v 1, 0] *ᵥ e1 = v
        ext i; fin_cases i <;> simp [e1, mulVec, dotProduct, Fin.sum_univ_two, h0]
      · have hd : (!![v 0, 0; v 1, 1] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
          simp [det_fin_two, h0]
        refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hd, ?_⟩
        change !![v 0, 0; v 1, 1] *ᵥ e1 = v
        ext i; fin_cases i <;> simp [e1, mulVec, dotProduct, Fin.sum_univ_two]
    obtain ⟨g, hg⟩ := ex
    refine ⟨g • S, ?_⟩
    rw [fixConj, Submodule.map_span, Set.image_singleton, mulVecLin_apply, hg]
    exact Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).2 hvL) (by rw [hL, finrank_span_singleton hv])
  refine ⟨hcount, h.normalizer_U, ?_, rank, finj, surj, ?_⟩
  · have := SharedS08Flags.card_B (F := F) (n := 2)
    simpa using this
  · intro P L hL hinv
    obtain ⟨g, rfl⟩ := conj P
    have hL' : finrank F (L.map (mulVecLin g⁻¹.val)) = 1 := by
      rw [← (Submodule.equivMapOfInjective _ (inj g⁻¹) _).finrank_eq, hL]
    have key : L.map (mulVecLin g⁻¹.val) = F ∙ e1 := by
      refine onlyU _ hL' fun u hu w hw => ?_
      obtain ⟨v, hv, rfl⟩ := hw
      have hm : g * u * g⁻¹ ∈ ((g • S : Sylow p _) : Subgroup (GL (Fin 2) F)) :=
        ⟨u, by rw [hS]; exact hu, rfl⟩
      refine ⟨(g * u * g⁻¹).val *ᵥ v, hinv _ hm v hv, ?_⟩
      change g⁻¹.val *ᵥ ((g * u * g⁻¹).val *ᵥ v) = u.val *ᵥ (g⁻¹.val *ᵥ v)
      rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul,
        show g⁻¹ * (g * u * g⁻¹) = u * g⁻¹ by group]
    rw [fixConj, ← key, ← Submodule.map_comp, ← mulVecLin_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, mulVecLin_one, Submodule.map_id]

/-! ### Exercise 17: the involutions of `GL₂(𝔽_q)` -/

section Involutions

variable {F : Type*} [Field F]

lemma sq_one_iff (A : Matrix (Fin 2) (Fin 2) F) : A * A = 1 ↔
    A 0 0 * A 0 0 + A 0 1 * A 1 0 = 1 ∧ A 0 1 * (A 0 0 + A 1 1) = 0 ∧
    A 1 0 * (A 0 0 + A 1 1) = 0 ∧ A 1 0 * A 0 1 + A 1 1 * A 1 1 = 1 := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, one_apply_eq,
    ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, one_ne_zero]
  have e1 : A 0 0 * A 0 1 + A 0 1 * A 1 1 = A 0 1 * (A 0 0 + A 1 1) := by ring
  have e2 : A 1 0 * A 0 0 + A 1 1 * A 1 0 = A 1 0 * (A 0 0 + A 1 1) := by ring
  rw [e1, e2]
  tauto

def Tset (F : Type*) [Field F] := {x : F × F × F // x.1 * x.1 + x.2.1 * x.2.2 = 1}

lemma card_T [Finite F] : Nat.card (Tset F)
    = (Nat.card F - 1) * Nat.card F + Nat.card {a : F // a * a = 1} * Nat.card F := by
  classical
  haveI : Finite (Tset F) := Subtype.finite
  let e : Tset F ≃ (Fˣ × F) ⊕ ({a : F // a * a = 1} × F) :=
    { toFun := fun x =>
        if h : x.1.2.1 = 0 then
          Sum.inr (⟨x.1.1, by have := x.2; rwa [h, zero_mul, add_zero] at this⟩, x.1.2.2)
        else Sum.inl (Units.mk0 _ h, x.1.1)
      invFun := Sum.elim
        (fun y => ⟨(y.2, (y.1 : F), (1 - y.2 * y.2) / (y.1 : F)), by
          have := y.1.ne_zero
          field_simp
          ring⟩)
        (fun y => ⟨(y.1.1, 0, y.2), by rw [zero_mul, add_zero]; exact y.1.2⟩)
      left_inv := fun x => by
        obtain ⟨⟨a, b, c⟩, h⟩ := x
        by_cases hb : b = 0
        · simp only [dif_pos hb, Sum.elim_inr]
          exact Subtype.ext (Prod.ext rfl (Prod.ext hb.symm rfl))
        · simp only [hb, ↓reduceDIte, Sum.elim_inl, Units.val_mk0]
          refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
          change (1 - a * a) / b = c
          rw [div_eq_iff hb]
          linear_combination -h
      right_inv := fun y => by
        rcases y with ⟨u, a⟩ | ⟨⟨a, ha⟩, c⟩
        · exact (dif_neg u.ne_zero).trans (congrArg Sum.inl (Prod.ext (Units.ext rfl) rfl))
        · exact dif_pos rfl }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_units]

/-- The involutions are the square roots of `1` other than `1`. -/
lemma card_inv (g : GL (Fin 2) F) : orderOf g = 2 ↔ g.val * g.val = 1 ∧ g.val ≠ 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderOf_eq_prime_iff, pow_two, Ne, Units.ext_iff, Units.ext_iff]
  rfl

lemma card_roots [Finite F] :
    Nat.card {g : GL (Fin 2) F // orderOf g = 2}
      = Nat.card {A : Matrix (Fin 2) (Fin 2) F // A * A = 1} - 1 := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have e : {g : GL (Fin 2) F // orderOf g = 2} ≃
      {A : {A : Matrix (Fin 2) (Fin 2) F // A * A = 1} // ¬ A = ⟨1, one_mul 1⟩} :=
    { toFun := fun g => ⟨⟨g.1.val, ((card_inv _).1 g.2).1⟩,
        fun h => ((card_inv _).1 g.2).2 (congrArg Subtype.val h)⟩
      invFun := fun A => ⟨⟨A.1.1, A.1.1, A.1.2, A.1.2⟩,
        (card_inv _).2 ⟨A.1.2, fun h => A.2 (Subtype.ext h)⟩⟩
      left_inv := fun g => Subtype.ext (Units.ext rfl)
      right_inv := fun A => rfl }
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

lemma even_entries (h2 : (2 : F) = 0) (A : Matrix (Fin 2) (Fin 2) F) (h : A * A = 1) :
    A 1 1 = A 0 0 ∧ A 0 0 * A 0 0 + A 0 1 * A 1 0 = 1 := by
  obtain ⟨a, b, c, d⟩ := (sq_one_iff A).1 h
  refine ⟨?_, a⟩
  have neg : ∀ x : F, -x = x := fun x => by linear_combination (-x) * h2
  by_cases hs : A 0 0 + A 1 1 = 0
  · rw [eq_neg_of_add_eq_zero_right hs, neg]
  · have hb := (mul_eq_zero.1 b).resolve_right hs
    have hc := (mul_eq_zero.1 c).resolve_right hs
    rw [hb, hc, mul_zero, zero_add] at d
    rw [hb, zero_mul, add_zero] at a
    rcases mul_self_eq_one_iff.1 a with x | x <;> rcases mul_self_eq_one_iff.1 d with y | y <;>
      rw [x, y] <;> simp [neg]

lemma odd_entries (A : Matrix (Fin 2) (Fin 2) F) (h : A * A = 1) (h1 : A ≠ 1)
    (hm : A ≠ -1) : A 1 1 = - A 0 0 ∧ A 0 0 * A 0 0 + A 0 1 * A 1 0 = 1 := by
  obtain ⟨a, b, c, d⟩ := (sq_one_iff A).1 h
  refine ⟨?_, a⟩
  by_cases hs : A 0 0 + A 1 1 = 0
  · exact eq_neg_of_add_eq_zero_right hs
  · have hb := (mul_eq_zero.1 b).resolve_right hs
    have hc := (mul_eq_zero.1 c).resolve_right hs
    rw [hb, hc, mul_zero, zero_add] at d
    rw [hb, zero_mul, add_zero] at a
    rcases mul_self_eq_one_iff.1 a with x | x <;> rcases mul_self_eq_one_iff.1 d with y | y
    · exact absurd (by ext i j; fin_cases i <;> fin_cases j <;> simp [x, y, hb, hc]) h1
    · rw [x, y]
    · rw [x, y, neg_neg]
    · exact absurd (by ext i j; fin_cases i <;> fin_cases j <;> simp [x, y, hb, hc]) hm

lemma trace_zero_sq (A : Matrix (Fin 2) (Fin 2) F) (hd : A 1 1 = - A 0 0)
    (ha : A 0 0 * A 0 0 + A 0 1 * A 1 0 = 1) : A * A = 1 := by
  refine (sq_one_iff A).2 ⟨ha, by rw [hd]; ring, by rw [hd]; ring, ?_⟩
  rw [hd]; linear_combination ha

lemma card_odd [Finite F] (h2 : (2 : F) ≠ 0) :
    Nat.card {A : Matrix (Fin 2) (Fin 2) F // A * A = 1 ∧ A ≠ 1 ∧ A ≠ -1}
      = Nat.card F * (Nat.card F + 1) := by
  have h11 : (1 : F) ≠ -1 := fun h => h2 (by linear_combination h)
  have e : {A : Matrix (Fin 2) (Fin 2) F // A * A = 1 ∧ A ≠ 1 ∧ A ≠ -1} ≃ Tset F :=
    { toFun := fun A => ⟨(A.1 0 0, A.1 0 1, A.1 1 0), (odd_entries A.1 A.2.1 A.2.2.1 A.2.2.2).2⟩
      invFun := fun x => ⟨!![x.1.1, x.1.2.1; x.1.2.2, -x.1.1], by
        refine ⟨trace_zero_sq _ (by simp) (by simpa using x.2), fun h => ?_, fun h => ?_⟩
        · have a := congrFun (congrFun h 0) 0
          have d := congrFun (congrFun h 1) 1
          simp at a d
          rw [a] at d
          exact h11 d.symm
        · have a := congrFun (congrFun h 0) 0
          have d := congrFun (congrFun h 1) 1
          simp at a d
          exact h11 (d.symm.trans a)⟩
      left_inv := fun A => by
        have := (odd_entries A.1 A.2.1 A.2.2.1 A.2.2.2).1
        refine Subtype.ext ?_
        ext i j; fin_cases i <;> fin_cases j <;> simp [this]
      right_inv := fun x => by
        refine Subtype.ext ?_
        simp }
  have two : Nat.card {a : F // a * a = 1} = 2 := by
    classical
    have : {a : F | a * a = 1} = {1, -1} := by
      ext a; simp [mul_self_eq_one_iff]
    change Nat.card ({a : F | a * a = 1} : Set F) = 2
    rw [this, Nat.card_coe_set_eq, Set.ncard_pair h11]
  rw [Nat.card_congr e, card_T, two]
  have hq : 0 < Nat.card F := Nat.card_pos
  obtain ⟨r, hr⟩ : ∃ r, Nat.card F = r + 1 := ⟨Nat.card F - 1, by omega⟩
  rw [hr, Nat.add_sub_cancel]
  ring

lemma card_sq_odd [Finite F] (h2 : (2 : F) ≠ 0) :
    Nat.card {g : GL (Fin 2) F // orderOf g = 2} = Nat.card F ^ 2 + Nat.card F + 1 := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have h1m : (-1 : Matrix (Fin 2) (Fin 2) F) ≠ 1 := fun h => by
    have := congrFun (congrFun h 0) 0
    simp at this
    exact h2 (by linear_combination -this)
  let S : Finset (Matrix (Fin 2) (Fin 2) F) := Finset.univ.filter fun A => A * A = 1
  let T : Finset (Matrix (Fin 2) (Fin 2) F) :=
    Finset.univ.filter fun A => A * A = 1 ∧ A ≠ 1 ∧ A ≠ -1
  have split : S = insert 1 (insert (-1) T) := by
    ext A
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases a : A = 1
      · exact Or.inl a
      by_cases b : A = -1
      · exact Or.inr (Or.inl b)
      exact Or.inr (Or.inr ⟨h, a, b⟩)
    · rintro (rfl | rfl | h)
      · simp
      · simp
      · exact h.1
  have hS : Nat.card {A : Matrix (Fin 2) (Fin 2) F // A * A = 1} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hT : T.card = Nat.card F * (Nat.card F + 1) := by
    rw [← card_odd h2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_roots, hS, split, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hT]
  · have : Nat.card F * (Nat.card F + 1) = Nat.card F ^ 2 + Nat.card F := by ring
    omega
  · simp [T]
  · simp [T, Ne.symm h1m]

lemma card_sq_even [Finite F] (h2 : (2 : F) = 0) :
    Nat.card {g : GL (Fin 2) F // orderOf g = 2} = Nat.card F ^ 2 - 1 := by
  have neg : ∀ x : F, -x = x := fun x => by linear_combination (-x) * h2
  have e : {A : Matrix (Fin 2) (Fin 2) F // A * A = 1} ≃ Tset F :=
    { toFun := fun A => ⟨(A.1 0 0, A.1 0 1, A.1 1 0), (even_entries h2 A.1 A.2).2⟩
      invFun := fun x => ⟨!![x.1.1, x.1.2.1; x.1.2.2, x.1.1],
        trace_zero_sq _ (by simp [neg]) (by simpa using x.2)⟩
      left_inv := fun A => by
        have := (even_entries h2 A.1 A.2).1
        refine Subtype.ext ?_
        ext i j; fin_cases i <;> fin_cases j <;> simp [this]
      right_inv := fun x => by
        refine Subtype.ext ?_
        simp }
  have one : Nat.card {a : F // a * a = 1} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨1, one_mul 1⟩⟩⟩
    have key : ∀ x : F, x * x = 1 → x = 1 := fun x hx => by
      rcases mul_self_eq_one_iff.1 hx with h | h
      · exact h
      · rw [h, neg]
    rw [key _ a.2, key _ b.2]
  rw [card_roots, Nat.card_congr e, card_T, one]
  have hq : 0 < Nat.card F := Nat.card_pos
  obtain ⟨r, hr⟩ : ∃ r, Nat.card F = r + 1 := ⟨Nat.card F - 1, by omega⟩
  rw [hr, Nat.add_sub_cancel]
  congr 1
  ring

/-- `x.grp.linear.order-of-gl.17.solution`: the count. -/
theorem involutions_count (F : Type*) [Field F] [Finite F] :
    (Odd (Nat.card F) → Nat.card {g : GL (Fin 2) F // orderOf g = 2}
      = Nat.card F ^ 2 + Nat.card F + 1) ∧
    (Even (Nat.card F) → Nat.card {g : GL (Fin 2) F // orderOf g = 2} = Nat.card F ^ 2 - 1) := by
  haveI : Fintype F := Fintype.ofFinite F
  have char : (2 : F) = 0 ↔ Even (Nat.card F) := by
    rw [Nat.card_eq_fintype_card, Nat.even_iff, ← FiniteField.even_card_iff_char_two]
    constructor
    · intro h
      exact CharP.ringChar_of_prime_eq_zero Nat.prime_two (by exact_mod_cast h)
    · intro h
      have := ringChar.Nat.cast_ringChar (R := F)
      rw [h] at this
      exact_mod_cast this
  refine ⟨fun h => card_sq_odd fun h0 => ?_, fun h => card_sq_even (char.2 h)⟩
  exact Nat.not_even_iff_odd.2 h (char.1 h0)

/-- `x.grp.linear.order-of-gl.17.solution`: the classes of involutions for odd `q`, and the
involutions of `SL₂`. -/
theorem involutions_odd (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) :
    (∃ d t : GL (Fin 2) F, d.val = !![1, 0; 0, -1] ∧ t.val = -1 ∧ orderOf d = 2 ∧ orderOf t = 2 ∧
      ¬ IsConj t d ∧ (∀ g, IsConj g t ↔ g = t) ∧
      (∀ g : GL (Fin 2) F, orderOf g = 2 → g = t ∨ IsConj d g) ∧
      Nat.card {g : GL (Fin 2) F // IsConj d g} = Nat.card F * (Nat.card F + 1)) ∧
    (∀ g : SpecialLinearGroup (Fin 2) F, orderOf g = 2 ↔ g.val = -1) := by
  have h11 : (1 : F) ≠ -1 := fun h => h2 (by linear_combination h)
  have h1m : (-1 : Matrix (Fin 2) (Fin 2) F) ≠ 1 := fun h => by
    have := congrFun (congrFun h 0) 0
    simp at this
    exact h11 this.symm
  have hd : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by simp [det_fin_two]
  have ht : (-1 : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by simp [det_fin_two]
  let d : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero _ hd
  let t : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero _ ht
  have dv : d.val = !![1, 0; 0, -1] := rfl
  have tv : t.val = -1 := rfl
  have central : ∀ c : GL (Fin 2) F, c * t * c⁻¹ = t := fun c => by
    have : c * t = t * c := Units.ext (by
      rw [Units.val_mul, Units.val_mul, tv, mul_neg_one, neg_one_mul])
    rw [this, mul_inv_cancel_right]
  have ne_of : ∀ g : GL (Fin 2) F, IsConj d g → g.val ≠ 1 ∧ g.val ≠ -1 := by
    intro g hg
    obtain ⟨c, hc⟩ := isConj_iff.1 hg
    have back : d = c⁻¹ * g * c := by rw [← hc]; group
    constructor
    · intro h
      have : g = 1 := Units.ext h
      rw [this, mul_one, inv_mul_cancel] at back
      have := congrArg (fun u : GL (Fin 2) F => u.val 1 1) back
      simp [dv] at this
      exact h11 this.symm
    · intro h
      have : g = t := Units.ext (h.trans tv.symm)
      have e : c⁻¹ * t * c = t := by
        have := central c⁻¹
        rwa [inv_inv] at this
      rw [this, e] at back
      have := congrArg (fun u : GL (Fin 2) F => u.val 0 0) back
      simp [dv, tv] at this
      exact h11 this
  have sq_of : ∀ g : GL (Fin 2) F, IsConj d g → g.val * g.val = 1 := by
    intro g hg
    obtain ⟨c, hc⟩ := isConj_iff.1 hg
    have dd : d * d = 1 := Units.ext (by
      rw [Units.val_mul, dv]; ext i j; fin_cases i <;> fin_cases j <;> simp)
    have : g * g = 1 := by
      rw [← hc, show c * d * c⁻¹ * (c * d * c⁻¹) = c * (d * d) * c⁻¹ by group, dd, mul_one,
        mul_inv_cancel]
    exact congrArg Units.val this
  have conj : ∀ g : GL (Fin 2) F, g.val * g.val = 1 → g.val ≠ 1 → g.val ≠ -1 → IsConj d g := by
    intro g hg h1 hm
    obtain ⟨hdd, ha⟩ := odd_entries g.val hg h1 hm
    obtain ⟨a, b, c, hA⟩ : ∃ a b c : F, g.val = !![a, b; c, -a] :=
      ⟨g.val 0 0, g.val 0 1, g.val 1 0, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hdd]⟩
    rw [hA] at ha
    simp at ha
    have finish : ∀ P : Matrix (Fin 2) (Fin 2) F, P.det ≠ 0 →
        P * !![1, 0; 0, -1] = g.val * P → IsConj d g := by
      intro P hP h
      refine isConj_iff.2 ⟨GeneralLinearGroup.mkOfDetNeZero P hP, ?_⟩
      rw [mul_inv_eq_iff_eq_mul]
      exact Units.ext h
    by_cases hb : b ≠ 0
    · refine finish !![b, b; 1 - a, -1 - a] ?_ ?_
      · rw [det_fin_two_of]
        have : b * (-1 - a) - b * (1 - a) = -(2 * b) := by ring
        rw [this, neg_ne_zero]
        exact mul_ne_zero h2 hb
      · rw [hA]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | ring1 | linear_combination ha | linear_combination -ha
    by_cases hc : c ≠ 0
    · refine finish !![1 + a, a - 1; c, c] ?_ ?_
      · rw [det_fin_two_of]
        have : (1 + a) * c - (a - 1) * c = 2 * c := by ring
        rw [this]
        exact mul_ne_zero h2 hc
      · rw [hA]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | ring1 | linear_combination ha | linear_combination -ha
    rw [not_not] at hb hc
    rw [hb, zero_mul, add_zero] at ha
    rcases mul_self_eq_one_iff.1 ha with x | x
    · refine finish 1 (by simp) ?_
      rw [hA, hb, hc, x, one_mul, mul_one]
    · refine finish !![0, 1; 1, 0] (by simp [det_fin_two_of]) ?_
      rw [hA, hb, hc, x]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have od : orderOf d = 2 := by
    have h := isConj_iff.2 ⟨(1 : GL (Fin 2) F), show 1 * d * 1⁻¹ = d by group⟩
    exact (card_inv d).2 ⟨sq_of d h, (ne_of d h).1⟩
  have ot : orderOf t = 2 := (card_inv t).2 ⟨by rw [tv]; simp, by rw [tv]; exact h1m⟩
  refine ⟨⟨d, t, dv, tv, od, ot, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    exact (ne_of t h.symm).2 tv
  · intro g
    constructor
    · intro h
      obtain ⟨c, hc⟩ := isConj_iff.1 h.symm
      rw [← hc, central]
    · rintro rfl
      exact IsConj.refl _
  · intro g hg
    obtain ⟨a, b⟩ := (card_inv g).1 hg
    by_cases hm : g.val = -1
    · exact Or.inl (Units.ext (hm.trans tv.symm))
    · exact Or.inr (conj g a b hm)
  · rw [← card_odd h2]
    refine Nat.card_congr
      { toFun := fun g => ⟨g.1.val, sq_of _ g.2, (ne_of _ g.2).1, (ne_of _ g.2).2⟩
        invFun := fun A => ⟨⟨A.1, A.1, A.2.1, A.2.1⟩, conj _ A.2.1 A.2.2.1 A.2.2.2⟩
        left_inv := fun g => Subtype.ext (Units.ext rfl)
        right_inv := fun A => rfl }
  · intro g
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [orderOf_eq_prime_iff, pow_two]
    constructor
    · rintro ⟨a, b⟩
      have a' : g.val * g.val = 1 := by
        have := congrArg Subtype.val a
        simpa using this
      have b' : g.val ≠ 1 := fun h => b (Subtype.ext h)
      by_contra hm
      obtain ⟨hdd, ha⟩ := odd_entries g.val a' b' hm
      have det := g.2
      rw [det_fin_two, hdd] at det
      exact h11 (by linear_combination -det - ha)
    · intro h
      refine ⟨Subtype.ext ?_, fun h' => ?_⟩
      · change g.val * g.val = 1
        rw [h]; simp
      · rw [h'] at h
        exact h1m h.symm

/-- `x.grp.linear.order-of-gl.17.solution`: the involutions for even `q`. -/
theorem involutions_even (F : Type*) [Field F] [Finite F] (h2 : (2 : F) = 0) :
    ∃ j : GL (Fin 2) F, j.val = !![1, 1; 0, 1] ∧ orderOf j = 2 ∧
      (∀ g : GL (Fin 2) F, orderOf g = 2 → IsConj j g ∧
        (g.val - 1) * (g.val - 1) = 0 ∧
        ¬ ∃ D : GL (Fin 2) F, IsConj D g ∧ D.val.IsDiag) := by
  have neg : ∀ x : F, -x = x := fun x => by linear_combination (-x) * h2
  have hj : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by simp [det_fin_two]
  let j : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero _ hj
  have jv : j.val = !![1, 1; 0, 1] := rfl
  have oj : orderOf j = 2 := by
    refine (card_inv j).2 ⟨?_, fun h => ?_⟩
    · rw [jv]
      ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination h2
    · have := congrFun (congrFun h 0) 1
      simp [jv] at this
  refine ⟨j, jv, oj, fun g hg => ?_⟩
  obtain ⟨sq, ne⟩ := (card_inv g).1 hg
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hdd, ha⟩ := even_entries h2 g.val sq
    obtain ⟨a, b, c, hA⟩ : ∃ a b c : F, g.val = !![a, b; c, a] :=
      ⟨g.val 0 0, g.val 0 1, g.val 1 0, by
        ext i k; fin_cases i <;> fin_cases k <;> simp [hdd]⟩
    rw [hA] at ha
    simp at ha
    have finish : ∀ P : Matrix (Fin 2) (Fin 2) F, P.det ≠ 0 →
        P * !![1, 1; 0, 1] = g.val * P → IsConj j g := by
      intro P hP h
      refine isConj_iff.2 ⟨GeneralLinearGroup.mkOfDetNeZero P hP, ?_⟩
      rw [mul_inv_eq_iff_eq_mul]
      exact Units.ext h
    by_cases hc : c ≠ 0
    · refine finish !![a - 1, 1; c, 0] ?_ ?_
      · rw [det_fin_two_of, mul_zero, one_mul, zero_sub, neg_ne_zero]; exact hc
      · rw [hA]
        ext i k; fin_cases i <;> fin_cases k <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first
            | ring1
            | linear_combination ha + (1 - a) * h2
            | linear_combination -ha + (a - 1) * h2
            | linear_combination (a * c - c) * h2
            | linear_combination (c - a * c) * h2
    by_cases hb : b ≠ 0
    · refine finish !![b, 0; a - 1, 1] ?_ ?_
      · rw [det_fin_two_of, mul_one, zero_mul, sub_zero]; exact hb
      · rw [hA]
        ext i k; fin_cases i <;> fin_cases k <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first
            | ring1
            | linear_combination ha + (1 - a) * h2
            | linear_combination -ha + (a - 1) * h2
            | linear_combination (a - 1) * h2
            | linear_combination (1 - a) * h2
            | linear_combination (b - a * b) * h2
            | linear_combination (a * b - b) * h2
    rw [not_not] at hb hc
    rw [hb, zero_mul, add_zero] at ha
    have a1 : a = 1 := by
      rcases mul_self_eq_one_iff.1 ha with h | h
      · exact h
      · rw [h, neg]
    refine absurd ?_ ne
    rw [hA, hb, hc, a1]
    ext i k; fin_cases i <;> fin_cases k <;> simp
  · have two : (2 : Matrix (Fin 2) (Fin 2) F) = 0 := by
      rw [← map_ofNat (algebraMap F (Matrix (Fin 2) (Fin 2) F)) 2, h2, map_zero]
    calc (g.val - 1) * (g.val - 1) = g.val * g.val - 2 * g.val + 1 := by noncomm_ring
      _ = 2 := by rw [sq, two, zero_mul, sub_zero, one_add_one_eq_two, two]
      _ = 0 := two
  · rintro ⟨D, hD, hdiag⟩
    obtain ⟨c, hc⟩ := isConj_iff.1 hD
    have DD : D * D = 1 := by
      have gg : g * g = 1 := Units.ext sq
      have : D = c⁻¹ * g * c := by rw [← hc]; group
      rw [this, show c⁻¹ * g * c * (c⁻¹ * g * c) = c⁻¹ * (g * g) * c by group, gg, mul_one,
        inv_mul_cancel]
    have D1 : D = 1 := by
      have key : ∀ x : F, x * x = 1 → x = 1 := fun x hx => by
        rcases mul_self_eq_one_iff.1 hx with h | h
        · exact h
        · rw [h, neg]
      have m : D.val * D.val = 1 := congrArg Units.val DD
      have z01 : D.val 0 1 = 0 := hdiag (by decide)
      have z10 : D.val 1 0 = 0 := hdiag (by decide)
      obtain ⟨p, -, -, q⟩ := (sq_one_iff _).1 m
      rw [z01, zero_mul, add_zero] at p
      rw [z10, zero_mul, zero_add] at q
      refine Units.ext ?_
      ext i k; fin_cases i <;> fin_cases k <;> simp [z01, z10, key _ p, key _ q]
    rw [D1, mul_one, mul_inv_cancel] at hc
    exact ne (by rw [← hc]; rfl)

end Involutions

/-- `x.grp.linear.order-of-gl.11.solution`: all parts together. -/
theorem order_of_gl_11_all :
    type_of% @order_lines ∧
    type_of% @order_lines_extra :=
  ⟨@order_lines, @order_lines_extra⟩

/-- `x.grp.linear.order-of-gl.12.solution`: all parts together. -/
theorem order_of_gl_12_all :
    type_of% @complements ∧
    type_of% @complements_plane :=
  ⟨@complements, @complements_plane⟩

/-- `x.grp.linear.order-of-gl.13.solution`: all parts together. -/
theorem order_of_gl_13_all :
    type_of% @gl2_residues ∧
    type_of% @gl2_residues_fibres :=
  ⟨@gl2_residues, @gl2_residues_fibres⟩

/-- `x.grp.linear.order-of-gl.14.solution`: all parts together. -/
theorem order_of_gl_14_all :
    type_of% @smallest_degrees ∧
    type_of% @cycle_matrices :=
  ⟨@smallest_degrees, @cycle_matrices⟩

/-- `x.grp.linear.order-of-gl.15.solution`: all parts together. -/
theorem order_of_gl_15_all :
    type_of% @commuting_pairs ∧
    type_of% @commuting_pairs_two :=
  ⟨@commuting_pairs, @commuting_pairs_two⟩

/-- `x.grp.linear.order-of-gl.16.solution`: all parts together. -/
theorem order_of_gl_16_all :
    type_of% @unitriangular_sylow ∧
    type_of% @sylow_lines :=
  ⟨@unitriangular_sylow, @sylow_lines⟩

/-- `x.grp.linear.order-of-gl.17.solution`: all parts together. -/
theorem order_of_gl_17_all :
    type_of% @involutions_count ∧
    type_of% @involutions_odd ∧
    type_of% @involutions_even :=
  ⟨@involutions_count, @involutions_odd, @involutions_even⟩

end Arche.Lessons.Sol.L4.B28
