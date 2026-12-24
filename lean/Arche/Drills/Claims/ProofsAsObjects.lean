import Mathlib

/-! Certificates for the claims `choices`, `nine`, `numbers-do-not-see` and `elsewhere` of
`grp.cosets.index-multiplicative`.

`G ⧸ H` is the set of left cosets of `H`, and `(g : G ⧸ H)` is `gH`. The left cosets of `K` in `H`
are `H ⧸ K.subgroupOf H`, and `h • D` is `hD`. The integers under addition are written
`Multiplicative ℤ` where a statement about all groups is applied to them. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Claims.ProofsAsObjects

section General

variable {G : Type*} [Group G] {K H : Subgroup G}

/-- `σ` chooses an element `σ C` in each left coset `C` of `H`. -/
def IsChoice (H : Subgroup G) (σ : G ⧸ H → G) : Prop := ∀ C : G ⧸ H, (σ C : G ⧸ H) = C

/-- `σu`, with `(σu)(C) = σ(C)u(C)`. -/
def move (σ : G ⧸ H → G) (u : G ⧸ H → H) : G ⧸ H → G := fun C => σ C * (u C : G)

/-- `aD`, for a left coset `D` of `K` in `H`: it sends `hK` to `ahK`. -/
def times (K H : Subgroup G) (a : G) : H ⧸ K.subgroupOf H → G ⧸ K :=
  Quotient.map' (fun h : H => a * (h : G)) fun x y h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [Subgroup.mem_subgroupOf, mul_assoc] using h

/-- `times` is multiplication of sets: the elements of `aD` are the `ah` with `h ∈ D`. -/
theorem mem_times (a : G) (le : K ≤ H) (D : H ⧸ K.subgroupOf H) (g : G) :
    (g : G ⧸ K) = times K H a D ↔ ∃ h : H, (h : H ⧸ K.subgroupOf H) = D ∧ g = a * h := by
  induction D using QuotientGroup.induction_on with
  | H d =>
    change (g : G ⧸ K) = ((a * d : G) : G ⧸ K) ↔ _
    constructor
    · intro e
      have e := QuotientGroup.eq.mp e.symm
      have m : a⁻¹ * g ∈ H := by
        have := H.mul_mem d.2 (le e)
        simpa [mul_assoc] using this
      refine ⟨⟨a⁻¹ * g, m⟩, (QuotientGroup.eq.mpr ?_).symm, by simp⟩
      simpa [Subgroup.mem_subgroupOf, mul_assoc] using e
    · rintro ⟨h, e, rfl⟩
      have e := QuotientGroup.eq.mp e
      refine QuotientGroup.eq.mpr ?_
      simpa [Subgroup.mem_subgroupOf, mul_assoc] using e

/-- `Φ_σ(C, D) = σ(C)D`. -/
def Phi (K : Subgroup G) (σ : G ⧸ H → G) (p : (G ⧸ H) × (H ⧸ K.subgroupOf H)) : G ⧸ K :=
  times K H (σ p.1) p.2

theorem Phi_coe (σ : G ⧸ H → G) (C : G ⧸ H) (h : H) :
    Phi K σ (C, (h : H ⧸ K.subgroupOf H)) = ((σ C * h : G) : G ⧸ K) := rfl

theorem exists_choice (H : Subgroup G) : ∃ σ, IsChoice H σ :=
  ⟨Quotient.out, fun C => QuotientGroup.out_eq' C⟩

theorem move_choice {σ : G ⧸ H → G} (hσ : IsChoice H σ) (u : G ⧸ H → H) :
    IsChoice H (move σ u) := fun C => by
  rw [move, QuotientGroup.mk_mul_of_mem _ (u C).2, hσ C]

theorem exists_move {σ τ : G ⧸ H → G} (hσ : IsChoice H σ) (hτ : IsChoice H τ) :
    ∃! u : G ⧸ H → H, τ = move σ u := by
  refine ⟨fun C => ⟨(σ C)⁻¹ * τ C, QuotientGroup.eq.mp ((hσ C).trans (hτ C).symm)⟩, ?_, ?_⟩
  · funext C; simp [move]
  · rintro v rfl
    funext C
    exact Subtype.ext (by simp [move])

theorem Phi_inside (le : K ≤ H) {σ : G ⧸ H → G} (hσ : IsChoice H σ) (C : G ⧸ H)
    (D : H ⧸ K.subgroupOf H) (g : G) (e : (g : G ⧸ K) = Phi K σ (C, D)) : (g : G ⧸ H) = C := by
  obtain ⟨h, -, rfl⟩ := (mem_times _ le _ _).mp e
  rw [QuotientGroup.mk_mul_of_mem _ h.2, hσ C]

theorem Phi_bijective (le : K ≤ H) {σ : G ⧸ H → G} (hσ : IsChoice H σ) :
    Function.Bijective (Phi K σ) := by
  constructor
  · rintro ⟨C, D⟩ ⟨C', D'⟩ e
    induction D using QuotientGroup.induction_on with
    | H d =>
      induction D' using QuotientGroup.induction_on with
      | H d' =>
        obtain rfl : C = C' :=
          (Phi_inside le hσ C _ _ (Phi_coe σ C d).symm).symm.trans
            (Phi_inside le hσ C' _ _ ((Phi_coe σ C d).symm.trans e))
        have e := QuotientGroup.eq.mp e
        refine Prod.ext rfl (QuotientGroup.eq.mpr ?_)
        simpa [Subgroup.mem_subgroupOf, mul_assoc] using e
  · intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      refine ⟨((g : G ⧸ H), ((⟨(σ g)⁻¹ * g, QuotientGroup.eq.mp (hσ g)⟩ : H) :
        H ⧸ K.subgroupOf H)), ?_⟩
      rw [Phi_coe]; simp

theorem Phi_move (σ : G ⧸ H → G) (u : G ⧸ H → H) (C : G ⧸ H) (D : H ⧸ K.subgroupOf H) :
    Phi K (move σ u) (C, D) = Phi K σ (C, u C • D) := by
  induction D using QuotientGroup.induction_on with
  | H d =>
    change ((σ C * u C * d : G) : G ⧸ K) = ((σ C * (u C * d : H) : G) : G ⧸ K)
    simp [mul_assoc]

/-- The claim `choices`. Nothing is finite. In order: there are choices; each gives a bijection, and
`Φ_σ(C, D)` lies in `C`; `Φ_σ(C, D)` is the set of the `σ(C)h`, `h ∈ D`; `σu` is a choice, and this
is an action on the right; for two choices there is exactly one `u`; then the statements 1, 2 and 3.
In statement 3 `g • C` is the coset `gC`. -/
theorem choices (G : Type*) [Group G] (K H : Subgroup G) (le : K ≤ H) :
    (∃ σ, IsChoice H σ) ∧
    (∀ σ, IsChoice H σ → Function.Bijective (Phi K σ) ∧
      ∀ C D (g : G), (g : G ⧸ K) = Phi K σ (C, D) → (g : G ⧸ H) = C) ∧
    (∀ (σ : G ⧸ H → G) C D (g : G), (g : G ⧸ K) = Phi K σ (C, D) ↔
      ∃ h : H, (h : H ⧸ K.subgroupOf H) = D ∧ g = σ C * h) ∧
    (∀ σ, IsChoice H σ → ∀ u : G ⧸ H → H, IsChoice H (move σ u)) ∧
    (∀ σ : G ⧸ H → G, move σ 1 = σ ∧
      ∀ u v : G ⧸ H → H, move (move σ u) v = move σ (u * v)) ∧
    (∀ σ τ, IsChoice H σ → IsChoice H τ → ∃! u : G ⧸ H → H, τ = move σ u) ∧
    (∀ σ (u : G ⧸ H → H) C (D : H ⧸ K.subgroupOf H),
      Phi K (move σ u) (C, D) = Phi K σ (C, u C • D)) ∧
    (∀ σ, IsChoice H σ → ∀ u : G ⧸ H → H, Phi K (move σ u) = Phi K σ ↔
      ∀ C (D : H ⧸ K.subgroupOf H), u C • D = D) ∧
    (H ≠ ⊥ → ¬ ∃ σ, IsChoice H σ ∧ ∀ (g : G) (C : G ⧸ H), σ (g • C) = g * σ C) := by
  refine ⟨exists_choice H, fun σ hσ => ⟨Phi_bijective le hσ, Phi_inside le hσ⟩,
    fun σ C D g => mem_times _ le D g, fun σ hσ => move_choice hσ,
    fun σ => ⟨by funext C; simp [move], fun u v => by funext C; simp [move, mul_assoc]⟩,
    fun σ τ => exists_move, Phi_move, fun σ hσ u => ⟨fun e C D => ?_, fun h => ?_⟩, ?_⟩
  · have := congrFun e (C, D)
    rw [Phi_move] at this
    exact (Prod.ext_iff.mp ((Phi_bijective le hσ).1 this)).2
  · funext ⟨C, D⟩
    rw [Phi_move, h]
  · rintro ne ⟨σ, -, h⟩
    refine ne ((Subgroup.eq_bot_iff_forall H).mpr fun x hx => ?_)
    have e : x • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      change ((x * 1 : G) : G ⧸ H) = _
      exact QuotientGroup.eq.mpr (by simpa using hx)
    have := h x ((1 : G) : G ⧸ H)
    rw [e] at this
    exact (mul_eq_right.mp this.symm)

/-- If `K` is normal in `H`, two choices give the same bijection exactly when they agree up to `K`. -/
theorem Phi_eq_iff (hN : (K.subgroupOf H).Normal) {σ τ : G ⧸ H → G} (hσ : IsChoice H σ)
    (hτ : IsChoice H τ) : Phi K σ = Phi K τ ↔ ∀ C, (σ C : G ⧸ K) = (τ C : G ⧸ K) := by
  constructor
  · intro e C
    have := congrFun e (C, ((1 : H) : H ⧸ K.subgroupOf H))
    rw [Phi_coe, Phi_coe] at this
    simpa using this
  · intro h
    funext ⟨C, D⟩
    induction D using QuotientGroup.induction_on with
    | H d =>
      rw [Phi_coe, Phi_coe, QuotientGroup.eq]
      have a := QuotientGroup.eq.mp (h C)
      have m := QuotientGroup.eq.mp ((hσ C).trans (hτ C).symm)
      have := hN.conj_mem ⟨_, m⟩ (Subgroup.mem_subgroupOf.mpr a) d⁻¹
      simpa [Subgroup.mem_subgroupOf, mul_assoc] using this

/-- If `K` is normal in `H`, the bijections `Φ_σ` are as many as the functions from `G/H` to `H/K`. -/
theorem card_bijections (le : K ≤ H) (hN : (K.subgroupOf H).Normal) :
    Nat.card {e : (G ⧸ H) × (H ⧸ K.subgroupOf H) ≃ G ⧸ K // ∃ σ, IsChoice H σ ∧ ⇑e = Phi K σ} =
      Nat.card (G ⧸ H → H ⧸ K.subgroupOf H) := by
  obtain ⟨σ, hσ⟩ := exists_choice H
  let s : (G ⧸ H → H ⧸ K.subgroupOf H) → G ⧸ H → G := fun w => move σ fun C => (w C).out
  have hs : ∀ w, IsChoice H (s w) := fun w => move_choice hσ _
  refine (Nat.card_congr (Equiv.ofBijective (fun w => ⟨Equiv.ofBijective _
    (Phi_bijective le (hs w)), s w, hs w, rfl⟩) ⟨?_, ?_⟩)).symm
  · intro w w' e
    have e : Phi K (s w) = Phi K (s w') := congrArg DFunLike.coe (Subtype.ext_iff.mp e)
    funext C
    have := (Phi_eq_iff hN (hs w) (hs w')).mp e C
    rw [← QuotientGroup.out_eq' (w C), ← QuotientGroup.out_eq' (w' C), QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    simpa [s, move, mul_assoc] using QuotientGroup.eq.mp this
  · rintro ⟨e, τ, hτ, he⟩
    obtain ⟨u, rfl, -⟩ := exists_move hσ hτ
    refine ⟨fun C => (u C : H ⧸ K.subgroupOf H), Subtype.ext (Equiv.coe_fn_injective ?_)⟩
    change Phi K (s _) = e
    rw [he, Phi_eq_iff hN (hs _) hτ]
    intro C
    have := QuotientGroup.eq.mp (QuotientGroup.out_eq' (u C : H ⧸ K.subgroupOf H))
    rw [QuotientGroup.eq]
    simpa [s, move, mul_assoc, Subgroup.mem_subgroupOf] using this

/-- The choices are as many as the functions from `G/H` to `H`. -/
theorem card_choices (H : Subgroup G) :
    Nonempty ((G ⧸ H → H) ≃ {σ : G ⧸ H → G // IsChoice H σ}) := by
  obtain ⟨σ, hσ⟩ := exists_choice H
  refine ⟨Equiv.ofBijective (fun u => ⟨move σ u, move_choice hσ u⟩) ⟨fun u v e => ?_, ?_⟩⟩
  · exact (exists_move hσ (move_choice hσ u)).unique rfl (congrArg Subtype.val e)
  · rintro ⟨τ, hτ⟩
    obtain ⟨u, h, -⟩ := exists_move hσ hτ
    exact ⟨u, Subtype.ext h.symm⟩

end General

/-- `nℤ`, inside the integers under addition. -/
abbrev Z (n : ℤ) : Subgroup (Multiplicative ℤ) := (AddSubgroup.zmultiples n).toSubgroup

theorem mem_Z (n : ℤ) (x : Multiplicative ℤ) : x ∈ Z n ↔ n ∣ x.toAdd :=
  Int.mem_zmultiples_iff

theorem index_Z (n : ℤ) : (Z n).index = n.natAbs := by
  rw [AddSubgroup.index_toSubgroup, Int.index_zmultiples]

theorem six_le_two : Z 6 ≤ Z 2 := fun x h => by
  rw [mem_Z] at h ⊢; omega

theorem relIndex_six_two : Nat.card (Z 2 ⧸ (Z 6).subgroupOf (Z 2)) = 3 := by
  have := Subgroup.relIndex_mul_index six_le_two
  rw [index_Z, index_Z] at this
  have this : Nat.card (Z 2 ⧸ (Z 6).subgroupOf (Z 2)) * 2 = 6 := this
  omega

theorem card_equiv_six (A B : Type*) (a : Nat.card A = 6) (b : Nat.card B = 6) :
    Nat.card (A ≃ B) = 720 := by
  classical
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  obtain ⟨e⟩ := Finite.card_eq.mp (a.trans b.symm)
  rw [Nat.card_eq_fintype_card] at a ⊢
  rw [Fintype.card_equiv e, a]; rfl

/-- The claim `nine`: the bijections, those among them that are a `Φ_σ`, and the `σ`. -/
theorem nine :
    Nat.card ((Multiplicative ℤ ⧸ Z 2) × (Z 2 ⧸ (Z 6).subgroupOf (Z 2)) ≃
      Multiplicative ℤ ⧸ Z 6) = 720 ∧
    Nat.card {e : (Multiplicative ℤ ⧸ Z 2) × (Z 2 ⧸ (Z 6).subgroupOf (Z 2)) ≃
      Multiplicative ℤ ⧸ Z 6 // ∃ σ, IsChoice (Z 2) σ ∧ ⇑e = Phi (Z 6) σ} = 9 ∧
    Infinite {σ : Multiplicative ℤ ⧸ Z 2 → Multiplicative ℤ // IsChoice (Z 2) σ} := by
  have two : Nat.card (Multiplicative ℤ ⧸ Z 2) = 2 := index_Z 2
  have six : Nat.card (Multiplicative ℤ ⧸ Z 6) = 6 := index_Z 6
  have : Finite (Multiplicative ℤ ⧸ Z 2) := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨card_equiv_six _ _ (by rw [Nat.card_prod, two, relIndex_six_two]) six, ?_, ?_⟩
  · rw [card_bijections six_le_two inferInstance, Nat.card_fun, two, relIndex_six_two]
    norm_num
  · obtain ⟨e⟩ := card_choices (Z 2)
    refine e.infinite_iff.mp ?_
    have : Infinite (Z 2) := Infinite.of_injective
      (fun n : ℤ => (⟨Multiplicative.ofAdd (2 * n), (mem_Z _ _).mpr ⟨n, rfl⟩⟩ : Z 2))
      fun a b h => by
        have h : 2 * a = 2 * b := congrArg (fun x : Z 2 => (x : Multiplicative ℤ).toAdd) h
        omega
    infer_instance

/-- The claim `numbers-do-not-see`. `a +ᵥ K` is the coset `a + K`. -/
theorem numbers_do_not_see :
    (AddSubgroup.zmultiples ((0, 1) : ZMod 2 × ZMod 4)).index = 2 ∧
    (AddSubgroup.zmultiples ((1, 0) : ZMod 2 × ZMod 4)).index = 4 ∧
    ∀ a b : ZMod 2 × ZMod 4,
      ¬ (a +ᵥ (AddSubgroup.zmultiples ((1, 0) : ZMod 2 × ZMod 4) : Set (ZMod 2 × ZMod 4))) ⊆
        b +ᵥ (AddSubgroup.zmultiples ((0, 1) : ZMod 2 × ZMod 4) : Set (ZMod 2 × ZMod 4)) := by
  have all : Nat.card (ZMod 2 × ZMod 4) = 8 := by simp
  refine ⟨?_, ?_, fun a b sub => ?_⟩
  · have := (AddSubgroup.zmultiples ((0, 1) : ZMod 2 × ZMod 4)).card_mul_index
    rw [Nat.card_zmultiples, all, Prod.addOrderOf_mk, addOrderOf_zero, ZMod.addOrderOf_one] at this
    norm_num at this; omega
  · have := (AddSubgroup.zmultiples ((1, 0) : ZMod 2 × ZMod 4)).card_mul_index
    rw [Nat.card_zmultiples, all, Prod.addOrderOf_mk, addOrderOf_zero, ZMod.addOrderOf_one] at this
    norm_num at this; omega
  · have first : ∀ x ∈ b +ᵥ (AddSubgroup.zmultiples ((0, 1) : ZMod 2 × ZMod 4) :
        Set (ZMod 2 × ZMod 4)), x.1 = b.1 := by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      simp
    have h0 := first _ (sub ⟨0, zero_mem _, rfl⟩)
    have h1 := first _ (sub ⟨(1, 0), AddSubgroup.mem_zmultiples _, rfl⟩)
    simp only [vadd_eq_add, Prod.fst_add, add_zero] at h0 h1
    rw [h0] at h1
    simp at h1

/-- The claim `elsewhere`. First the fields: `L` is an extension of `F` and `M` one of `L`. Then the
vector spaces, over any field: the last part says that `w + U ↦ w + U` is an isomorphism from `W/U`
to the kernel. No dimension is assumed finite. -/
theorem elsewhere :
    (∀ (F L M ι κ : Type*) [Field F] [Field L] [Field M] [Algebra F L] [Algebra L M] [Algebra F M]
      [IsScalarTower F L M] (x : Module.Basis ι L M) (y : Module.Basis κ F L),
      ∃ b : Module.Basis (ι × κ) F M, ∀ i j, b (i, j) = x i * algebraMap L M (y j)) ∧
    (∀ (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (U W : Submodule F V), U ≤ W →
      ∃ f : (V ⧸ U) →ₗ[F] (V ⧸ W),
        (∀ v : V, f (Submodule.Quotient.mk v) = Submodule.Quotient.mk v) ∧
        Function.Surjective f ∧
        ∃ e : (W ⧸ U.comap W.subtype) ≃ₗ[F] LinearMap.ker f,
          ∀ w : W, (e (Submodule.Quotient.mk w) : V ⧸ U) = Submodule.Quotient.mk (w : V)) := by
  constructor
  · intro F L M ι κ _ _ _ _ _ _ _ x y
    refine ⟨(y.smulTower x).reindex (Equiv.prodComm κ ι), fun i j => ?_⟩
    simp [Module.Basis.smulTower_apply, Algebra.smul_def, mul_comm]
  · intro F V _ _ _ U W le
    let f : (V ⧸ U) →ₗ[F] (V ⧸ W) := Submodule.factor le
    have hf : ∀ v : V, f (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := fun v => rfl
    let g : (W ⧸ U.comap W.subtype) →ₗ[F] (V ⧸ U) := Submodule.mapQ _ U W.subtype le_rfl
    have hg : ∀ w : W, g (Submodule.Quotient.mk w) = Submodule.Quotient.mk (w : V) := fun w => rfl
    have inj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [LinearMap.mem_ker, hg, Submodule.Quotient.mk_eq_zero] at hq
      exact (Submodule.Quotient.mk_eq_zero _).mpr hq
    have range : LinearMap.range g = LinearMap.ker f := by
      ext q
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [LinearMap.mem_ker, hf, Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨r, hr⟩
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ r
        rw [hg, Submodule.Quotient.eq] at hr
        have := W.sub_mem w.2 (le hr)
        simpa using this
      · intro hv
        exact ⟨Submodule.Quotient.mk ⟨v, hv⟩, rfl⟩
    refine ⟨f, hf, fun q => ?_, (LinearEquiv.ofInjective g inj).trans (LinearEquiv.ofEq _ _ range),
      fun w => rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk v, rfl⟩

end Arche.Drills.Claims.ProofsAsObjects
