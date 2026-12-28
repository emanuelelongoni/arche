import Mathlib

/-! Definitions and auxiliary steps shared by the certificates on characters of finite abelian
groups. The duality file of Mathlib (`GroupTheory.FiniteAbelian.Duality`) is not used. -/

namespace Arche.Lessons.CertFour.AbDual.Shared

/-- The dual group: characters `G → ℂˣ`, multiplied value by value. -/
abbrev Dual (G : Type*) [Group G] := G →* ℂˣ

section Defs
variable {G : Type*} [Group G]

/-- The dual group is abelian, so its subgroups are normal. -/
instance dual_normal (X : Subgroup (Dual G)) : X.Normal :=
  ⟨fun χ hχ ψ => by
    have : ψ * χ * ψ⁻¹ = χ := by
      ext g
      simp
    rwa [this]⟩

/-- `H^⊥`: the characters that are trivial on `H`. -/
def perp (H : Subgroup G) : Subgroup (Dual G) where
  carrier := {χ | ∀ h ∈ H, χ h = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb h hh => by simp [ha h hh, hb h hh]
  inv_mem' := fun {a} ha h hh => by simp [ha h hh]

/-- `X_⊥`: the elements on which every character in `X` is trivial. -/
def coperp (X : Subgroup (Dual G)) : Subgroup G where
  carrier := {g | ∀ χ ∈ X, χ g = 1}
  one_mem' := fun _ _ => map_one _
  mul_mem' := fun {a b} ha hb χ hχ => by simp [ha χ hχ, hb χ hχ]
  inv_mem' := fun {a} ha χ hχ => by simp [ha χ hχ]

theorem mem_perp {H : Subgroup G} {χ : Dual G} : χ ∈ perp H ↔ ∀ h ∈ H, χ h = 1 := Iff.rfl
theorem mem_coperp {X : Subgroup (Dual G)} {g : G} : g ∈ coperp X ↔ ∀ χ ∈ X, χ g = 1 := Iff.rfl

/-- Restriction of characters to a subgroup. -/
def res (H : Subgroup G) : Dual G →* Dual H where
  toFun χ := χ.comp H.subtype
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem res_apply (H : Subgroup G) (χ : Dual G) (h : H) : res H χ h = χ h := rfl

theorem res_ker (H : Subgroup G) : (res H).ker = perp H := by
  ext χ
  rw [MonoidHom.mem_ker, mem_perp]
  constructor
  · intro h x hx
    exact DFunLike.congr_fun h (⟨x, hx⟩ : H)
  · intro h
    ext x
    simp [h x x.2]

/-- Evaluation at `g`, a character of the dual group. -/
def ev : G →* Dual (Dual G) where
  toFun g :=
    { toFun := fun χ => χ g
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  map_one' := by ext χ; simp
  map_mul' g h := by ext χ; simp

@[simp] theorem ev_apply (g : G) (χ : Dual G) : ev g χ = χ g := rfl

/-- `G` is the internal direct product of the subgroups `A i`: they are normal, independent, and
generate `G`. -/
structure IsInternalProduct {ι : Type*} (A : ι → Subgroup G) : Prop where
  normal : ∀ i, (A i).Normal
  indep : iSupIndep A
  gen : ⨆ i, A i = ⊤

namespace IsInternalProduct
variable {ι : Type*} {A : ι → Subgroup G} (h : IsInternalProduct A)
include h

theorem comm : Pairwise fun i j : ι => ∀ x y : G, x ∈ A i → y ∈ A j → Commute x y := by
  intro i j hij x y hx hy
  exact Subgroup.commute_of_normal_of_disjoint _ _ (h.normal i) (h.normal j)
    (h.indep.pairwiseDisjoint hij) x y hx hy

theorem bijective [Fintype ι] : Function.Bijective (Subgroup.noncommPiCoprod h.comm) := by
  refine ⟨Subgroup.injective_noncommPiCoprod_of_iSupIndep h.indep, ?_⟩
  rw [← MonoidHom.range_eq_top, Subgroup.noncommPiCoprod_range, h.gen]

end IsInternalProduct
end Defs

/-- In an abelian group the multiplication map of an internal product is an isomorphism. -/
noncomputable def IsInternalProduct.equiv {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι]
    {A : ι → Subgroup G} (h : IsInternalProduct A) : (∀ i, A i) ≃* G :=
  MulEquiv.ofBijective _ h.bijective

theorem IsInternalProduct.equiv_apply {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι]
    {A : ι → Subgroup G} (h : IsInternalProduct A) (a : ∀ i, A i) :
    h.equiv a = ∏ i, (a i : G) := by
  change Subgroup.noncommPiCoprod h.comm a = _
  rw [Subgroup.noncommPiCoprod_apply, Finset.noncommProd_eq_prod]

/-- In an abelian group: unique expressions as products make an internal product. -/
theorem isInternalProduct_of_bijective {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι]
    (A : ι → Subgroup G) (h : Function.Bijective fun a : ∀ i, A i => ∏ i, (a i : G)) :
    IsInternalProduct A := by
  classical
  refine ⟨fun i => inferInstance, ?_, ?_⟩
  · have hc : Pairwise fun i j : ι => ∀ x y : G, x ∈ A i → y ∈ A j → Commute x y :=
      fun _ _ _ x y _ _ => mul_comm x y
    intro i
    rw [Subgroup.disjoint_def]
    intro x hx hx'
    have hle : (⨆ j, ⨆ (_ : j ≠ i), A j) ≤
        ((Pi.evalMonoidHom (fun i => A i) i).ker).map (Subgroup.noncommPiCoprod hc) := by
      refine iSup₂_le fun j hj y hy => ⟨Pi.mulSingle j ⟨y, hy⟩, ?_, by simp⟩
      simp [MonoidHom.mem_ker, Pi.mulSingle_eq_of_ne hj.symm]
    obtain ⟨a, ha, hax⟩ := hle hx'
    have hb : Subgroup.noncommPiCoprod hc (Pi.mulSingle i ⟨x, hx⟩) = x := by simp
    have : a = Pi.mulSingle i ⟨x, hx⟩ := by
      apply h.1
      change ∏ j, (a j : G) = ∏ j, ((Pi.mulSingle i (⟨x, hx⟩ : A i) : ∀ i, A i) j : G)
      rw [← Finset.noncommProd_eq_prod, ← Finset.noncommProd_eq_prod,
        ← Subgroup.noncommPiCoprod_apply hc, ← Subgroup.noncommPiCoprod_apply hc, hax, hb]
    have h1 : a i = 1 := ha
    rw [this, Pi.mulSingle_eq_same] at h1
    exact congrArg Subtype.val h1
  · rw [eq_top_iff]
    intro g _
    obtain ⟨a, rfl⟩ := h.2 g
    exact Subgroup.prod_mem _ fun i _ => (le_iSup A i) (a i).2

/-- An isomorphism onto a product gives an internal product decomposition. -/
theorem isInternalProduct_of_equiv {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Z : ι → Type*} [∀ i, CommGroup (Z i)] (e : (∀ i, Z i) ≃* G) :
    IsInternalProduct fun i => (e.toMonoidHom.comp (MonoidHom.mulSingle Z i)).range := by
  apply isInternalProduct_of_bijective
  have key : ∀ a : ∀ i, Z i, ∏ i, e (Pi.mulSingle i (a i)) = e a := fun a => by
    rw [← map_prod, Finset.univ_prod_mulSingle]
  constructor
  · intro a b hab
    choose a' ha' using fun i => (a i).2
    choose b' hb' using fun i => (b i).2
    have h1 : e a' = e b' := by
      rw [← key, ← key]
      calc _ = ∏ i, (a i : G) := Finset.prod_congr rfl fun i _ => ha' i
        _ = ∏ i, (b i : G) := hab
        _ = _ := Finset.prod_congr rfl fun i _ => (hb' i).symm
    have h2 := e.injective h1
    ext i
    rw [← ha' i, ← hb' i, h2]
  · intro g
    refine ⟨fun i => ⟨e (Pi.mulSingle i (e.symm g i)), _, rfl⟩, ?_⟩
    change ∏ i, e (Pi.mulSingle i (e.symm g i)) = g
    rw [key, e.apply_symm_apply]

/-- Every finite abelian group is the internal direct product of cyclic subgroups of prime power
order greater than one (`grp.abelian.p-group-product-of-cyclics`, part 2; from Mathlib's structure
theorem). -/
theorem exists_primary (G : Type*) [CommGroup G] [Finite G] :
    ∃ (s : ℕ) (Z : Fin s → Subgroup G), IsInternalProduct Z ∧
      ∀ i, IsCyclic (Z i) ∧ IsPrimePow (Nat.card (Z i)) := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
  let f' : (∀ i, Multiplicative (ZMod (p i ^ e i))) ≃* G :=
    (MulEquiv.toAdditive.symm (f.trans ((DirectSum.addEquivProd _).trans
      (MulEquiv.piMultiplicative _).toAdditiveRight))).symm
  have h := isInternalProduct_of_equiv f'
  set A := fun i => (f'.toMonoidHom.comp
    (MonoidHom.mulSingle (fun i => Multiplicative (ZMod (p i ^ e i))) i)).range with hA
  have hcard : ∀ i, Nat.card (A i) = p i ^ e i := fun i => by
    have hinj : Function.Injective (f'.toMonoidHom.comp
        (MonoidHom.mulSingle (fun i => Multiplicative (ZMod (p i ^ e i))) i)) :=
      f'.injective.comp
        (Pi.mulSingle_injective (M := fun i => Multiplicative (ZMod (p i ^ e i))) i)
    rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
    exact Nat.card_zmod _
  have hcyc : ∀ i, IsCyclic (A i) := fun i =>
    isCyclic_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  let κ := {i // e i ≠ 0}
  let σ := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun j => A (σ j), ⟨fun _ => inferInstance,
    h.indep.comp (Subtype.val_injective.comp σ.injective), ?_⟩, fun j => ⟨hcyc _, ?_⟩⟩
  · rw [eq_top_iff, ← h.gen]
    refine iSup_le fun i => ?_
    by_cases hi : e i = 0
    · have : A i = ⊥ := by
        rw [Subgroup.eq_bot_iff_card, hcard, hi, pow_zero]
      exact this.le.trans bot_le
    · have := le_iSup (fun j => A (σ j)) (σ.symm ⟨i, hi⟩)
      simpa using this
  · rw [hcard]
    exact (hp _).isPrimePow.pow (σ j).2

/-- Orders multiply along an internal product. -/
theorem IsInternalProduct.card {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι]
    {A : ι → Subgroup G} (h : IsInternalProduct A) : Nat.card G = ∏ i, Nat.card (A i) := by
  rw [← Nat.card_congr h.equiv.toEquiv, Nat.card_pi]

/-- The `n`-torsion subgroup `G[n]`. -/
abbrev tors (G : Type*) [CommGroup G] (n : ℕ) : Subgroup G := (powMonoidHom n : G →* G).ker

/-- The subgroup `G^n` of `n`-th powers. -/
abbrev pows (G : Type*) [CommGroup G] (n : ℕ) : Subgroup G := (powMonoidHom n : G →* G).range

theorem mem_tors {G : Type*} [CommGroup G] {n : ℕ} {g : G} : g ∈ tors G n ↔ g ^ n = 1 := Iff.rfl

/-- `|G| = |G[n]| |G^n|` (`grp.abelian.power-and-torsion-subgroups`, part 3). -/
theorem card_tors_mul_card_pows (G : Type*) [CommGroup G] (n : ℕ) :
    Nat.card (tors G n) * Nat.card (pows G n) = Nat.card G := by
  rw [← Subgroup.index_ker, Subgroup.card_mul_index]

/-- The statement of `grp.abelian.character-extension`, parts 1 to 4. -/
def ExtensionStatement (G : Type*) [CommGroup G] : Prop :=
  (∀ (H : Subgroup G) (ψ : Dual H),
    (∃ χ : Dual G, res H χ = ψ) ∧ Nat.card {χ : Dual G // res H χ = ψ} = H.index) ∧
  (∀ H : Subgroup G, Function.Surjective (res H) ∧ (res H).ker = perp H ∧
    Nat.card (perp H) = H.index) ∧
  Nat.card (Dual G) = Nat.card G ∧
  (∀ g : G, g ≠ 1 → ∃ χ : Dual G, χ g ≠ 1) ∧
  (∀ g h : G, g ≠ h → ∃ χ : Dual G, χ g ≠ χ h)

/-- The statement of `grp.abelian.double-dual`: evaluation at `g` is a character (built into `ev`)
and `ev` is a homomorphism that is bijective. -/
def DoubleDualStatement (G : Type*) [CommGroup G] : Prop :=
  ∃ e : G ≃* Dual (Dual G), ∀ (g : G) (χ : Dual G), e g χ = χ g

/-- The statement of `grp.abelian.dual-group`. -/
def DualGroupStatement (G : Type*) [CommGroup G] : Prop :=
  Nonempty (Dual G ≃* G) ∧
  (∀ n : ℕ, 0 < n → tors (Dual G) n = perp (pows G n) ∧
    Nat.card (tors (Dual G) n) = Nat.card (tors G n)) ∧
  (∀ d : ℕ, Nat.card {χ : Dual G // orderOf χ = d} = Nat.card {g : G // orderOf g = d}) ∧
  (∀ φ ψ : G ≃* Dual G, ∃! α : MulAut G, ψ = α.trans φ)

/-- The statement of `grp.abelian.orthogonality-relations`. -/
def OrthogonalityStatement (G : Type*) [CommGroup G] [Fintype G] [Fintype (Dual G)] : Prop :=
  (∀ χ : Dual G, (χ = 1 → ∑ g : G, (χ g : ℂ) = Fintype.card G) ∧
    (χ ≠ 1 → ∑ g : G, (χ g : ℂ) = 0)) ∧
  (∀ g : G, (g = 1 → ∑ χ : Dual G, (χ g : ℂ) = Fintype.card G) ∧
    (g ≠ 1 → ∑ χ : Dual G, (χ g : ℂ) = 0)) ∧
  (∀ χ ψ : Dual G, (χ = ψ → ∑ x : G, (χ x : ℂ) * (starRingEnd ℂ) (ψ x : ℂ) = Fintype.card G) ∧
    (χ ≠ ψ → ∑ x : G, (χ x : ℂ) * (starRingEnd ℂ) (ψ x : ℂ) = 0)) ∧
  (∀ g h : G, (g = h → ∑ χ : Dual G, (χ g : ℂ) * (starRingEnd ℂ) (χ h : ℂ) = Fintype.card G) ∧
    (g ≠ h → ∑ χ : Dual G, (χ g : ℂ) * (starRingEnd ℂ) (χ h : ℂ) = 0))

/-- The statement of `grp.abelian.product-of-all-elements-sharp`: the three cases, the summary, and
the cases in terms of any decomposition into cyclic factors. -/
def SharpProductStatement (G : Type*) [CommGroup G] [Fintype G] : Prop :=
  ((∀ x : G, orderOf x ≠ 2) → ∏ x : G, x = 1) ∧
  (∀ t : G, orderOf t = 2 → (∀ u : G, orderOf u = 2 → u = t) → ∏ x : G, x = t) ∧
  ((∃ t u : G, t ≠ u ∧ orderOf t = 2 ∧ orderOf u = 2) → ∏ x : G, x = 1) ∧
  (∏ x : G, x ≠ 1 ↔ ∃! t : G, orderOf t = 2) ∧
  (∀ (s : ℕ) (Z : Fin s → Subgroup G), IsInternalProduct Z → (∀ i, IsCyclic (Z i)) →
    ∀ k : ℕ, k = (Finset.univ.filter fun i => 2 ∣ Nat.card (Z i)).card →
      ((∀ x : G, orderOf x ≠ 2) ↔ k = 0) ∧
      ((∃! t : G, orderOf t = 2) ↔ k = 1) ∧
      ((∃ t u : G, t ≠ u ∧ orderOf t = 2 ∧ orderOf u = 2) ↔ 2 ≤ k) ∧
      Nat.card {x : G // orderOf x = 2} = 2 ^ k - 1)

end Arche.Lessons.CertFour.AbDual.Shared
