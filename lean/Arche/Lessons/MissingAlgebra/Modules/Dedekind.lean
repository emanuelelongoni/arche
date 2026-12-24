import Arche.Lessons.MissingAlgebra.Modules.TwoIdeals
import TauCeti.RingTheory.DedekindDomain.SteinitzClass
import TauCeti.LinearAlgebra.Dimension.Pi
import Mathlib.Tactic

/-!
# The Grothendieck group of a Dedekind domain

A finitely generated projective module is `R^r ⊕ I`, and the class of `I` is an invariant. The
isomorphism `I ⊕ J ≅ R ⊕ IJ` shows that rank and class add up, and this computes `K₀(R)`.
-/

open Module nonZeroDivisors

namespace Arche.Lessons.MissingAlgebra.Modules.Dedekind

open TwoIdeals

universe u

section
variable {R : Type u} [CommRing R] [IsDedekindDomain R]

/-! ### Steinitz's theorem, with the pair of rank and class -/

/-- `p` is the pair of the module `M`: it is `(0, 0)` for `M = 0`, and `(r + 1, [I])` for
`M ≅ R^r ⊕ I`. -/
def HasPair (M : Type u) [AddCommGroup M] [Module R M] (p : ℤ × Additive (ClassGroup R)) : Prop :=
  (Subsingleton M ∧ p = 0) ∨ ∃ (r : ℕ) (I : NZ R), p = ((r : ℤ) + 1, cl I) ∧
    Nonempty (M ≃ₗ[R] (Fin r → R) × I.1)

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {p q : ℤ × Additive (ClassGroup R)}

lemma HasPair.congr (h : HasPair M p) (e : M ≃ₗ[R] N) : HasPair N p := by
  rcases h with ⟨h, rfl⟩ | ⟨r, I, rfl, ⟨f⟩⟩
  · exact .inl ⟨e.symm.injective.subsingleton, rfl⟩
  · exact .inr ⟨r, I, rfl, ⟨e.symm.trans f⟩⟩

/-- Step 3. The pair of a direct sum is the sum of the pairs. -/
lemma HasPair.add (h : HasPair M p) (k : HasPair N q) : HasPair (M × N) (p + q) := by
  rcases h with ⟨h, rfl⟩ | ⟨r, I, rfl, ⟨e⟩⟩
  · have := uniqueOfSubsingleton (0 : M)
    rw [zero_add]
    exact k.congr (LinearEquiv.uniqueProd (R := R) (M := N) (M₂ := M)).symm
  rcases k with ⟨k, rfl⟩ | ⟨s, J, rfl, ⟨f⟩⟩
  · have := uniqueOfSubsingleton (0 : N)
    rw [add_zero]
    exact HasPair.congr (.inr ⟨r, I, rfl, ⟨e⟩⟩) (LinearEquiv.prodUnique (R := R) (M := M) (M₂ := N)).symm
  obtain ⟨g⟩ := product I J
  have free : (((Fin r → R) × (Fin s → R)) × R) ≃ₗ[R] (Fin (r + s + 1) → R) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  refine .inr ⟨r + s + 1, I * J, ?_, ⟨?_⟩⟩
  · rw [cl_mul, Prod.mk_add_mk]
    exact Prod.ext (by push_cast; ring) rfl
  · exact (e.prodCongr f).trans ((LinearEquiv.prodProdProdComm R _ _ _ _).trans
      (((LinearEquiv.refl R _).prodCongr g).trans
        ((LinearEquiv.prodAssoc R _ _ _).symm.trans (free.prodCongr (LinearEquiv.refl R _)))))

/-- Steinitz's theorem (a): a finitely generated flat module has a pair. That it is a direct sum
of ideals is taken from TauCeti; the ideals are collected by Step 2. -/
lemma exists_pair (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M] :
    ∃ p : ℤ × Additive (ClassGroup R), HasPair M p := by
  obtain ⟨n, J, ⟨e⟩⟩ := Module.exists_linearEquiv_pi_nonZeroDivisors R M
  suffices ∀ (n : ℕ) (J : Fin n → NZ R), ∃ p : ℤ × Additive (ClassGroup R),
      HasPair (∀ i, (J i).1) p from (this n J).imp fun _ h => h.congr e.symm
  intro n
  induction n with
  | zero => exact fun J => ⟨0, .inl ⟨inferInstance, rfl⟩⟩
  | succ n ih =>
    intro J
    obtain ⟨p, hp⟩ := ih fun i => J i.succ
    have one : HasPair (J 0).1 ((((0 : ℕ) : ℤ) + 1, cl (J 0)) : ℤ × Additive (ClassGroup R)) :=
      .inr ⟨0, J 0, rfl, ⟨(LinearEquiv.uniqueProd (R := R) (M := (J 0).1) (M₂ := Fin 0 → R)).symm⟩⟩
    exact ⟨_, (one.add hp).congr (Fin.consLinearEquiv R fun i => (J i).1)⟩

/-- `R^r ⊕ I` as a product of ideals. -/
noncomputable def asPi (r : ℕ) (I : NZ R) : ((Fin r → R) × I.1) ≃ₗ[R]
    ((s : Fin r ⊕ Unit) → (Sum.elim (fun _ => 1) (fun _ => I) s : NZ R).1) :=
  let e : R ≃ₗ[R] ((1 : NZ R) : Ideal R) :=
    Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ (by simp [Ideal.one_eq_top]))
  ((LinearEquiv.piCongrRight fun _ => e).prodCongr
    (LinearEquiv.piUnique R fun _ : Unit => I.1).symm).trans
    (LinearEquiv.sumPiEquivProdPi R (Fin r) Unit
      fun s => (Sum.elim (fun _ => 1) (fun _ => I) s : NZ R).1).symm

/-- Steinitz's theorem (b): isomorphic modules have the same pair. That the class of the product
of the ideals is an invariant is taken from TauCeti. -/
lemma HasPair.unique (h : HasPair M p) (k : HasPair N q) (e : M ≃ₗ[R] N) : p = q := by
  have no {r : ℕ} {I : NZ R} (h : Subsingleton ((Fin r → R) × I.1)) : False := by
    obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne I)
    have := h.elim (0, ⟨x, hx⟩) 0
    exact x0 (congrArg (fun z : (Fin r → R) × I.1 => (z.2 : R)) this)
  rcases h with ⟨h, rfl⟩ | ⟨r, I, rfl, ⟨f⟩⟩ <;> rcases k with ⟨k, rfl⟩ | ⟨s, J, rfl, ⟨g⟩⟩
  · rfl
  · exact (no (g.symm.trans e.symm).injective.subsingleton).elim
  · exact (no (f.symm.trans e).injective.subsingleton).elim
  · have t := (asPi r I).symm.trans (f.symm.trans (e.trans (g.trans (asPi s J))))
    have c := ClassGroup.mk0_prod_eq_of_linearEquiv t
    have d := (Module.finrank_eq_card_of_linearEquiv_pi (fun i => ne _) t).symm.trans
      (Module.finrank_eq_card_of_linearEquiv_pi (fun i => ne _) (LinearEquiv.refl R _))
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul,
      Finset.univ_unique, Finset.prod_singleton] at c
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at d
    refine Prod.ext ?_ (congrArg Additive.ofMul c)
    change (r : ℤ) + 1 = s + 1
    exact_mod_cast d.symm

/-- Steinitz's theorem (b): modules with the same pair are isomorphic. -/
lemma HasPair.iso (h : HasPair M p) (k : HasPair N p) : Nonempty (M ≃ₗ[R] N) := by
  rcases h with ⟨h, rfl⟩ | ⟨r, I, rfl, ⟨f⟩⟩ <;> rcases k with ⟨k, e⟩ | ⟨s, J, e, ⟨g⟩⟩
  · exact ⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  · have := congrArg Prod.fst e
    simp only [Prod.fst_zero] at this
    omega
  · have := congrArg Prod.fst e
    simp only [Prod.fst_zero] at this
    omega
  · obtain ⟨h, c⟩ := Prod.ext_iff.mp e
    obtain rfl : r = s := by simp only at h; omega
    obtain ⟨t⟩ := iso_of_cl c
    exact ⟨f.trans (((LinearEquiv.refl R _).prodCongr t).trans g.symm)⟩

lemma HasPair.projective (h : HasPair M p) : Module.Projective R M := by
  rcases h with ⟨h, -⟩ | ⟨r, I, -, ⟨f⟩⟩
  · infer_instance
  · have := ideal_projective I
    exact Module.Projective.of_equiv f.symm

/-- Step 1. Part (a), first claim. -/
lemma projective_iff (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Projective R M ↔ Module.IsTorsionFree R M := by
  constructor
  · intro h
    -- A projective module is a submodule of a free one.
    obtain ⟨s, hs⟩ := Module.projective_def'.mp h
    have inj : Function.Injective s := fun x y h => by
      have e := congrArg (Finsupp.linearCombination R id) h
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hs] at e
    exact inj.moduleIsTorsionFree s (map_smul s)
  · intro h
    obtain ⟨p, hp⟩ := exists_pair (R := R) M
    exact hp.projective

end

/-! ### The Grothendieck group -/

/-- A finitely generated projective left module. -/
structure FGP (R : Type u) [Ring R] where
  carrier : Type u
  [group : AddCommGroup carrier]
  [module : Module R carrier]
  [finite : Module.Finite R carrier]
  [projective : Module.Projective R carrier]

attribute [instance] FGP.group FGP.module FGP.finite FGP.projective

/-- Isomorphism of finitely generated projective modules. -/
instance (R : Type u) [Ring R] : Setoid (FGP R) where
  r P Q := Nonempty (P.carrier ≃ₗ[R] Q.carrier)
  iseqv := ⟨fun _ => ⟨LinearEquiv.refl R _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The isomorphism classes `⟨P⟩`. -/
abbrev Iso (R : Type u) [Ring R] := Quotient (inferInstance : Setoid (FGP R))

/-- The direct sum. -/
def FGP.sum {R : Type u} [Ring R] (P Q : FGP R) : FGP R := ⟨P.carrier × Q.carrier⟩

/-- `⟨P ⊕ Q⟩ - ⟨P⟩ - ⟨Q⟩`. -/
def relations (R : Type u) [Ring R] : Set (FreeAddCommGroup (Iso R)) :=
  {x | ∃ P Q : FGP R, x = FreeAddCommGroup.of ⟦P.sum Q⟧ - FreeAddCommGroup.of ⟦P⟧ -
    FreeAddCommGroup.of ⟦Q⟧}

/-- ring.projective.k-zero. The Grothendieck group: the free abelian group on the isomorphism
classes modulo the subgroup generated by all `⟨P ⊕ Q⟩ - ⟨P⟩ - ⟨Q⟩`. -/
abbrev K0 (R : Type u) [Ring R] :=
  FreeAddCommGroup (Iso R) ⧸ AddSubgroup.closure (relations R)

section
variable {R : Type u} [Ring R]

/-- The class `[P]`. -/
def cls (P : FGP R) : K0 R := QuotientAddGroup.mk (FreeAddCommGroup.of ⟦P⟧)

lemma cls_congr {P Q : FGP R} (e : P.carrier ≃ₗ[R] Q.carrier) : cls P = cls Q := by
  rw [cls, cls, Quotient.sound (⟨e⟩ : P ≈ Q)]

lemma cls_sum (P Q : FGP R) : cls (P.sum Q) = cls P + cls Q := by
  have : (QuotientAddGroup.mk (FreeAddCommGroup.of ⟦P.sum Q⟧ - FreeAddCommGroup.of ⟦P⟧ -
      FreeAddCommGroup.of ⟦Q⟧) : K0 R) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨P, Q, rfl⟩)
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at this
  exact this

lemma cls_zero : cls (⟨PUnit⟩ : FGP R) = 0 := by
  have h := cls_sum (⟨PUnit⟩ : FGP R) ⟨PUnit⟩
  rw [cls_congr (P := (⟨PUnit⟩ : FGP R).sum ⟨PUnit⟩) (Q := ⟨PUnit⟩)
    (LinearEquiv.uniqueProd (R := R) (M := PUnit.{u + 1}) (M₂ := PUnit.{u + 1}))] at h
  exact left_eq_add.mp h

/-- Every element of `K₀(R)` is `[P] - [Q]`. -/
lemma difference (x : K0 R) : ∃ P Q : FGP R, x = cls P - cls Q := by
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  induction x using FreeAddCommGroup.induction_on with
  | zero => exact ⟨⟨PUnit⟩, ⟨PUnit⟩, (sub_self _).symm⟩
  | of P =>
    induction P using Quotient.inductionOn with | h P => ?_
    exact ⟨P, ⟨PUnit⟩, by rw [cls_zero, sub_zero]; rfl⟩
  | neg P _ =>
    induction P using Quotient.inductionOn with | h P => ?_
    exact ⟨⟨PUnit⟩, P, by rw [cls_zero, zero_sub]; rfl⟩
  | add x y hx hy =>
    obtain ⟨P, Q, h⟩ := hx
    obtain ⟨P', Q', h'⟩ := hy
    refine ⟨P.sum P', Q.sum Q', ?_⟩
    rw [QuotientAddGroup.mk_add, h, h', cls_sum, cls_sum]
    abel

end

section
variable (R : Type u) [CommRing R] [IsDedekindDomain R]

/-- The pair of a module. -/
noncomputable def pair (P : FGP R) : ℤ × Additive (ClassGroup R) :=
  (exists_pair (R := R) P.carrier).choose

variable {R}

lemma pair_spec (P : FGP R) : HasPair P.carrier (pair R P) :=
  (exists_pair (R := R) P.carrier).choose_spec

variable (R)

/-- Step 3. The homomorphism `Θ : K₀(R) → ℤ ⊕ Cl(R)`. -/
noncomputable def Θ : K0 R →+ ℤ × Additive (ClassGroup R) :=
  QuotientAddGroup.lift _
    (FreeAddCommGroup.lift (Quotient.lift (pair R) fun P Q ⟨e⟩ =>
      (pair_spec P).unique (pair_spec Q) e)) (by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨P, Q, rfl⟩
    change FreeAddCommGroup.lift _ _ = 0
    rw [map_sub, map_sub, FreeAddCommGroup.lift_apply_of, FreeAddCommGroup.lift_apply_of,
      FreeAddCommGroup.lift_apply_of, sub_sub, sub_eq_zero]
    exact (pair_spec (P.sum Q)).unique ((pair_spec P).add (pair_spec Q)) (LinearEquiv.refl R _))

variable {R}

lemma Θ_cls {P : FGP R} {p : ℤ × Additive (ClassGroup R)} (h : HasPair P.carrier p) :
    Θ R (cls P) = p := by
  have : Θ R (cls P) = pair R P := FreeAddCommGroup.lift_apply_of _ _
  rw [this]
  exact (pair_spec P).unique h (LinearEquiv.refl R _)

/-- The ideal `I` as a module. -/
noncomputable def ideal (I : NZ R) : FGP R :=
  have := ideal_projective I
  ⟨I.1⟩

lemma ideal_pair (I : NZ R) : HasPair (ideal I).carrier (1, cl I) :=
  .inr ⟨0, I, by simp, ⟨(LinearEquiv.uniqueProd (R := R) (M := I.1) (M₂ := Fin 0 → R)).symm⟩⟩

lemma ring_pair : HasPair (⟨R⟩ : FGP R).carrier (1, (0 : Additive (ClassGroup R))) := by
  have h : HasPair (1 : NZ R).1 (1, cl (1 : NZ R)) := ideal_pair 1
  have e : cl (1 : NZ R) = 0 := congrArg Additive.ofMul (map_one ClassGroup.mk0)
  rw [e] at h
  exact h.congr ((LinearEquiv.ofEq _ _ (by simp [Ideal.one_eq_top])).trans Submodule.topEquiv)

/-- Step 4. `Θ` is bijective. -/
lemma Θ_bijective : Function.Bijective (Θ R) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨P, Q, rfl⟩ := difference x
    rw [map_sub, sub_eq_zero, Θ_cls (pair_spec P), Θ_cls (pair_spec Q)] at hx
    obtain ⟨e⟩ := (pair_spec P).iso (hx ▸ pair_spec Q)
    rw [cls_congr e, sub_self]
  · rintro ⟨n, c⟩
    obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (Additive.toMul c)
    obtain rfl : cl I = c := congrArg Additive.ofMul hI
    refine ⟨n • cls ⟨R⟩ + (cls (ideal I) - cls ⟨R⟩), ?_⟩
    rw [map_add, map_zsmul, map_sub, Θ_cls (ideal_pair I), Θ_cls ring_pair]
    ext <;> simp

end

/-- ring.projective.dedekind.proof. Let `R` be a Dedekind domain. A finitely generated module is
projective exactly if it is torsion-free, and if it is not `0`, it is then `R^r ⊕ I` with a nonzero
ideal `I`. There is an isomorphism `K₀(R) ≅ ℤ ⊕ Cl(R)` with `[R^r ⊕ I] ↦ (r + 1, [I])`. All finitely
generated projective modules are free exactly if all ideals are principal. -/
theorem dedekind (R : Type u) [CommRing R] [IsDedekindDomain R] :
    (∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P],
      (Module.Projective R P ↔ Module.IsTorsionFree R P) ∧
      (Module.Projective R P → Nontrivial P →
        ∃ (r : ℕ) (I : NZ R), Nonempty (P ≃ₗ[R] (Fin r → R) × I.1))) ∧
    (∃ Θ : K0 R ≃+ ℤ × Additive (ClassGroup R), ∀ (P : FGP R) (r : ℕ) (I : NZ R),
      Nonempty (P.carrier ≃ₗ[R] (Fin r → R) × I.1) → Θ (cls P) = ((r : ℤ) + 1, cl I)) ∧
    ((∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P],
      Module.Free R P) ↔ ∀ I : Ideal R, I.IsPrincipal) := by
  refine ⟨fun P _ _ _ => ⟨projective_iff P, fun _ _ => ?_⟩,
    ⟨AddEquiv.ofBijective (Θ R) Θ_bijective, fun P r I e => Θ_cls (.inr ⟨r, I, rfl, e⟩)⟩, ?_, ?_⟩
  · obtain ⟨p, h | ⟨r, I, -, e⟩⟩ := exists_pair (R := R) P
    · exact (not_subsingleton P h.1).elim
    · exact ⟨r, I, e⟩
  · intro free I
    by_cases h0 : I = ⊥
    · rw [h0]; infer_instance
    -- `I` is free, so `I ≅ R^(n+1) = R^n ⊕ R`, and the class of `I` is that of `R`.
    let J : NZ R := ⟨I, mem_nonZeroDivisors_of_ne_zero h0⟩
    have := ideal_projective J
    have := free J.1
    have one : Module.finrank R J.1 = Module.finrank R R := by
      rw [Ideal.finrank_eq_one_of_ne_bot h0, Module.finrank_self]
    have h := (ideal_pair J).unique ring_pair (LinearEquiv.ofFinrankEq _ _ one)
    exact (ClassGroup.mk0_eq_one_iff J.2).mp (congrArg (fun p => Additive.toMul p.2) h)
  · intro principal P _ _ _ _
    obtain ⟨p, h | ⟨r, I, -, ⟨e⟩⟩⟩ := exists_pair (R := R) P
    · have := h.1; infer_instance
    · have c : cl I = cl (1 : NZ R) := congrArg Additive.ofMul
        (((ClassGroup.mk0_eq_one_iff I.2).mpr (principal I.1)).trans (map_one ClassGroup.mk0).symm)
      obtain ⟨f⟩ := iso_of_cl c
      have g : I.1 ≃ₗ[R] R := f.trans
        ((LinearEquiv.ofEq _ _ (by simp [Ideal.one_eq_top])).trans Submodule.topEquiv)
      exact Module.Free.of_equiv (e.trans ((LinearEquiv.refl R _).prodCongr g)).symm

end Arche.Lessons.MissingAlgebra.Modules.Dedekind
