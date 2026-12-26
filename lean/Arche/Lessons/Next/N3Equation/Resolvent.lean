import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.MvPolynomial.Rename
import Arche.Lessons.InverseGalois.Shared

/-!
# What one expression asks the group

Certifies `fld.equation.resolvent.proof`. The group of `f` is `group h`, the group of the permutations
`π` of `Fin n` for which some `σ : L ≃ₐ[K] L` has `σ (α i) = α (π i)`. The polynomial `πP` is
`rename π P`.
-/

namespace Arche.Lessons.Next.N3Equation.Resolvent

open Polynomial Arche.Lessons.InverseGalois.Shared
open MvPolynomial (rename)

noncomputable section

section Letters

variable {K : Type*} [Field K] {n k : ℕ}

/-- `π(ρP) = (πρ)P`. -/
theorem rename_mul (π ρ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) K) :
    rename (π * ρ) P = rename π (rename ρ P) := by
  rw [MvPolynomial.rename_rename]; rfl

theorem rename_one (P : MvPolynomial (Fin n) K) : rename (1 : Equiv.Perm (Fin n)) P = P :=
  MvPolynomial.rename_id_apply P

/-- The subgroup `H` of the permutations that keep the expression `P`. -/
def keeps (P : MvPolynomial (Fin n) K) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | rename π P = P}
  one_mem' := rename_one P
  mul_mem' {π ρ} (hπ : _ = _) (hρ : _ = _) := show _ = _ by rw [rename_mul, hρ, hπ]
  inv_mem' {π} (hπ : _ = _) := show _ = _ by
    conv_lhs => rw [← hπ]
    rw [← rename_mul, inv_mul_cancel, rename_one]

theorem mem_keeps {P : MvPolynomial (Fin n) K} {π : Equiv.Perm (Fin n)} :
    π ∈ keeps P ↔ rename π P = P := Iff.rfl

/-- The family `Q` lists the different polynomials among the `πP`, each of them once. -/
structure Lists (P : MvPolynomial (Fin n) K) (Q : Fin k → MvPolynomial (Fin n) K) : Prop where
  inj : Function.Injective Q
  range : Set.range Q = Set.range fun π : Equiv.Perm (Fin n) => rename π P

variable {P : MvPolynomial (Fin n) K} {Q : Fin k → MvPolynomial (Fin n) K}

theorem Lists.form (hQ : Lists P Q) (j : Fin k) : ∃ ρ : Equiv.Perm (Fin n), Q j = rename ρ P := by
  obtain ⟨ρ, hρ⟩ := hQ.range ▸ Set.mem_range_self (f := Q) j
  exact ⟨ρ, hρ.symm⟩

/-- The number of the different polynomials is the index of `H`. -/
theorem Lists.index (hQ : Lists P Q) : k = (keeps P).index := by
  let _ : MulAction (Equiv.Perm (Fin n)) (MvPolynomial (Fin n) K) :=
    { smul := fun π P => rename π P
      one_smul := rename_one
      mul_smul := rename_mul }
  have h1 : keeps P = MulAction.stabilizer (Equiv.Perm (Fin n)) P := by ext π; rfl
  have h2 : Set.range Q = MulAction.orbit (Equiv.Perm (Fin n)) P := hQ.range
  rw [h1, MulAction.index_stabilizer, ← h2, ← Set.image_univ,
    Set.ncard_image_of_injective _ hQ.inj, Set.ncard_univ, Nat.card_fin]

/-- Step 1. A permutation of the variables permutes the `P_j`. -/
theorem Lists.moves (hQ : Lists P Q) (π : Equiv.Perm (Fin n)) :
    ∃ e : Equiv.Perm (Fin k), ∀ j, rename π (Q j) = Q (e j) := by
  have h (j : Fin k) : ∃ i, rename π (Q j) = Q i := by
    obtain ⟨ρ, hρ⟩ := hQ.form j
    obtain ⟨i, hi⟩ : rename (π * ρ) P ∈ Set.range Q := hQ.range ▸ ⟨π * ρ, rfl⟩
    exact ⟨i, by rw [hi, hρ, rename_mul]⟩
  choose e he using h
  have inj : Function.Injective e := fun i j hij => hQ.inj <|
    MvPolynomial.rename_injective π π.injective (by rw [he, he, hij])
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp inj), he⟩

/-- If `Q_j = ρP`, the permutations that keep `Q_j` are `ρHρ⁻¹`. -/
theorem keeps_conj (ρ : Equiv.Perm (Fin n)) :
    keeps (rename ρ P) = (keeps P).map (MulAut.conj ρ).toMonoidHom := by
  ext π
  rw [Subgroup.mem_map_equiv, mem_keeps, mem_keeps, ← rename_mul]
  have e : (MulAut.conj ρ).symm π = ρ⁻¹ * (π * ρ) := by simp [mul_assoc]
  rw [e, rename_mul ρ⁻¹]
  constructor
  · intro h
    rw [h, ← rename_mul, inv_mul_cancel, rename_one]
  · intro h
    have := congrArg (rename ρ) h
    rwa [← rename_mul, mul_inv_cancel, rename_one] at this

end Letters

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n k : ℕ} {f : K[X]} {α : Fin n → L}
  {P : MvPolynomial (Fin n) K} {Q : Fin k → MvPolynomial (Fin n) K}

/-- Step 2. `σ(P_j(α₁, …, α_n)) = (σP_j)(α₁, …, α_n)`. -/
theorem value (h : Roots f α) (σ : L ≃ₐ[K] L) (R : MvPolynomial (Fin n) K) :
    σ (MvPolynomial.aeval α R) = MvPolynomial.aeval α (rename (toPerm h σ) R) := by
  rw [MvPolynomial.aeval_rename]
  have e : α ∘ toPerm h σ = fun i => σ (α i) := funext (acts h σ)
  rw [e]
  exact MvPolynomial.comp_aeval_apply (φ := σ.toAlgHom) α R

/-- A polynomial with `n` different roots and the degree `n` has no multiple root. -/
theorem separable [IsSplittingField K L f] (mon : f.Monic) (deg : f.natDegree = n)
    (h : Roots f α) : f.Separable := by
  classical
  refine (card_rootSet_eq_natDegree_iff_of_splits mon.ne_zero (IsSplittingField.splits L f)).mp ?_
  rw [deg, ← Nat.card_eq_fintype_card, ← h.range, Nat.card_range_of_injective h.inj, Nat.card_fin]

/-- If the automorphisms permute the factors of a product, it has its coefficients in `K`. -/
theorem descends [FiniteDimensional K L] [IsGalois K L] {B : Finset (Fin k)} {v : Fin k → L}
    (hB : ∀ σ : L ≃ₐ[K] L, ∃ e : Equiv.Perm (Fin k), (∀ j, σ (v j) = v (e j)) ∧
      ∀ j, j ∈ B ↔ e j ∈ B) :
    ∃ g : K[X], g.map (algebraMap K L) = ∏ j ∈ B, (X - C (v j)) := by
  apply (mem_lifts _).mp
  rw [lifts_iff_coeff_lifts]
  intro m
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  obtain ⟨e, he, hm⟩ := hB σ
  have fix : (∏ j ∈ B, (X - C (v j))).map (σ : L →+* L) = ∏ j ∈ B, (X - C (v j)) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_equiv e hm fun j _ => ?_
    simp [he]
  conv_rhs => rw [← fix]
  rw [coeff_map]; rfl

/-- The orbits of `G` on the set of the `P_j`, as sets of numbers `j`. -/
def Orbits (h : Roots f α) (Q : Fin k → MvPolynomial (Fin n) K) : Set (Finset (Fin k)) :=
  {B | ∃ j, ∀ i, i ∈ B ↔ ∃ σ ∈ group h, rename σ (Q j) = Q i}

/-- Step 4. The factor of an orbit: it lies over `K`, and it divides every polynomial over `K` that has
a root in the orbit. -/
theorem factor [FiniteDimensional K L] [IsGalois K L] (h : Roots f α) (hQ : Lists P Q)
    (inj : Function.Injective fun j => MvPolynomial.aeval α (Q j)) {B : Finset (Fin k)} (hB : B ∈ Orbits h Q) :
    ∃ g : K[X], g.map (algebraMap K L) = ∏ j ∈ B, (X - C (MvPolynomial.aeval α (Q j))) ∧ g.Monic ∧
      Irreducible g ∧ ∀ q : K[X], ∀ j ∈ B, Polynomial.aeval (MvPolynomial.aeval α (Q j)) q = 0 → g ∣ q := by
  obtain ⟨j₀, hj₀⟩ := hB
  -- The elements of `G` permute the factors.
  obtain ⟨g, hg⟩ : ∃ g : K[X], g.map (algebraMap K L) = ∏ j ∈ B, (X - C (MvPolynomial.aeval α (Q j))) := by
    refine descends fun σ => ?_
    obtain ⟨e, he⟩ := hQ.moves (toPerm h σ)
    refine ⟨e, fun j => by rw [value h, he], fun j => ?_⟩
    rw [hj₀, hj₀]
    constructor
    · rintro ⟨τ, hτ, hj⟩
      exact ⟨toPerm h σ * τ, mul_mem ⟨σ, rfl⟩ hτ, by rw [rename_mul, hj, he]⟩
    · rintro ⟨τ, hτ, hj⟩
      refine ⟨(toPerm h σ)⁻¹ * τ, mul_mem (inv_mem ⟨σ, rfl⟩) hτ, ?_⟩
      rw [rename_mul, hj, ← he, ← rename_mul, inv_mul_cancel, rename_one]
  have mon : g.Monic := by
    apply monic_of_injective (algebraMap K L).injective
    rw [hg]
    exact monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  -- A polynomial over `K` with a root in the orbit has the whole orbit as roots.
  have div (q : K[X]) (j) (hj : j ∈ B) (hq : Polynomial.aeval (MvPolynomial.aeval α (Q j)) q = 0) : g ∣ q := by
    rw [← map_dvd_map (algebraMap K L) (algebraMap K L).injective mon, hg]
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ ne => pairwise_coprime_X_sub_C inj ne) fun i hi => ?_
    rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
    obtain ⟨τ, hτ, h1⟩ := (hj₀ j).mp hj
    obtain ⟨ρ, hρ, h2⟩ := (hj₀ i).mp hi
    obtain ⟨σ, hσ⟩ := mul_mem hρ (inv_mem hτ)
    have e : MvPolynomial.aeval α (Q i) = σ (MvPolynomial.aeval α (Q j)) := by
      rw [value h, hσ, ← h1, ← rename_mul, inv_mul_cancel_right, h2]
    rw [e, aeval_algHom_apply, hq, map_zero]
  have mem : j₀ ∈ B := (hj₀ j₀).mpr ⟨1, one_mem _, rename_one _⟩
  have root : Polynomial.aeval (MvPolynomial.aeval α (Q j₀)) g = 0 := by
    rw [← eval_map_algebraMap, hg, eval_prod]
    exact Finset.prod_eq_zero mem (by simp)
  refine ⟨g, hg, mon, ?_, div⟩
  -- So `g` is irreducible.
  have nu : ¬ IsUnit g := fun u => by
    rw [mon.eq_one_of_isUnit u, map_one] at root
    exact one_ne_zero root
  refine ⟨nu, fun {a b} hab => ?_⟩
  rw [hab, map_mul] at root
  have key {a b : K[X]} (hab : g = a * b) (ha : Polynomial.aeval (MvPolynomial.aeval α (Q j₀)) a = 0) :
      IsUnit b := by
    obtain ⟨c, hc⟩ := div a j₀ mem ha
    have : g * (c * b) = g * 1 := by rw [← mul_assoc, ← hc, ← hab, mul_one]
    exact IsUnit.of_mul_eq_one_right c (mul_left_cancel₀ mon.ne_zero this)
  rcases mul_eq_zero.mp root with ha | hb
  · exact Or.inr (key hab ha)
  · exact Or.inl (key (hab.trans (mul_comm a b)) hb)

/-- `fld.equation.resolvent.proof`. Here `f` has the leading coefficient 1, the degree `n` and the `n`
different roots `α i` in its splitting field `L`; `Q` lists the different polynomials among the `πP`,
and `v_j` is `MvPolynomial.aeval α (Q j)`. -/
theorem main (f : K[X]) (mon : f.Monic) (deg : f.natDegree = n) [IsSplittingField K L f]
    (α : Fin n → L) (h : Roots f α) (P : MvPolynomial (Fin n) K)
    (Q : Fin k → MvPolynomial (Fin n) K) (hQ : Lists P Q) :
    -- the number of the polynomials
    k = (keeps P).index ∧
    -- (a)
    ∃ r : K[X], r.map (algebraMap K L) = ∏ j, (X - C (MvPolynomial.aeval α (Q j))) ∧
    -- (b)
    (∀ j, ((∀ σ ∈ group h, rename σ (Q j) = Q j) →
        MvPolynomial.aeval α (Q j) ∈ (algebraMap K L).range ∧
        ∃ ρ : Equiv.Perm (Fin n), Q j = rename ρ P ∧
          group h ≤ (keeps P).map (MulAut.conj ρ).toMonoidHom) ∧
      (MvPolynomial.aeval α (Q j) ∈ (algebraMap K L).range → (∀ i, MvPolynomial.aeval α (Q i) = MvPolynomial.aeval α (Q j) → i = j) →
        ∀ σ ∈ group h, rename σ (Q j) = Q j)) ∧
    -- (c)
    (Function.Injective (fun j => MvPolynomial.aeval α (Q j)) →
      ∃ F : Orbits h Q ≃ {g : K[X] // g.Monic ∧ Irreducible g ∧ g ∣ r},
        ∀ B : Orbits h Q, (F B : K[X]).natDegree = B.1.card ∧
          (F B : K[X]).map (algebraMap K L) = ∏ j ∈ B.1, (X - C (MvPolynomial.aeval α (Q j)))) := by
  have := IsSplittingField.finiteDimensional L f
  have : IsGalois K L := IsGalois.of_separable_splitting_field (separable mon deg h)
  -- Step 1
  obtain ⟨r, hr⟩ : ∃ r : K[X], r.map (algebraMap K L) = ∏ j, (X - C (MvPolynomial.aeval α (Q j))) := by
    refine descends fun σ => ?_
    obtain ⟨e, he⟩ := hQ.moves (toPerm h σ)
    exact ⟨e, fun j => by rw [value h, he], fun j => by simp⟩
  refine ⟨hQ.index, r, hr, fun j => ⟨fun fix => ⟨?_, ?_⟩, fun hv alone => ?_⟩, fun inj => ?_⟩
  -- Step 3
  · refine (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => ?_
    rw [value h, fix _ ⟨σ, rfl⟩]
  · obtain ⟨ρ, hρ⟩ := hQ.form j
    refine ⟨ρ, hρ, fun σ hσ => ?_⟩
    rw [← keeps_conj, ← hρ]
    exact fix σ hσ
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨e, he⟩ := hQ.moves (toPerm h σ)
    have hs := (IsGalois.mem_range_algebraMap_iff_fixed _).mp hv σ
    rw [value h, he] at hs
    rw [he, alone _ hs]
  -- Step 4
  · choose F hF mF iF dF using fun B : Orbits h Q => factor h hQ inj B.2
    have nonempty (B : Orbits h Q) : ∃ j, j ∈ B.1 := by
      obtain ⟨j, hj⟩ := B.2
      exact ⟨j, (hj j).mpr ⟨1, one_mem _, rename_one _⟩⟩
    have roots (B : Orbits h Q) (j) :
        Polynomial.aeval (MvPolynomial.aeval α (Q j)) (F B) = 0 ↔ j ∈ B.1 := by
      rw [← eval_map_algebraMap, hF, eval_prod, Finset.prod_eq_zero_iff]
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero]
      exact ⟨fun ⟨i, hi, e⟩ => inj e ▸ hi, fun hj => ⟨j, hj, rfl⟩⟩
    have rootr (j) : Polynomial.aeval (MvPolynomial.aeval α (Q j)) r = 0 := by
      rw [← eval_map_algebraMap, hr, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    let F' (B : Orbits h Q) : {g : K[X] // g.Monic ∧ Irreducible g ∧ g ∣ r} :=
      ⟨F B, mF B, iF B, by obtain ⟨j, hj⟩ := nonempty B; exact dF B r j hj (rootr j)⟩
    have bij : Function.Bijective F' := by
      constructor
      · intro B B' e
        have e : F B = F B' := congrArg Subtype.val e
        exact Subtype.ext (Finset.ext fun j => by rw [← roots B, e, roots B'])
      · -- An irreducible factor has some `v_j` as a root, so it is divisible by the factor of its orbit.
        rintro ⟨g, mg, ig, dg⟩
        classical
        have dv := Polynomial.map_dvd (algebraMap K L) dg
        rw [hr] at dv
        have ne : ∏ j, (X - C (MvPolynomial.aeval α (Q j))) ≠ 0 :=
          (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _).ne_zero
        have sp : (g.map (algebraMap K L)).Splits :=
          (Splits.prod fun j _ => Splits.X_sub_C _).of_dvd ne dv
        obtain ⟨x, hx⟩ := sp.exists_eval_eq_zero (by
          rw [degree_map]; exact (degree_pos_of_irreducible ig).ne')
        obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, eval x (X - C (MvPolynomial.aeval α (Q j))) = 0 := by
          rw [← Finset.prod_eq_zero_iff, ← eval_prod]
          exact eval_eq_zero_of_dvd_of_eval_eq_zero dv hx
        obtain rfl : x = MvPolynomial.aeval α (Q j) := by simpa [sub_eq_zero] using hj
        let B : Orbits h Q := ⟨Finset.univ.filter fun i => ∃ σ ∈ group h, rename σ (Q j) = Q i,
          j, fun i => by simp⟩
        have hjB : j ∈ B.1 := by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨1, one_mem _, rename_one _⟩
        refine ⟨B, Subtype.ext ?_⟩
        have d := dF B g j hjB (by rwa [← eval_map_algebraMap])
        exact eq_of_monic_of_associated (mF B) mg ((iF B).associated_of_dvd ig d)
    refine ⟨Equiv.ofBijective F' bij, fun B => ⟨?_, hF B⟩⟩
    change (F B).natDegree = _
    rw [← natDegree_map (algebraMap K L), hF, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp

end

end Arche.Lessons.Next.N3Equation.Resolvent
