import Arche.Lessons.Galois.Correspondence
import Arche.Lessons.Galois.Radicals
import Arche.Lessons.First.W7Symmetry.Roots
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Square roots and cube roots are enough

Certifies `x.fld.radical.two-and-three.solution`: equations of degree 2, 3 and 4 need square roots
and cube roots only, and a quartic with the group `S₄` needs a square root, a cube root and two
square roots.
-/

namespace Arche.Lessons.Next.N3Radicals.TwoAndThree

noncomputable section
open Polynomial IntermediateField Module Equiv

universe u v
variable {K : Type u} [Field K]

/-- The fields that one reaches from `K` by adjoining square roots and cube roots, one after the
other. -/
inductive SquareCube {A : Type v} [Field A] [Algebra K A] : IntermediateField K A → Prop
  | start : SquareCube ⊥
  | step {M : IntermediateField K A} (h : SquareCube M) (x : A) (m : ℕ) (hm : m = 2 ∨ m = 3)
      (hx : x ^ m ∈ M) : SquareCube (M ⊔ K⟮x⟯)

section step
variable {L : Type v} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- One step of the correspondence. If `J` is normal in `H` with a quotient of prime order `p`, and
`K` contains a primitive `p`-th root of unity, then the field of `J` arises from the field of `H` by
adjoining a `p`-th root. -/
theorem kummer_step {J H : Subgroup (L ≃ₐ[K] L)} (le : J ≤ H)
    (nrm : ∀ s ∈ H, ∀ t ∈ J, s * t * s⁻¹ ∈ J) {p : ℕ} (hp : p.Prime)
    (card : p * Nat.card J = Nat.card H) {ζ : K} (hz : IsPrimitiveRoot ζ p) :
    ∃ a : L, a ^ p ∈ fixedField H ∧ fixedField J = fixedField H ⊔ K⟮a⟯ := by
  have cor := Galois.Correspondence.correspondence (K := K) (L := L)
  let F := fixedField H
  let T : IntermediateField F L := extendScalars (fixedField_le le)
  have gal : IsGalois F L := (cor.2.2.2.2 H).1
  -- the step is Galois, because `J` is normal in `H`
  have normal : Normal F T := by
    refine normal_iff_forall_map_le'.mpr fun σ => ?_
    have hs : σ.restrictScalars K ∈ H := by
      rw [← cor.1 H]
      exact (mem_fixingSubgroup_iff _ _).mpr fun x hx => σ.commutes ⟨x, hx⟩
    rintro _ ⟨x, hx, rfl⟩
    change σ x ∈ fixedField J
    refine (mem_fixedField_iff _ _).mpr fun τ ht => ?_
    have h1 := nrm _ (H.inv_mem hs) τ ht
    rw [inv_inv] at h1
    have h2 := (mem_fixedField_iff _ _).mp (show x ∈ fixedField J from hx) _ h1
    change σ.symm (τ (σ x)) = x at h2
    exact σ.symm_apply_eq.mp h2
  have : IsGalois F T := ⟨⟩
  -- of degree `p`
  have deg : finrank F T = p := by
    have h1 := finrank_mul_finrank F T L
    have h2 : finrank T L = Nat.card J := (cor.2.2.2.2 J).2.1
    have h3 : finrank F L = Nat.card H := (cor.2.2.2.2 H).2.1
    rw [h2, h3, ← card] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic (T ≃ₐ[F] T) :=
    isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank F T).trans deg)
  have prim : (primitiveRoots (finrank F T) F).Nonempty := by
    rw [deg]
    exact ⟨_, (mem_primitiveRoots hp.pos).mpr
      (hz.map_of_injective (algebraMap K F).injective)⟩
  -- the theorem of Kummer
  obtain ⟨a, ⟨b, hb⟩, gen⟩ := exists_root_adjoin_eq_top_of_isCyclic F T prim
  refine ⟨a, ?_, ?_⟩
  · rw [deg] at hb
    have := congrArg (algebraMap T L) hb
    rw [map_pow] at this
    exact this ▸ b.2
  · have h1 : adjoin F {(a : L)} = T := by rw [← lift_adjoin_simple, gen, lift_top]
    have h2 := restrictScalars_adjoin_eq_sup K F {(a : L)}
    rw [h1] at h2
    exact h2

/-- Step 2, the chain. The primes that occur divide 24, so they are 2 or 3. -/
theorem chain [CharZero K] {ω : K} (hω : IsPrimitiveRoot ω 3) (n : ℕ) :
    ∀ H : Subgroup (L ≃ₐ[K] L), Nat.card H = n → n ∣ 24 → Group.IsSolvable H →
      SquareCube (fixedField H) → SquareCube (⊤ : IntermediateField K L) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H hn dvd solv h
    rcases subsingleton_or_nontrivial H with sub | nt
    · have : fixedField H = ⊤ := top_unique fun x _ => (mem_fixedField_iff _ _).mpr fun σ hσ => by
        rw [show σ = 1 from congrArg Subtype.val (Subsingleton.elim (⟨σ, hσ⟩ : H) 1)]; rfl
      rwa [this] at h
    -- a normal subgroup of prime index
    obtain ⟨J, hJ, prime⟩ := Galois.Radicals.primeStep H
    let J' := J.map H.subtype
    have cJ : Nat.card J' = Nat.card J := Subgroup.card_map_of_injective H.subtype_injective
    have mul : Nat.card (H ⧸ J) * Nat.card J' = Nat.card H := by
      rw [cJ]; exact (Subgroup.card_eq_card_quotient_mul_card_subgroup J).symm
    have two3 : Nat.card (H ⧸ J) = 2 ∨ Nat.card (H ⧸ J) = 3 := by
      have d : Nat.card (H ⧸ J) ∣ 2 ^ 3 * 3 := (Dvd.intro _ mul).trans (hn ▸ dvd)
      rcases (Nat.Prime.dvd_mul prime).mp d with d | d
      · exact .inl ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow d))
      · exact .inr ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp d)
    obtain ⟨ζ, hζ⟩ : ∃ ζ : K, IsPrimitiveRoot ζ (Nat.card (H ⧸ J)) := by
      rcases two3 with e | e
      · exact ⟨-1, e ▸ IsPrimitiveRoot.neg_one 0 (by norm_num)⟩
      · exact ⟨ω, e ▸ hω⟩
    have nrm : ∀ s ∈ H, ∀ t ∈ J', s * t * s⁻¹ ∈ J' := by
      intro s hs t ht
      obtain ⟨t, hj, rfl⟩ := Subgroup.mem_map.mp ht
      let s' : H := ⟨s, hs⟩
      exact Subgroup.mem_map.mpr ⟨s' * t * s'⁻¹, hJ.conj_mem t hj s', by simp [s']⟩
    obtain ⟨a, ha, field⟩ := kummer_step (Subgroup.map_subtype_le J) nrm prime mul hζ
    refine ih (Nat.card J') ?_ J' rfl ((Dvd.intro_left _ mul).trans (hn ▸ dvd)) ?_ ?_
    · rw [← hn, ← mul]
      exact lt_mul_of_one_lt_left Nat.card_pos prime.one_lt
    · exact Group.isSolvable_of_surjective
        (f := (J.equivMapOfInjective H.subtype H.subtype_injective).toMonoidHom)
        (J.equivMapOfInjective H.subtype H.subtype_injective).surjective
    · rw [field]
      exact .step h a _ two3 ha

end step

/-! ### The chain of subgroups of `S₄` -/

/-- The group `V` of four elements: the identity and the three double transpositions. -/
def V : Subgroup (Perm (Fin 4)) where
  carrier := {π | Perm.sign π = 1 ∧ π * π = 1}
  one_mem' := by decide
  mul_mem' {a b} := by revert a b; decide
  inv_mem' {a} := by revert a; decide

/-- A subgroup with two elements between `V` and 1. -/
def C : Subgroup (Perm (Fin 4)) where
  carrier := {π | π = 1 ∨ π = swap 0 1 * swap 2 3}
  one_mem' := .inl rfl
  mul_mem' {a b} := by revert a b; decide
  inv_mem' {a} := by revert a; decide

lemma mem_V {π : Perm (Fin 4)} : π ∈ V ↔ Perm.sign π = 1 ∧ π * π = 1 := Iff.rfl
lemma mem_C {π : Perm (Fin 4)} : π ∈ C ↔ π = 1 ∨ π = swap 0 1 * swap 2 3 := Iff.rfl
instance : DecidablePred (· ∈ V) := fun _ => decidable_of_iff _ mem_V.symm
instance : DecidablePred (· ∈ C) := fun _ => decidable_of_iff _ mem_C.symm

/-- `1 < C < V < A₄ < S₄`, each normal in the next, with 1, 2, 4, 12 and 24 elements. -/
theorem subgroups :
    (C ≤ V ∧ V ≤ alternatingGroup (Fin 4)) ∧
    ((∀ s : Perm (Fin 4), ∀ t ∈ alternatingGroup (Fin 4), s * t * s⁻¹ ∈ alternatingGroup (Fin 4)) ∧
      (∀ s ∈ alternatingGroup (Fin 4), ∀ t ∈ V, s * t * s⁻¹ ∈ V) ∧
      (∀ s ∈ V, ∀ t ∈ C, s * t * s⁻¹ ∈ C)) ∧
    Nat.card C = 2 ∧ Nat.card V = 4 ∧ Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    Nat.card (Perm (Fin 4)) = 24 := by
  simp only [Nat.card_eq_fintype_card, IsMemLE.le_iff_mem_imp_mem, mem_V, mem_C, Perm.mem_alternatingGroup]
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 20000 in
/-- `S₄` is solvable: the commutators lie in `A₄`, then in `V`, then they are trivial. -/
theorem solvable : Group.IsSolvable (Perm (Fin 4)) := by
  have h1 : Subgroup.derivedSeries (Perm (Fin 4)) 1 ≤ alternatingGroup (Fin 4) := by
    rw [Subgroup.derivedSeries_succ]
    refine Subgroup.commutator_le.mpr fun s _ t _ => ?_
    rw [Perm.mem_alternatingGroup]
    exact (by decide : ∀ s t : Perm (Fin 4), Perm.sign (s * t * s⁻¹ * t⁻¹) = 1) s t
  have h2 : Subgroup.derivedSeries (Perm (Fin 4)) 2 ≤ V := by
    rw [Subgroup.derivedSeries_succ]
    refine (Subgroup.commutator_mono h1 h1).trans (Subgroup.commutator_le.mpr fun s hs t ht => ?_)
    rw [Perm.mem_alternatingGroup] at hs ht
    rw [mem_V]; revert s t; decide
  refine ⟨3, eq_bot_iff.mpr ?_⟩
  rw [Subgroup.derivedSeries_succ]
  refine (Subgroup.commutator_mono h2 h2).trans (Subgroup.commutator_le.mpr fun s hs t ht => ?_)
  rw [mem_V] at hs ht
  rw [Subgroup.mem_bot]; revert s t; decide

lemma cube_root {F : Type*} [Field F] {ω : F} (h : ω ^ 3 = 1) (ne : ω ≠ 1) :
    IsPrimitiveRoot ω 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime h ne)

/-! ### Part (a) -/

/-- Step 2. Over a field with a primitive cube root of unity. -/
theorem step2 [CharZero K] {ω : K} (hω : IsPrimitiveRoot ω 3) {f : K[X]} (hf : f.natDegree ≤ 4)
    {L : Type v} [Field L] [Algebra K L] [IsSplittingField K L f] :
    SquareCube (⊤ : IntermediateField K L) := by
  classical
  have := IsSplittingField.finiteDimensional L f
  have : Normal K L := Normal.of_isSplittingField f
  have : IsGalois K L := ⟨⟩
  -- the group acts faithfully on at most four roots
  have card : Fintype.card (f.rootSet L) ≤ Fintype.card (Fin 4) := by
    simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe, Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans hf))
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le card
  let ρ := (Perm.viaEmbeddingHom ι).comp (First.W7Symmetry.Roots.action (L := L) f)
  have inj : Function.Injective ρ :=
    (Perm.viaEmbeddingHom_injective ι).comp (First.W7Symmetry.Roots.faithful ‹_›)
  have := solvable
  have solv : Group.IsSolvable (L ≃ₐ[K] L) := Group.isSolvable_of_isSolvable_injective inj
  have dvd : Nat.card (L ≃ₐ[K] L) ∣ 24 := by
    rw [← subgroups.2.2.2.2.2]; exact Subgroup.card_dvd_of_injective ρ inj
  refine chain hω _ (⊤ : Subgroup (L ≃ₐ[K] L)) Subgroup.card_top dvd inferInstance ?_
  rw [IsGalois.fixedField_top]
  exact .start

/-- A homomorphism of extensions carries such a chain to such a chain. -/
lemma SquareCube.map {A B : Type*} [Field A] [Algebra K A] [Field B] [Algebra K B] (φ : A →ₐ[K] B)
    {M : IntermediateField K A} (h : SquareCube M) : SquareCube (M.map φ) := by
  induction h with
  | start => rw [IntermediateField.map_bot]; exact .start
  | step _ x m hm hx ih =>
    rw [IntermediateField.map_sup, adjoin_map, Set.image_singleton]
    exact .step ih (φ x) m hm (by rw [← map_pow]; exact ⟨_, hx, rfl⟩)

/-- A chain over a field `B` that is reached from `K` continues the chain from `K` to `B`. -/
lemma SquareCube.trans {A : Type*} [Field A] [Algebra K A] {B : IntermediateField K A}
    (hB : SquareCube B) {M : IntermediateField B A} (h : SquareCube M) :
    SquareCube (M.restrictScalars K) := by
  induction h with
  | start => rwa [restrictScalars_bot_eq_self]
  | @step M _ x m hm hx ih =>
    have e : (M ⊔ B⟮x⟯).restrictScalars K = M.restrictScalars K ⊔ K⟮x⟯ := by
      rw [← restrictScalars_sup, restrictScalars_adjoin_eq_sup, ← sup_assoc]
      congr 1
      exact sup_eq_left.mpr fun b hb => M.algebraMap_mem ⟨b, hb⟩
    rw [e]
    exact .step ih x m hm hx

/-- Part (a). First adjoin `√-3`, which gives the cube root of unity `(-1 + √-3)/2`. -/
theorem part_a [CharZero K] {f : K[X]} (hf : f.natDegree ≤ 4) :
    ∃ M : IntermediateField K (AlgebraicClosure K), SquareCube M ∧
      adjoin K (f.rootSet (AlgebraicClosure K)) ≤ M := by
  let A := AlgebraicClosure K
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : A) (n := 2) (by norm_num)
  let B : IntermediateField K A := ⊥ ⊔ K⟮s⟯
  have hB : SquareCube B := .step .start s 2 (.inl rfl) (by
    rw [hs]; exact neg_mem (ofNat_mem _ 3))
  let t : B := ⟨s, (le_sup_right : K⟮s⟯ ≤ _) (mem_adjoin_simple_self K s)⟩
  have ht : t ^ 2 = -3 := Subtype.ext hs
  let ω : B := (-1 + t) / 2
  have hω : IsPrimitiveRoot ω 3 := by
    have e : ω ^ 2 + ω + 1 = 0 := by
      simp only [ω]; field_simp; linear_combination ht
    refine cube_root (by linear_combination (ω - 1) * e) ?_
    intro h1
    rw [h1] at e
    norm_num at e
  let L := adjoin B ((f.map (algebraMap K B)).rootSet A)
  have : IsSplittingField B L (f.map (algebraMap K B)) :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have top := step2 hω (natDegree_map_le.trans hf) (f := f.map (algebraMap K B)) (L := L)
  have hL : SquareCube L := by
    have := top.map L.val
    rwa [← AlgHom.fieldRange_eq_map, fieldRange_val] at this
  refine ⟨L.restrictScalars K, hB.trans hL, adjoin_le_iff.mpr fun x hx => ?_⟩
  refine subset_adjoin B _ (mem_rootSet.mpr ⟨?_, ?_⟩)
  · exact Polynomial.map_ne_zero (mem_rootSet.mp hx).1
  · rw [aeval_map_algebraMap]; exact (mem_rootSet.mp hx).2

/-! ### Part (b) -/

/-- Step 3. A square root, a cube root and two square roots, read from the chain of subgroups. -/
theorem part_b [CharZero K] {ω : K} (hω : IsPrimitiveRoot ω 3) {L : Type v} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (e : (L ≃ₐ[K] L) ≃* Perm (Fin 4)) :
    ∃ a b c d : L, ∃ F₁ F₂ F₃ : IntermediateField K L,
      (F₁ = K⟮a⟯ ∧ F₂ = F₁ ⊔ K⟮b⟯ ∧ F₃ = F₂ ⊔ K⟮c⟯ ∧ ⊤ = F₃ ⊔ K⟮d⟯) ∧
      (a ^ 2 ∈ (⊥ : IntermediateField K L) ∧ b ^ 3 ∈ F₁ ∧ c ^ 2 ∈ F₂ ∧ d ^ 2 ∈ F₃) ∧
      (F₁ = fixedField ((alternatingGroup (Fin 4)).comap e.toMonoidHom) ∧
        F₂ = fixedField (V.comap e.toMonoidHom) ∧ F₃ = fixedField (C.comap e.toMonoidHom)) ∧
      finrank K F₁ = 2 ∧ finrank K F₂ = 6 ∧ finrank K F₃ = 12 ∧ finrank K L = 24 := by
  obtain ⟨⟨CV, VA⟩, ⟨nA, nV, nC⟩, cC, cV, cA, cS⟩ := subgroups
  let P (H : Subgroup (Perm (Fin 4))) : Subgroup (L ≃ₐ[K] L) := H.comap e.toMonoidHom
  have cP (H) : Nat.card (P H) = Nat.card H :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun _ => Iff.rfl)
  have cG : Nat.card (L ≃ₐ[K] L) = 24 := (Nat.card_congr e.toEquiv).trans cS
  have step {J H : Subgroup (Perm (Fin 4))} (le : J ≤ H) (n : ∀ s ∈ H, ∀ t ∈ J, s * t * s⁻¹ ∈ J)
      {p : ℕ} (hp : p.Prime) (c : p * Nat.card J = Nat.card H) {ζ : K} (hz : IsPrimitiveRoot ζ p) :
      ∃ a : L, a ^ p ∈ fixedField (P H) ∧ fixedField (P J) = fixedField (P H) ⊔ K⟮a⟯ :=
    kummer_step (Subgroup.comap_mono le) (fun s hs t ht => by
      change e (s * t * s⁻¹) ∈ J
      rw [map_mul, map_mul, map_inv]; exact n _ hs _ ht) hp (by rw [cP, cP, c]) hz
  have neg : IsPrimitiveRoot (-1 : K) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  obtain ⟨a, ha, ea⟩ := step (J := alternatingGroup (Fin 4)) (H := ⊤) le_top (fun s _ => nA s)
    Nat.prime_two (by rw [cA, Subgroup.card_top, cS]) neg
  obtain ⟨b, hb, eb⟩ := step VA nV Nat.prime_three (by rw [cV, cA]) hω
  obtain ⟨c, hc, ec⟩ := step CV nC Nat.prime_two (by rw [cC, cV]) neg
  obtain ⟨d, hd, ed⟩ := step (J := ⊥) (H := C) bot_le
    (fun s _ t ht => by rw [Subgroup.mem_bot.mp ht]; simp) Nat.prime_two
    (by rw [cC, Subgroup.card_bot]) neg
  have top : fixedField (P ⊤) = ⊥ := by
    rw [show P ⊤ = ⊤ from Subgroup.comap_top _, IsGalois.fixedField_top]
  have bot : fixedField (P ⊥) = ⊤ := by
    rw [show P ⊥ = ⊥ from (Subgroup.eq_bot_iff_card _).mpr (by rw [cP, Subgroup.card_bot]),
      fixedField_bot]
  rw [top] at ha ea
  rw [bot] at ed
  have deg (H : Subgroup (Perm (Fin 4))) (n : ℕ) (h : n * Nat.card H = 24) : finrank K (fixedField (P H)) = n := by
    have h1 := (Galois.Correspondence.correspondence (K := K) (L := L)).2.2.2.2 (P H)
    have h2 := (P H).index_mul_card
    rw [cG, ← h1.2.2, cP, ← h] at h2
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h2
  exact ⟨a, b, c, d, _, _, _, ⟨by rw [ea, bot_sup_eq], eb, ec, ed⟩, ⟨ha, hb, hc, hd⟩,
    ⟨rfl, rfl, rfl⟩, deg _ 2 (by rw [cA]), deg _ 6 (by rw [cV]), deg _ 12 (by rw [cC]),
    by rw [← IsGalois.card_aut_eq_finrank, cG]⟩

/-- `x.fld.radical.two-and-three.solution`. Let `K` have characteristic 0 and `f` degree 2, 3 or 4.
(a) The splitting field of `f` lies in a field that is reached from `K` by square roots and cube
roots only. (b) If `f` has degree 4 and the group `S₄`, and `K` contains a cube root `ω ≠ 1` of 1,
the chain `S₄ > A₄ > V > C > 1` with the indices 2, 3, 2, 2 shows that the splitting field is
reached by a square root, a cube root and two square roots, in this order. -/
theorem main [CharZero K] (f : K[X]) (hf : f.natDegree = 2 ∨ f.natDegree = 3 ∨ f.natDegree = 4) :
    (∃ M : IntermediateField K (AlgebraicClosure K), SquareCube M ∧
      adjoin K (f.rootSet (AlgebraicClosure K)) ≤ M) ∧
    ∀ (L : Type v) [Field L] [Algebra K L] [IsSplittingField K L f], f.natDegree = 4 →
      ∀ e : (L ≃ₐ[K] L) ≃* Perm (Fin 4), ∀ ω : K, ω ^ 3 = 1 → ω ≠ 1 →
      ((C ≤ V ∧ V ≤ alternatingGroup (Fin 4)) ∧
        ((∀ s : Perm (Fin 4), ∀ t ∈ alternatingGroup (Fin 4),
            s * t * s⁻¹ ∈ alternatingGroup (Fin 4)) ∧
          (∀ s ∈ alternatingGroup (Fin 4), ∀ t ∈ V, s * t * s⁻¹ ∈ V) ∧
          (∀ s ∈ V, ∀ t ∈ C, s * t * s⁻¹ ∈ C)) ∧
        Nat.card C = 2 ∧ Nat.card V = 4 ∧ Nat.card (alternatingGroup (Fin 4)) = 12 ∧
        Nat.card (Perm (Fin 4)) = 24) ∧
      ∃ a b c d : L, ∃ F₁ F₂ F₃ : IntermediateField K L,
        (F₁ = K⟮a⟯ ∧ F₂ = F₁ ⊔ K⟮b⟯ ∧ F₃ = F₂ ⊔ K⟮c⟯ ∧ ⊤ = F₃ ⊔ K⟮d⟯) ∧
        (a ^ 2 ∈ (⊥ : IntermediateField K L) ∧ b ^ 3 ∈ F₁ ∧ c ^ 2 ∈ F₂ ∧ d ^ 2 ∈ F₃) ∧
        (F₁ = fixedField ((alternatingGroup (Fin 4)).comap e.toMonoidHom) ∧
          F₂ = fixedField (V.comap e.toMonoidHom) ∧ F₃ = fixedField (C.comap e.toMonoidHom)) ∧
        finrank K F₁ = 2 ∧ finrank K F₂ = 6 ∧ finrank K F₃ = 12 ∧ finrank K L = 24 := by
  refine ⟨part_a (by omega), fun L _ _ _ _ e ω h1 h2 => ⟨subgroups, ?_⟩⟩
  have := IsSplittingField.finiteDimensional L f
  have : Normal K L := Normal.of_isSplittingField f
  have : IsGalois K L := ⟨⟩
  exact part_b (cube_root h1 h2) e

end
end Arche.Lessons.Next.N3Radicals.TwoAndThree
