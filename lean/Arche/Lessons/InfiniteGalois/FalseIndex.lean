import Arche.Lessons.InfiniteGalois.Krull
import Arche.Lessons.InfiniteGalois.Shared
import Arche.Lessons.Galois.SquareRoots
namespace Arche.Lessons.InfiniteGalois.FalseIndex
open IntermediateField Module Topology
open Arche.Lessons.Galois

/-- The field generated over `ℚ` by the square roots of all primes, inside `ℝ`. -/
noncomputable abbrev L : IntermediateField ℚ ℝ := adjoin ℚ (SquareRoots.root '' {p | p.Prime})
abbrev G := L ≃ₐ[ℚ] L

/-- The element `√p` of `L`. -/
noncomputable def r (p : Nat.Primes) : L :=
  ⟨SquareRoots.root p, subset_adjoin _ _ ⟨p, p.2, rfl⟩⟩

theorem r_sq (p : Nat.Primes) : r p ^ 2 = ((p : ℕ) : L) :=
  Subtype.ext (by simp [r, SquareRoots.root])

theorem r_ne (p : Nat.Primes) : r p ≠ 0 := fun h => by
  have := r_sq p
  rw [h, zero_pow two_ne_zero] at this
  exact p.2.ne_zero (by exact_mod_cast this.symm)

/-! ### The finite layers -/

/-- The finite set of natural numbers behind a finite set of primes. -/
def nat (s : Finset Nat.Primes) : Finset ℕ := s.map ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_nat {s : Finset Nat.Primes} (p : Nat.Primes) : (p : ℕ) ∈ nat s ↔ p ∈ s :=
  Finset.mem_map' (⟨Subtype.val, Subtype.val_injective⟩ : Nat.Primes ↪ ℕ)

theorem nat_prime {s : Finset Nat.Primes} : ∀ n ∈ nat s, n.Prime := fun n hn => by
  obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hn
  exact p.2

theorem le (s : Finset Nat.Primes) : SquareRoots.L (nat s) ≤ L :=
  adjoin.mono _ _ _ (Set.image_mono fun _ hn => nat_prime _ hn)

/-- `ℚ(√p₁, …, √pᵣ)` as a subfield of `L`. -/
noncomputable abbrev F (s : Finset Nat.Primes) : IntermediateField ℚ L := (SquareRoots.L (nat s)).restrict (le s)

theorem F_mono {s t : Finset Nat.Primes} (h : s ⊆ t) : F s ≤ F t := fun x hx =>
  (mem_restrict (le t) x).mpr (adjoin.mono ℚ _ _
    (Set.image_mono (Finset.coe_subset.mpr (Finset.map_subset_map.mpr h)))
    ((mem_restrict (le s) x).mp hx))

theorem r_mem {s : Finset Nat.Primes} {p : Nat.Primes} (hp : p ∈ s) : r p ∈ F s :=
  (mem_restrict (le s) _).mpr (subset_adjoin _ _ ⟨p, (mem_nat p).mpr hp, rfl⟩)

instance (s : Finset Nat.Primes) : IsGalois ℚ (F s) := by
  have := SquareRoots.splitting (nat s)
  have := Normal.of_isSplittingField (F := ℚ) (E := SquareRoots.L (nat s))
    (∏ i ∈ nat s, SquareRoots.P i)
  have : IsGalois ℚ (SquareRoots.L (nat s)) := ⟨⟩
  exact IsGalois.of_algEquiv (restrictAlgEquiv (le s))

theorem cover (x : L) : ∃ s, x ∈ F s := by
  classical
  obtain ⟨T, hT, hx⟩ := exists_finset_of_mem_adjoin x.2
  let s : Finset Nat.Primes := T.preimage (fun p => SquareRoots.root p) (by
    intro p _ q _ h
    exact Subtype.ext (by exact_mod_cast (Real.sqrt_inj (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)).mp h))
  refine ⟨s, (mem_restrict (le s) x).mpr (adjoin.mono ℚ _ _ (fun y hy => ?_) hx)⟩
  obtain ⟨p, hp, rfl⟩ := hT hy
  exact ⟨p, (mem_nat (⟨p, hp⟩ : Nat.Primes)).mpr (Finset.mem_preimage.mpr hy), rfl⟩

theorem coverSet (T : Set L) (hT : T.Finite) : ∃ s, T ⊆ F s := by
  classical
  choose s hs using cover
  exact ⟨hT.toFinset.biUnion s, fun x hx => F_mono
    (Finset.subset_biUnion_of_mem s (hT.mem_toFinset.mpr hx)) (hs x)⟩

theorem two (x y : L) : ∃ s, x ∈ F s ∧ y ∈ F s := by
  obtain ⟨s, h⟩ := coverSet {x, y} (Set.toFinite _)
  exact ⟨s, h (by simp), h (by simp)⟩

instance : IsGalois ℚ L := Shared.galoisUnion fun x => (cover x).imp' F fun _ h => ⟨h, inferInstance⟩

/-- Two homomorphisms on a layer that agree on the square roots are equal. -/
theorem ext_layer {s : Finset Nat.Primes} (f g : F s →ₐ[ℚ] L)
    (h : ∀ p (hp : p ∈ s), f ⟨r p, r_mem hp⟩ = g ⟨r p, r_mem hp⟩) : f = g := by
  let e := restrictAlgEquiv (le s)
  have eq : f.comp e.toAlgHom = g.comp e.toAlgHom := by
    apply adjoin_algHom_ext ℚ
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hn
    exact h p hp
  exact AlgHom.ext fun x => by
    simpa using DFunLike.congr_fun eq (e.symm x)

theorem ext_roots {σ τ : G} (h : ∀ p, σ (r p) = τ (r p)) : σ = τ := by
  ext1 x
  obtain ⟨s, hx⟩ := cover x
  exact DFunLike.congr_fun (ext_layer (σ.toAlgHom.comp (F s).val) (τ.toAlgHom.comp (F s).val)
    fun p _ => h p) (⟨x, hx⟩ : F s)

/-! ### The group -/

theorem sign_exists (σ : G) (p : Nat.Primes) : ∃ u : ℤˣ, σ (r p) = ((u : ℤ) : L) * r p := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show σ (r p) ^ 2 = r p ^ 2 by
    rw [← map_pow, r_sq, map_natCast]) with h | h
  · exact ⟨1, by simp [h]⟩
  · exact ⟨-1, by simp [h]⟩

/-- The sign `ε_p(σ)`. -/
noncomputable def sign (σ : G) (p : Nat.Primes) : ℤˣ := (sign_exists σ p).choose
theorem sign_spec (σ : G) (p : Nat.Primes) : σ (r p) = ((sign σ p : ℤ) : L) * r p :=
  (sign_exists σ p).choose_spec

theorem sign_unique {u v : ℤˣ} {p : Nat.Primes} (h : ((u : ℤ) : L) * r p = ((v : ℤ) : L) * r p) :
    u = v := Units.ext (by exact_mod_cast mul_right_cancel₀ (r_ne p) h)

/-- On a finite layer every choice of signs occurs, by the count of x.fld.galois.square-roots. -/
theorem layerSigns (ε : Nat.Primes → ℤˣ) (s : Finset Nat.Primes) :
    ∃ σ : F s →ₐ[ℚ] L, ∀ p (hp : p ∈ s), σ ⟨r p, r_mem hp⟩ = ((ε p : ℤ) : L) * r p := by
  classical
  obtain ⟨τ, hτ⟩ := (SquareRoots.degree (nat s) nat_prime).2.surjective
    (fun i => decide (ε ⟨i, nat_prime _ i.2⟩ = 1))
  let e := restrictAlgEquiv (le s)
  refine ⟨((inclusion (le s)).comp τ.toAlgHom).comp e.symm.toAlgHom, fun p hp => ?_⟩
  let i : nat s := ⟨p, (mem_nat p).mpr hp⟩
  have he : e.symm ⟨r p, r_mem hp⟩ = SquareRoots.r (nat s) i := by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  change inclusion (le s) (τ (e.symm ⟨r p, r_mem hp⟩)) = _
  rw [he]
  have dec : τ (SquareRoots.r (nat s) i) = SquareRoots.r (nat s) i ↔ ε p = 1 := by
    have h := decide_eq_decide.mp (congrFun hτ i)
    exact h
  rcases Int.units_eq_one_or (ε p) with h | h
  · rw [dec.mpr h, h]
    simp only [Units.val_one, Int.cast_one, one_mul]
    rfl
  · rw [(SquareRoots.signs (nat s) τ i).resolve_left (fun h' => by
      rw [dec, h] at h'; exact absurd h' (by decide)), h, map_neg]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    rfl

/-- Every choice of signs occurs: glue the automorphisms of the layers. -/
theorem allSigns (ε : Nat.Primes → ℤˣ) : ∃ σ : G, sign σ = ε := by
  classical
  choose f hf using layerSigns ε
  have mono {s t : Finset Nat.Primes} (h : s ⊆ t) : (f t).comp (inclusion (F_mono h)) = f s :=
    ext_layer _ _ fun p hp => (hf t p (h hp)).trans (hf s p hp).symm
  obtain ⟨σ, hσ⟩ := Shared.glueHom F two f fun s t x hs ht =>
    (DFunLike.congr_fun (mono Finset.subset_union_left) (⟨x, hs⟩ : F s)).symm.trans
      (DFunLike.congr_fun (mono (Finset.subset_union_right (s₁ := s))) (⟨x, ht⟩ : F t))
  refine ⟨AlgEquiv.ofBijective σ (Layers.bijective σ), funext fun p => sign_unique (p := p) ?_⟩
  rw [← sign_spec]
  exact (hσ {p} ⟨r p, r_mem (Finset.mem_singleton_self p)⟩).trans (hf {p} p (Finset.mem_singleton_self p))

/-- `G` is isomorphic to the group of all functions from the primes to `{1,-1}`. -/
noncomputable def signs : G ≃* (Nat.Primes → ℤˣ) :=
  MulEquiv.ofBijective
    ({ toFun := sign
       map_one' := funext fun p => sign_unique (p := p) (by rw [← sign_spec]; simp)
       map_mul' := fun σ τ => funext fun p => sign_unique (p := p) (by
        rw [← sign_spec, AlgEquiv.mul_apply, sign_spec τ, map_mul, map_intCast, sign_spec σ]
        simp only [Pi.mul_apply, Units.val_mul, Int.cast_mul]
        ring) } : G →* (Nat.Primes → ℤˣ))
    ⟨fun σ τ h => ext_roots fun p => by rw [sign_spec, sign_spec, show sign σ = sign τ from h],
      allSigns⟩

theorem involution (σ : G) : σ * σ = 1 := signs.injective (by
  rw [map_mul, map_one]
  exact funext fun p => Int.units_mul_self _)

/-! ### A dense subgroup of index two -/

noncomputable instance : AddCommGroup (Additive G) :=
  { (inferInstance : AddGroup (Additive G)) with
    add_comm := fun σ τ => congrArg Additive.ofMul (signs.injective (by
      rw [map_mul, map_mul, mul_comm]) : σ.toMul * τ.toMul = τ.toMul * σ.toMul) }

/-- `G` as a vector space over the field with two elements. -/
noncomputable instance : Module (ZMod 2) (Additive G) :=
  AddCommGroup.zmodModule fun σ => (two_nsmul σ).trans (congrArg Additive.ofMul (involution σ.toMul))

/-- The subgroup of all `σ` that change only finitely many signs. -/
noncomputable def S : Subgroup G where
  carrier := {σ | {p | sign σ p ≠ 1}.Finite}
  one_mem' := by
    have : sign 1 = 1 := map_one signs
    simp [this]
  mul_mem' {σ τ} hσ hτ := (hσ.union hτ).subset fun p hp => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred, not_or, not_not] at h
    exact hp ((congrFun (map_mul signs σ τ) p).trans (by
      change sign σ p * sign τ p = 1
      rw [h.1, h.2, one_mul]))
  inv_mem' {σ} hσ := by
    rwa [show σ⁻¹ = σ from inv_eq_of_mul_eq_one_left (involution σ)]

/-- The automorphism that changes all signs. -/
noncomputable def ω : G := signs.symm fun _ => -1

theorem ω_not_mem : ω ∉ S := fun h => by
  have : sign ω = fun _ => -1 := signs.apply_symm_apply _
  have fin : {p | sign ω p ≠ 1}.Finite := h
  rw [this] at fin
  have : {p : Nat.Primes | (-1 : ℤˣ) ≠ 1} = Set.univ := Set.eq_univ_of_forall fun _ =>
    (by decide : (-1 : ℤˣ) ≠ 1)
  rw [this] at fin
  exact Set.infinite_univ fin

/-- A linear function with the value `1` at `ω` and `0` on `S`: extend a basis of `S` and `ω`. -/
theorem linear : ∃ l : Additive G →ₗ[ZMod 2] ZMod 2,
    l (Additive.ofMul ω) = 1 ∧ ∀ σ ∈ S, l (Additive.ofMul σ) = 0 := by
  classical
  let S' : Submodule (ZMod 2) (Additive G) := AddSubgroup.toZModSubmodule 2 S.toAddSubgroup
  let b := Basis.ofVectorSpace (ZMod 2) S'
  let B : Set (Additive G) := Set.range fun i => (b i : Additive G)
  have li : LinearIndepOn (ZMod 2) id B :=
    (b.linearIndependent.map' S'.subtype S'.ker_subtype).linearIndepOn_id
  have sp : Submodule.span (ZMod 2) B = S' := by
    rw [show B = S'.subtype '' Set.range b from Set.range_comp _ _, Submodule.span_image, b.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  have hω : Additive.ofMul ω ∉ Submodule.span (ZMod 2) B := by
    rw [sp]; exact ω_not_mem
  have li' : LinearIndepOn (ZMod 2) id (insert (Additive.ofMul ω) B) := li.id_insert hω
  let c := Basis.extend li'
  have inc := li'.subset_extend (Set.subset_univ _)
  let l := c.constr (ZMod 2) fun v => if (v : Additive G) = Additive.ofMul ω then (1 : ZMod 2) else 0
  have val (v) (hv : v ∈ insert (Additive.ofMul ω) B) :
      l v = if v = Additive.ofMul ω then (1 : ZMod 2) else 0 := by
    have := c.constr_basis (ZMod 2)
      (fun v => if (v : Additive G) = Additive.ofMul ω then (1 : ZMod 2) else 0) ⟨v, inc hv⟩
    rwa [Basis.extend_apply_self] at this
  refine ⟨l, by rw [val _ (Set.mem_insert _ _), ite_eq_left rfl], fun σ hσ => ?_⟩
  have mem : Additive.ofMul σ ∈ Submodule.span (ZMod 2) B := by rw [sp]; exact hσ
  refine (Submodule.span_le.mpr fun v hv => ?_ : Submodule.span (ZMod 2) B ≤ LinearMap.ker l) mem
  change l v = 0
  rw [val v (Set.mem_insert_of_mem _ hv), ite_eq_right]
  rintro rfl
  exact hω (Submodule.subset_span hv)

/-- `S` is dense: change only the signs that `E` can see. -/
theorem dense : Dense (S : Set G) := by
  classical
  intro σ
  refine mem_closure_iff_nhds.mpr fun s hs => ?_
  obtain ⟨E, fin, -, h⟩ := (Krull.mem_nhds σ s).mp hs
  obtain ⟨T, hT⟩ := IntermediateField.essFiniteType_iff.mp
    (inferInstance : Algebra.EssFiniteType ℚ E)
  obtain ⟨t, ht⟩ := coverSet (T : Set L) T.finite_toSet
  have le : E ≤ F t := by rw [← hT]; exact adjoin_le_iff.mpr ht
  obtain ⟨τ, hτ⟩ := allSigns fun p => if p ∈ t then sign σ p else 1
  refine ⟨τ, h ((Krull.mem_coset E σ τ).mpr fun x hx => ?_), ?_⟩
  · refine DFunLike.congr_fun (ext_layer (τ.toAlgHom.comp (F t).val) (σ.toAlgHom.comp (F t).val)
      fun p hp => ?_) (⟨x, le hx⟩ : F t)
    change τ (r p) = σ (r p)
    rw [sign_spec, sign_spec, show sign τ p = sign σ p from (congrFun hτ p).trans (ite_eq_left hp)]
  · refine t.finite_toSet.subset fun p hp => ?_
    by_contra h'
    exact hp ((congrFun hτ p).trans (ite_eq_right h'))

/-- The lemma for other files: `Gal(L/ℚ)` has a subgroup of index two that is dense in the Krull
topology. It contains the automorphisms that change finitely many signs. -/
theorem denseIndexTwo : ∃ N : Subgroup G, S ≤ N ∧ N.index = 2 ∧ Dense (N : Set G) := by
  obtain ⟨l, hω, hS⟩ := linear
  let m : G →* Multiplicative (ZMod 2) := AddMonoidHom.toMultiplicativeRight l.toAddMonoidHom
  have le : S ≤ m.ker := fun σ hσ => MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd (hS σ hσ))
  refine ⟨m.ker, le, ?_, dense.mono le⟩
  have onto : Function.Surjective m := fun z => by
    have (y : ZMod 2) : y = 0 ∨ y = 1 := by revert y; decide
    rcases this z.toAdd with h | h
    · exact ⟨1, (map_one m).trans (congrArg Multiplicative.ofAdd h.symm)⟩
    · exact ⟨ω, (congrArg Multiplicative.ofAdd (hω.trans h.symm) :)⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr onto]
  simp

/-- fld.infinite-galois.false-index.witness. -/
theorem witness :
    IsGalois ℚ L ∧
    (∃ e : G ≃* (Nat.Primes → ℤˣ), ∀ σ p, σ (r p) = ((e σ p : ℤ) : L) * r p) ∧
    (∃ N : Subgroup G, N.index = 2 ∧ Dense (N : Set G) ∧ ¬ IsClosed (N : Set G) ∧
      fixedField N = ⊥ ∧ ∀ M : IntermediateField ℚ L, M.fixingSubgroup ≠ N) := by
  refine ⟨inferInstance, ⟨signs, sign_spec⟩, ?_⟩
  obtain ⟨N, -, ind, den⟩ := denseIndexTwo
  have ncl : ¬ IsClosed (N : Set G) := fun h => by
    have : N = ⊤ := SetLike.coe_injective (h.closure_eq.symm.trans den.closure_eq)
    rw [this, Subgroup.index_top] at ind
    exact absurd ind (by decide)
  refine ⟨N, ind, den, ncl, ?_, fun M h => ncl (h ▸ Krull.closed M)⟩
  have : (fixedField N).fixingSubgroup = (⊥ : IntermediateField ℚ L).fixingSubgroup :=
    SetLike.coe_injective (by
      rw [← Krull.closure_eq, den.closure_eq, fixingSubgroup_bot]; rfl)
  rw [← Krull.fixed (fixedField N), this, Krull.fixed]

/-- The claim of fld.infinite-galois.false-index is false. -/
theorem claimFalse : ¬ ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (H : Subgroup (L ≃ₐ[K] L)), H.index ≠ 0 → IsClosed (H : Set (L ≃ₐ[K] L)) := fun h => by
  obtain ⟨-, -, N, ind, -, ncl, -⟩ := witness
  exact ncl (h ℚ L N (by rw [ind]; decide))

end Arche.Lessons.InfiniteGalois.FalseIndex
