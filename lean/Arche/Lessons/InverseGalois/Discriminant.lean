import Arche.Lessons.InverseGalois.Shared
/-! The proof of fld.inverse-galois.discriminant: orbits, the product of the differences, squares. -/
namespace Arche.Lessons.InverseGalois.Discriminant
noncomputable section
open Polynomial Module Shared Equiv.Perm
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

section Orbits
variable {ι : Type*} [Fintype ι] {f : K[X]} {a : ι → L}

/-- The orbit of a root under the automorphisms, as a set of numbers. -/
def orbit (K : Type*) [Field K] [Algebra K L] (a : ι → L) (i : ι) : Set ι :=
  {j | ∃ σ : L ≃ₐ[K] L, σ (a i) = a j}

/-- The product of the factors that belong to an orbit. -/
def orbitProduct (K : Type*) [Field K] [Algebra K L] (a : ι → L) (i : ι) : L[X] := by
  classical exact ∏ j with j ∈ orbit K a i, (X - C (a j))

/-- Step 1. The automorphisms permute the factors of the product over an orbit. -/
lemma orbitProduct_fixed (h : Roots f a) (i : ι) (σ : L ≃ₐ[K] L) :
    (orbitProduct K a i).map (σ : L →+* L) = orbitProduct K a i := by
  classical
  unfold orbitProduct
  rw [Polynomial.map_prod]
  refine Finset.prod_equiv (toPerm h σ) (fun j => ?_) (fun j _ => ?_)
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨τ,ht⟩
      exact ⟨σ*τ,by rw [acts h,← ht]; rfl⟩
    · rintro ⟨τ,ht⟩
      refine ⟨σ⁻¹*τ,?_⟩
      rw [acts h] at ht
      change σ.symm (τ (a i)) = a j
      rw [ht,AlgEquiv.symm_apply_apply]
  · rw [Polynomial.map_sub,map_X,map_C,acts h]; rfl

/-- Step 1. The product over an orbit has its coefficients in `K`. -/
lemma orbitProduct_lifts [FiniteDimensional K L] [IsGalois K L] (h : Roots f a) (i : ι) :
    ∃ g : K[X], g.map (algebraMap K L) = orbitProduct K a i := by
  apply (mem_lifts _).mp
  rw [lifts_iff_coeff_lifts]
  intro k
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  conv_rhs => rw [← orbitProduct_fixed h i σ]
  rw [coeff_map]; rfl

/-- Step 1. A polynomial is irreducible exactly if its group is transitive. -/
theorem irreducible_iff [IsSplittingField K L f] [Nonempty ι] (h : Roots f a) (mon : f.Monic)
    (sep : f.Separable) : Irreducible f ↔ ∀ i j, ∃ σ : L ≃ₐ[K] L, σ (a i) = a j := by
  classical
  have := IsSplittingField.finiteDimensional L f
  have : IsGalois K L := IsGalois.of_separable_splitting_field sep
  have fac := factorisation h mon sep
  constructor
  · intro irr i j
    obtain ⟨g,hg⟩ := orbitProduct_lifts h i
    -- The product divides `f`, and it is not constant.
    have dvd : g ∣ f := by
      rw [← map_dvd_map' (algebraMap K L),hg,fac]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    have root : eval (a i) (orbitProduct K a i) = 0 := by
      unfold orbitProduct
      rw [eval_prod]
      exact Finset.prod_eq_zero (i := i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,1,rfl⟩) (by simp)
    have nonunit : ¬ IsUnit g := by
      intro u
      have r := u.map (evalRingHom (a i)|>.comp (mapRingHom (algebraMap K L)))
      apply r.ne_zero
      change eval (a i) (g.map (algebraMap K L)) = 0
      rw [hg,root]
    -- So `f` divides the product, and every root is in the orbit.
    have back : f ∣ g := (irr.dvd_iff.mp dvd).resolve_left nonunit |>.dvd
    have zero : eval (a j) (orbitProduct K a i) = 0 := by
      rw [← hg]
      apply eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd (algebraMap K L) back)
      rw [eval_map_algebraMap]
      exact (mem_rootSet.mp (h.mem j)).2
    unfold orbitProduct at zero
    rw [eval_prod,Finset.prod_eq_zero_iff] at zero
    obtain ⟨k,hk,e⟩ := zero
    have : a j = a k := by simpa [sub_eq_zero] using e
    rw [this]
    exact (Finset.mem_filter.mp hk).2
  · intro trans
    -- Each factor that is not constant has a root in `L`.
    have hasRoot (g : K[X]) (hd : g ∣ f) (hu : ¬ IsUnit g) : ∃ i, aeval (a i) g = 0 := by
      have g0 : g ≠ 0 := ne_zero_of_dvd_ne_zero mon.ne_zero hd
      have sp := (IsSplittingField.splits L f).of_dvd (mon.map _).ne_zero
        (Polynomial.map_dvd (algebraMap K L) hd)
      obtain ⟨x,hx⟩ := sp.exists_eval_eq_zero (by
        rw [degree_map]; exact fun e => hu (isUnit_iff_degree_eq_zero.mpr e))
      rw [eval_map_algebraMap] at hx
      have fx : aeval x f = 0 := by
        obtain ⟨q,e⟩ := hd
        rw [e,map_mul,hx,zero_mul]
      obtain ⟨i,rfl⟩ := h.exists (mem_rootSet.mpr ⟨mon.ne_zero,fx⟩)
      exact ⟨i,hx⟩
    refine ⟨fun u => ?_,fun g k hgk => ?_⟩
    · obtain ⟨i⟩ := ‹Nonempty ι›
      have r := u.map (aeval (a i) : K[X] →ₐ[K] L)
      exact r.ne_zero (mem_rootSet.mp (h.mem i)).2
    · by_contra hn
      rw [not_or] at hn
      obtain ⟨i,hi⟩ := hasRoot g (hgk ▸ dvd_mul_right _ _) hn.1
      obtain ⟨j,hj⟩ := hasRoot k (hgk ▸ dvd_mul_left _ _) hn.2
      obtain ⟨σ,hs⟩ := trans i j
      -- The automorphism maps the root of `g` to a root of `g`, which is also a root of `k`.
      have gj : aeval (a j) g = 0 := by rw [← hs,aeval_algHom_apply,hi,map_zero]
      obtain ⟨u,v,huv⟩ := (hgk ▸ sep : (g*k).Separable).isCoprime
      have one := congrArg (aeval (a j)) huv
      rw [map_add,map_mul,map_mul,gj,hj] at one
      simp at one
end Orbits

variable {n : ℕ}

/-- The product of the differences. -/
def delta (a : Fin n → L) : L := ∏ i, ∏ j ∈ Finset.Ioi i, (a i - a j)

/-- Step 2. A permutation multiplies the product of the differences by its sign. -/
lemma delta_perm (a : Fin n → L) (π : Equiv.Perm (Fin n)) :
    delta (a ∘ π) = ((Equiv.Perm.sign π : ℤ) : L) * delta a :=
  Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod π (f := fun i j => a i - a j)
    (fun _ _ => (neg_sub _ _).symm)

variable {f : K[X]} {a : Fin n → L}

/-- Step 2. -/
lemma sign_rule (h : Roots f a) (σ : L ≃ₐ[K] L) :
    σ (delta a) = ((Equiv.Perm.sign (toPerm h σ) : ℤ) : L) * delta a := by
  rw [← delta_perm]
  simp only [delta,map_prod,map_sub,Function.comp_apply,acts]

lemma delta_ne_zero (h : Roots f a) : delta a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr (h.inj.ne (Finset.mem_Ioi.mp hj).ne)

/-- Step 2. The discriminant is an element of `K` different from 0. -/
lemma disc_mem [IsSplittingField K L f] (sep : f.Separable) (h : Roots f a) :
    ∃ D : K, algebraMap K L D = delta a ^ 2 ∧ D ≠ 0 := by
  have := IsSplittingField.finiteDimensional L f
  have : IsGalois K L := IsGalois.of_separable_splitting_field sep
  obtain ⟨D,hD⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (delta a ^ 2)).mpr (by
    intro σ
    rw [map_pow,sign_rule h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (toPerm h σ)) with e|e <;> simp [e])
  refine ⟨D,hD,?_⟩
  rintro rfl
  rw [map_zero] at hD
  exact pow_ne_zero 2 (delta_ne_zero h) hD.symm

/-- Step 3. -/
lemma square_iff [IsSplittingField K L f] (sep : f.Separable) (h : Roots f a) (two : (2:K) ≠ 0)
    {D : K} (hD : algebraMap K L D = delta a ^ 2) :
    IsSquare D ↔ group h ≤ alternatingGroup (Fin n) := by
  have := IsSplittingField.finiteDimensional L f
  have : IsGalois K L := IsGalois.of_separable_splitting_field sep
  have ne : delta a ≠ -delta a := by
    have t : (2:L) ≠ 0 := by
      simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap K L)).mpr two
    intro e
    exact mul_ne_zero t (delta_ne_zero h) (by linear_combination e)
  -- The square roots of the discriminant are `delta` and its negative.
  have mem : IsSquare D ↔ delta a ∈ Set.range (algebraMap K L) := by
    constructor
    · rintro ⟨y,rfl⟩
      rw [map_mul,← pow_two] at hD
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hD with e|e
      · exact ⟨y,e⟩
      · exact ⟨-y,by rw [map_neg,e,neg_neg]⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,(algebraMap K L).injective (by rw [hD,map_mul,hy,pow_two])⟩
  rw [mem,IsGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · rintro fixed _ ⟨σ,rfl⟩
    rw [mem_alternatingGroup]
    refine (Int.units_eq_one_or _).resolve_right fun e => ne ?_
    have r := sign_rule h σ
    rw [fixed σ,e] at r
    simpa using r
  · intro even σ
    rw [sign_rule h,mem_alternatingGroup.mp (even ⟨σ,rfl⟩)]
    simp

/-- fld.inverse-galois.discriminant.proof. The roots are numbered by `a`; such a numbering exists
by the first part. -/
theorem discriminant (f : K[X]) (mon : f.Monic) (sep : f.Separable) (deg : f.natDegree = n)
    (pos : 1 ≤ n) [IsSplittingField K L f] :
    (∃ a : Fin n → L, Roots f a) ∧ ∀ (a : Fin n → L) (h : Roots f a),
      Function.Injective (toPerm h) ∧
      (Irreducible f ↔ ∀ i j, ∃ σ : L ≃ₐ[K] L, σ (a i) = a j) ∧
      ((2:K) ≠ 0 → ∃ D : K, algebraMap K L D = delta a ^ 2 ∧ D ≠ 0 ∧
        (IsSquare D ↔ group h ≤ alternatingGroup (Fin n))) := by
  have : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  refine ⟨numbering f sep deg,fun a h => ⟨faithful h,irreducible_iff h mon sep,fun two => ?_⟩⟩
  obtain ⟨D,hD,ne⟩ := disc_mem sep h
  exact ⟨D,hD,ne,square_iff sep h two hD⟩

end
end Arche.Lessons.InverseGalois.Discriminant
