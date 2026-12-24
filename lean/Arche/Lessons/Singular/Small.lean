import Mathlib
import Arche.Lessons.Singular.Subdivision
import Arche.Lessons.Singular.Sequences

/-! top.singular.excision.proof, Steps 1, 4 and 5, for spaces: the sequence of a pair, small
simplices, excision and the sequence of Mayer and Vietoris. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Small
open Pairs Chains Subdivision Function
universe u v w
variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {Y : Type w}
  [TopologicalSpace Y]

/-- The subcomplex that is divided out: nothing for reduced homology, the chains of the empty set
(the module `R` of index `0`) for ordinary homology. -/
def base (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X] : Bool → Sub (Sing R X)
  | true => none _
  | false => within R ∅

lemma base_into (f : C(X,Y)) : ∀ r, Into (push R f) (base R X r) (base R Y r)
  | true => into_none _ _
  | false => push_into f (Set.mapsTo_empty _ _)

lemma within_mono {A B : Set X} (h : A ⊆ B) : within R A ≤ within R B :=
  fun _ => Finsupp.supported_mono fun _ g t => h (g t)

lemma base_le (A : Set X) : ∀ r, base R X r ≤ within R A
  | true => none_le _
  | false => within_mono (Set.empty_subset A)

variable (R X) in
/-- Homology in the degree `k - 1`, reduced for `r = true`. For `r = false` and `k = n + 1` it is
`HAbs R X n`. -/
abbrev HB (r : Bool) (k : ℕ) := H (all (Sing R X)) (base R X r) k

example (n : ℕ) : HB R X false (n+1) = HAbs R X n := rfl
example (k : ℕ) : HB R X true k = HRed R X k := rfl

variable (R) in
abbrev mapB (f : C(X,Y)) (r : Bool) (k : ℕ) : HB R X r k →ₗ[R] HB R Y r k :=
  map (push R f) (into_all _ _) (base_into f r) k

/-- In the degree `-1` ordinary homology is `0`. -/
lemma low_zero : Subsingleton (HB R X false 0) := by
  suffices ∀ x : HB R X false 0, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨z,hz,rfl⟩ := rep x
  refine (cls_zero _).mpr (Submodule.mem_sup_right ?_)
  refine supported_into (T := Set.univ) (f := LinearMap.id) (fun σ _ => ?_) z
    (by rw [Finsupp.supported_univ]; trivial)
  exact Finsupp.single_mem_supported R _ fun t => isEmptyElim t

/-- The chains of a subspace. -/
theorem sub_base (A : Set X) : ∀ r k, Bijective
    (map (push R (val A)) (val_into A) (base_into _ r) k)
  | true => sub_bij_red A
  | false => sub_bij (A := ∅) (Set.mapsTo_empty _ _) (fun _ h => False.elim h)

/-! ### Step 1: the sequence of a pair -/
section pair
variable {M N P M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup M'] [Module R M']
lemma pre {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Exact f g) (e : M' ≃ₗ[R] M) :
    Exact (f ∘ₗ e.toLinearMap) g := fun y => (h y).trans
  ⟨fun ⟨x,hx⟩ => ⟨e.symm x,by simp [hx]⟩,fun ⟨x,hx⟩ => ⟨e x,hx⟩⟩
lemma post {f : N →ₗ[R] P} {g : P →ₗ[R] M} (h : Exact f g) (e : M' ≃ₗ[R] M) :
    Exact f (e.symm.toLinearMap ∘ₗ g) := fun y => by
  rw [← h y]; simp
lemma mid {f : N →ₗ[R] M} {g : M →ₗ[R] P} (h : Exact f g) (e : M' ≃ₗ[R] M) :
    Exact (e.symm.toLinearMap ∘ₗ f) (g ∘ₗ e.toLinearMap) := fun y => by
  refine (h (e y)).trans ⟨fun ⟨x,hx⟩ => ⟨x,by simp [hx]⟩,fun ⟨x,hx⟩ => ⟨x,by simp [← hx]⟩⟩
end pair

/-- The sequence of `(X,A)`, relative to a subcomplex `Q` of the chains in `A` that comes from the
subcomplex `Q₀` of the chains of the space `A`. The class of a chain `z` in `X` with the boundary
in `A` goes to the class of `∂z`. -/
theorem pairSequence (A : Set X) (Q₀ : Sub (Sing R A)) (Q : Sub (Sing R X))
    (hQ : Q ≤ within R A) (i : Into (push R (val A)) Q₀ Q)
    (b : ∀ k, Bijective (map (push R (val A)) (val_into A) i k)) :
    ∃ δ : ∀ k, H (all _) (within R A) (k+1) →ₗ[R] H (all _) Q₀ k,
      (∀ k (z : (Sing R X).M (k+1)) (hz : z ∈ Z (all _) (within R A) (k+1)) (y : (Sing R A).M k)
        (hy : y ∈ Z (all _) Q₀ k), (push R (val A)).f k y = (Sing R X).d k z →
          δ k (cls hz) = cls hy) ∧
      (∀ k, Exact (map (push R (val A)) (into_all _ (all _)) i k) (inc (le_refl (all _)) hQ k)) ∧
      (∀ k, Exact (inc (le_refl (all _)) hQ (k+1)) (δ k)) ∧
      (∀ k, Exact (δ k) (map (push R (val A)) (into_all _ (all _)) i k)) ∧
      Surjective (inc (le_refl (all _)) hQ 0) := by
  let e k := LinearEquiv.ofBijective _ (b k)
  have fac (k) : map (push R (val A)) (into_all _ (all _)) i k =
      inc (le_all (within R A)) (le_refl Q) k ∘ₗ (e k).toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,hz,rfl⟩ := rep x
    rfl
  refine ⟨fun k => (e k).symm.toLinearMap ∘ₗ con (le_all _) hQ k,?_,?_,?_,?_,end_surj hQ⟩
  · intro k z hz y hy h
    change (e k).symm (con _ _ _ (cls hz)) = _
    rw [LinearEquiv.symm_apply_eq]
    exact (cls_eq _ _).mpr (by
      change (Sing R X).d k z - (push R (val A)).f k y ∈ _
      rw [h,sub_self]; exact Submodule.zero_mem _)
  · intro k; rw [fac]; exact pre (exact_mid (le_all _) hQ k) _
  · intro k; exact post (exact_right (le_all _) hQ k) _
  · intro k; rw [fac]; exact mid (exact_left (le_all _) hQ k) _

/-! ### Step 4: small simplices -/

variable (R) in
/-- The chains of the simplices that lie in one of the sets of `𝒰`. The term of index `0`, which
belongs to the augmentation, is not changed. -/
def small (𝒰 : Set (Set X)) : Sub (Sing R X) :=
  fam R (fun k => {σ | k = 0 ∨ ∃ U ∈ 𝒰, ∀ t, σ t ∈ U}) (fun _ _ h i => by
    rcases h with h|⟨U,hU,h⟩
    · simp at h
    · exact .inr ⟨U,hU,fun t => h _⟩)

/-- Chains in the image of `σ` lie where `σ` lies. -/
lemma psh_within {A : Set X} {k l : ℕ} (σ : C(Δ k,X)) (h : ∀ t, σ t ∈ A) (x : C(Δ l,Δ k) →₀ R) :
    psh R σ l x ∈ (within R A).S l := by
  refine supported_into (T := Set.univ) (f := psh R σ l) (fun τ _ => ?_) x
    (by rw [Finsupp.supported_univ]; trivial)
  rw [psh_single]
  exact Finsupp.single_mem_supported R _ fun t => h _

lemma within_small {𝒰 : Set (Set X)} {U : Set X} (h : U ∈ 𝒰) : within R U ≤ small R 𝒰 :=
  fun _ => Finsupp.supported_mono fun _ g => .inr ⟨U,h,g⟩

lemma small₀ {𝒰 : Set (Set X)} (x : C(Δ 0,X) →₀ R) : x ∈ (small R 𝒰).S 0 :=
  Finsupp.supported_mono (s := Set.univ) (fun _ _ => Or.inl rfl)
    (by rw [Finsupp.supported_univ]; trivial)

lemma S_within (A : Set X) (k) : ∀ x ∈ (within R A).S k, sS R X k x ∈ (within R A).S k :=
  supported_into (f := sS R X k) fun σ h => by rw [sS_single]; exact psh_within σ h _
lemma T_within (A : Set X) (k) : ∀ x ∈ (within R A).S k, sT R X k x ∈ (within R A).S (k+1) :=
  supported_into (f := sT R X k) fun σ h => by rw [sT_single]; exact psh_within σ h _

lemma S_small (𝒰 : Set (Set X)) (k) : ∀ x ∈ (small R 𝒰).S k, sS R X k x ∈ (small R 𝒰).S k :=
  supported_into (f := sS R X k) fun σ h => by
    rcases h with rfl|⟨U,hU,h⟩
    · exact small₀ _
    · rw [sS_single]; exact within_small hU _ (psh_within σ h _)
lemma T_small (𝒰 : Set (Set X)) (k) : ∀ x ∈ (small R 𝒰).S k, sT R X k x ∈ (small R 𝒰).S (k+1) :=
  supported_into (f := sT R X k) fun σ h => by
    rcases h with rfl|⟨U,hU,h⟩
    · rw [sT_single,T,LinearMap.zero_apply,map_zero,map_zero]; exact Submodule.zero_mem _
    · rw [sT_single]; exact within_small hU _ (psh_within σ h _)

lemma mem_none {C : Cx.{u} R} {k : ℕ} {x : C.M k} : x ∈ (none C).S k ↔ x = 0 :=
  Submodule.mem_bot R

lemma S_base : ∀ r k, ∀ x ∈ (base R X r).S k, sS R X k x ∈ (base R X r).S k
  | true, k, x, h => by
      have h : x = 0 := mem_none.mp h
      exact mem_none.mpr ((congrArg (sS R X k) h).trans (LinearMap.map_zero (sS R X k)))
  | false, k, x, h => S_within ∅ k x h
lemma T_base : ∀ r k, ∀ x ∈ (base R X r).S k, sT R X k x ∈ (base R X r).S (k+1)
  | true, k, x, h => by
      have h : x = 0 := mem_none.mp h
      exact mem_none.mpr ((congrArg (sT R X k) h).trans (LinearMap.map_zero (sT R X k)))
  | false, k, x, h => T_within ∅ k x h

lemma iterate_single (m : ℕ) {k : ℕ} (σ : C(Δ k,X)) : (sS R X k)^[m] (Finsupp.single σ 1) =
    psh R σ k (real R (convex_splx k) k ((S R (convex_splx k) k)^[m] (Finsupp.single corner 1))) := by
  induction m with
  | zero => exact single_eq σ
  | succ m ih => rw [iterate_succ_apply',ih,sS_psh,sS_real,iterate_succ_apply']

/-- After sufficiently many subdivisions the pieces of a simplex are small. -/
lemma eventually_single {𝒰 : Set (Set X)} (h : ∀ x, ∃ U ∈ 𝒰, x ∈ interior U) {k : ℕ}
    (σ : C(Δ k,X)) : ∃ m, (sS R X k)^[m] (Finsupp.single σ 1) ∈ (small R 𝒰).S k := by
  cases k with
  | zero => exact ⟨0,small₀ _⟩
  | succ k =>
    obtain ⟨η,hη,hl⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set (Δ (k+1))))
      (c := fun U : 𝒰 => σ ⁻¹' interior U.1) isCompact_univ
      (fun U => isOpen_interior.preimage σ.continuous) (fun t _ => by
        obtain ⟨U,hU,ht⟩ := h (σ t)
        exact Set.mem_iUnion.mpr ⟨⟨U,hU⟩,ht⟩)
    obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp
      (Metric.isBounded_of_compactSpace (s := (Set.univ : Set (Δ (k+1)))))
    have lim : Filter.Tendsto (fun m : ℕ => ((k:ℝ)/(k+1))^m * D) Filter.atTop (nhds (0 * D)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one (by positivity)).mpr (by linarith))).mul_const D
    rw [zero_mul] at lim
    obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds hη)).exists
    refine ⟨m,?_⟩
    rw [iterate_single]
    have it := S_iterate (R := R) (convex_splx (k+1)) corner
      (fun a b => hD (Set.mem_univ (corner a)) (Set.mem_univ (corner b))) m
    refine supported_into (f := psh R σ (k+1) ∘ₗ real R (convex_splx (k+1)) (k+1))
      (fun u hu => ?_) _ it
    rw [LinearMap.comp_apply,real_single,psh_single]
    refine Finsupp.single_mem_supported R _ (.inr ?_)
    obtain ⟨U,hU⟩ := hl (u 0) (Set.mem_univ _)
    refine ⟨U.1,U.2,fun t => interior_subset (hU ?_)⟩
    -- The simplex lies in the ball around its first corner that contains the other corners.
    have : (aff (convex_splx (k+1)) u t).1 ∈
        Metric.closedBall ((u 0).1) (((k:ℝ)/(k+1))^m * D) :=
      (convex_closedBall _ _).sum_mem (fun i _ => t.2.1 i) t.2.2 fun i _ => hu i 0
    exact lt_of_le_of_lt this hm

lemma eventually {𝒰 : Set (Set X)} (h : ∀ x, ∃ U ∈ 𝒰, x ∈ interior U) (k : ℕ)
    (x : C(Δ k,X) →₀ R) : ∃ m, (sS R X k)^[m] x ∈ (small R 𝒰).S k := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    refine ⟨m+n,?_⟩
    rw [iterate_map_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm,iterate_add_apply]
      exact Sequences.iter_mem (C := Sing R X) (sS R X) (S_small 𝒰) n k _ hm
    · rw [iterate_add_apply]
      exact Sequences.iter_mem (C := Sing R X) (sS R X) (S_small 𝒰) m k _ hn
  | single σ r =>
    obtain ⟨m,hm⟩ := eventually_single (R := R) h σ
    refine ⟨m,?_⟩
    have : Finsupp.single σ r = r • Finsupp.single σ (1:R) := by simp
    rw [this,← pow_apply_eq_iterate,map_smul,pow_apply_eq_iterate]
    exact Submodule.smul_mem _ r hm

/-- top.singular.excision.proof, part (b), for ordinary and for reduced homology. -/
theorem partB {𝒰 : Set (Set X)} (h : ∀ x, ∃ U ∈ 𝒰, x ∈ interior U) (r : Bool) (k : ℕ) :
    Bijective (inc (le_all (small R 𝒰)) (le_refl (base R X r)) k) :=
  Sequences.small (C := Sing R X) (sS R X) (sT R X) sS_bd sT_bd₀ sT_bd (S_small 𝒰) (S_base r)
    (T_small 𝒰) (T_base r) (eventually h) k

/-! ### Step 5 -/

lemma small_pair (U V : Set X) (k : ℕ) :
    (small R {U,V}).S k = (within R U).S k ⊔ (within R V).S k := by
  change Finsupp.supported R R _ = Finsupp.supported R R _ ⊔ Finsupp.supported R R _
  rw [← Finsupp.supported_union]
  congr 1
  ext σ
  constructor
  · rintro (rfl|⟨W,rfl|rfl,h⟩)
    · exact .inl fun t => isEmptyElim t
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact .inr ⟨U,.inl rfl,h⟩
    · exact .inr ⟨V,.inr rfl,h⟩

lemma within_inter (U V : Set X) (k : ℕ) :
    (within R (U ∩ V)).S k = (within R U).S k ⊓ (within R V).S k := by
  change Finsupp.supported R R _ = Finsupp.supported R R _ ⊓ Finsupp.supported R R _
  rw [← Finsupp.supported_inter]
  congr 1
  ext σ
  exact forall_and

lemma inc_id {C : Cx.{u} R} (P Q : Sub C) (k : ℕ) :
    Bijective (inc (le_refl P) (le_refl Q) k) := by
  have : inc (le_refl P) (le_refl Q) k = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,hz,rfl⟩ := rep x
    rfl
  rw [this]
  exact bijective_id

/-- Excision for the subcomplexes of the chains in `X`: the second isomorphism theorem, and the
five lemma with (b). -/
theorem excise {Z A : Set X} (hZ : closure Z ⊆ interior A) (k : ℕ) :
    Bijective (inc (le_all (within R Zᶜ)) (within_mono (R := R)
      (Set.inter_subset_right : Zᶜ ∩ A ⊆ A)) k) := by
  have cover : ∀ x, ∃ U ∈ ({Zᶜ,A} : Set (Set X)), x ∈ interior U := by
    intro x
    by_cases h : x ∈ closure Z
    · exact ⟨A,.inr rfl,hZ h⟩
    · exact ⟨Zᶜ,.inl rfl,by rwa [interior_compl]⟩
  have hJ : within R Zᶜ ≤ small R {Zᶜ,A} := within_small (.inl rfl)
  have hA : within R A ≤ small R {Zᶜ,A} := within_small (.inr rfl)
  have hM : within R (Zᶜ ∩ A) ≤ within R A := within_mono Set.inter_subset_right
  have h₂ := Sequences.second (C := Sing R X) (within_inter Zᶜ A) (small_pair Zᶜ A) hJ hM k
  have h₃ := five_rel (Hom.id (Sing R X)) (P := small R {Zᶜ,A}) (P' := all _) (A := within R A)
    (A' := within R A) (Q := none _) (Q' := none _) (into_id (le_all _)) (into_id (le_refl _))
    (into_id (le_refl _)) hA (none_le _) (le_all _) (none_le _) (inc_id _ _)
    (partB cover true) k
  convert h₃.comp h₂ using 1
  funext x
  obtain ⟨z,hz,rfl⟩ := rep x
  rfl

/-- top.singular.excision.proof, part (c). -/
theorem partC {Z A : Set X} (hZ : closure Z ⊆ interior A) (n : ℕ) :
    Bijective (mapRel R (val Zᶜ) (A := Subtype.val ⁻¹' A) (B := A) (fun _ h => h) n) := by
  convert (excise (R := R) hZ (n+1)).comp (sub_bij (R := R) (S := Zᶜ) (A := Subtype.val ⁻¹' A)
    (B := Zᶜ ∩ A) (fun x h => ⟨x.2,h⟩) (fun x h => ⟨h.1,h.2⟩) (n+1)) using 1
  funext x
  obtain ⟨z,hz,rfl⟩ := rep x
  rfl

lemma cls_congr {C : Cx.{u} R} {P Q : Sub C} {k : ℕ} {z w : C.M k} (h : z ∈ Z P Q k)
    (g : w ∈ Z P Q k) (e : z = w) : cls h = cls g := by subst e; rfl

/-- The inclusion of a smaller subset. -/
abbrev incl {A B : Set X} (h : A ⊆ B) : C(A,B) := ⟨Set.inclusion h,by fun_prop⟩

variable (R) in
/-- `x ↦ (x,-x)`. -/
def diffs (U V : Set X) (r : Bool) (k : ℕ) :
    HB R ↥(U ∩ V) r k →ₗ[R] HB R U r k × HB R V r k :=
  (mapB R (incl Set.inter_subset_left) r k).prod (-mapB R (incl Set.inter_subset_right) r k)

variable (R) in
/-- `(x,y) ↦ x + y`. -/
def sums (U V : Set X) (r : Bool) (k : ℕ) : HB R U r k × HB R V r k →ₗ[R] HB R X r k :=
  (mapB R (val U) r k).coprod (mapB R (val V) r k)

/-- top.singular.excision.proof, part (d), for ordinary and for reduced homology. -/
theorem partD {U V : Set X} (h : interior U ∪ interior V = Set.univ) (r : Bool) :
    ∃ δ : ∀ k, HB R X r (k+1) →ₗ[R] HB R ↥(U ∩ V) r k,
      (∀ k, Exact (diffs R U V r k) (sums R U V r k)) ∧
      (∀ k, Exact (sums R U V r (k+1)) (δ k)) ∧
      (∀ k, Exact (δ k) (diffs R U V r k)) ∧ Surjective (sums R U V r 0) := by
  have cover : ∀ x, ∃ W ∈ ({U,V} : Set (Set X)), x ∈ interior W := fun x => by
    rcases (h ▸ Set.mem_univ x : x ∈ interior U ∪ interior V) with h|h
    · exact ⟨U,.inl rfl,h⟩
    · exact ⟨V,.inr rfl,h⟩
  obtain ⟨δ,h₁,h₂,h₃,h₄⟩ := Sequences.mayerVietoris (C := Sing R X) (within_inter U V)
    (small_pair U V) (within_mono Set.inter_subset_left) (within_mono Set.inter_subset_right)
    (within_small (.inl rfl)) (within_small (.inr rfl)) (base_le (R := R) (U ∩ V) r)
  let e₁ k := LinearEquiv.ofBijective _ (sub_base (R := R) (U ∩ V) r k)
  let e₂ k := (LinearEquiv.ofBijective _ (sub_base (R := R) U r k)).prodCongr
    (LinearEquiv.ofBijective _ (sub_base (R := R) V r k))
  let e₃ k := (LinearEquiv.ofBijective _ (partB (R := R) cover r k)).symm
  have c₁ (k) : Sequences.diffs (within_mono Set.inter_subset_left)
      (within_mono Set.inter_subset_right) k ∘ₗ (e₁ k).toLinearMap =
        (e₂ k).toLinearMap ∘ₗ diffs R U V r k := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,hz,rfl⟩ := rep x
    refine Prod.ext (cls_congr _ _ (push_comp (val U) (incl Set.inter_subset_left) k z).symm) ?_
    change _ = LinearEquiv.ofBijective _ (sub_base (R := R) V r k)
      (-(mapB R (incl Set.inter_subset_right) r k (cls hz)))
    rw [map_neg]
    exact congrArg Neg.neg (cls_congr _ _
      (push_comp (val V) (incl Set.inter_subset_right) k z).symm)
  have c₂ (k) : Sequences.sums (within_small (Or.inl rfl)) (within_small (Or.inr rfl)) k ∘ₗ
      (e₂ k).toLinearMap = (e₃ k).toLinearMap ∘ₗ sums R U V r k := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    obtain ⟨z,hz,rfl⟩ := rep x
    obtain ⟨w,hw,rfl⟩ := rep y
    refine ((LinearEquiv.symm_apply_eq _).mpr ?_).symm
    rfl
  have c₃ (k) : δ k ∘ₗ (e₃ (k+1)).toLinearMap = (e₁ k).toLinearMap ∘ₗ
      ((e₁ k).symm.toLinearMap ∘ₗ δ k ∘ₗ (e₃ (k+1)).toLinearMap) := by
    ext x; simp
  refine ⟨fun k => (e₁ k).symm.toLinearMap ∘ₗ δ k ∘ₗ (e₃ (k+1)).toLinearMap,
    fun k => (Exact.iff_of_ladder_linearEquiv (c₁ k) (c₂ k)).mp (h₁ k),
    fun k => (Exact.iff_of_ladder_linearEquiv (c₂ (k+1)) (c₃ k)).mp (h₂ k),
    fun k => (Exact.iff_of_ladder_linearEquiv (c₃ k) (c₁ k)).mp (h₃ k),?_⟩
  intro x
  obtain ⟨y,hy⟩ := h₄ (e₃ 0 x)
  refine ⟨(e₂ 0).symm y,(e₃ 0).injective ?_⟩
  rw [← hy]
  have := LinearMap.congr_fun (c₂ 0) ((e₂ 0).symm y)
  simpa using this.symm

end Arche.Lessons.Singular.Small
