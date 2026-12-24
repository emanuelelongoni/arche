import Mathlib
import Arche.Lessons.Singular.Theta

/-! top.singular.simplicial.proof: one simplex at a time. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Simplicial
open Pairs Arche.Lessons.Singular.Chains Space Theta Arche.Lessons.Singular.Small Function
open Arche.Lessons.Simplicial.Chains (Complex simplex E d word vtx basis canonical d_join d_one
  d_mem join_mem IsMap)
open Arche.Lessons.Simplicial.Boundary (supports monoC preserves commuteWord)
open scoped ContinuousMap
variable {R : Type} [CommRing R] {V : Type} [Fintype V] [LinearOrder V]

/-- A cone has no reduced homology (top.simplicial.cone). -/
lemma apex_zero {K : Complex V} {a : V} (ha : ∀ t ∈ K.faces, insert a t ∈ K.faces) (k : ℕ) :
    Subsingleton (H (sc R K) (none _) k) := by
  suffices ∀ x : H (sc R K) (none _) k, x = 0 from
    ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨z,hz,rfl⟩ := rep x
  have dz : d R z = 0 := by
    cases k with
    | zero =>
      refine sc_eq (f := d R) (g := 0) (fun t _ hk => ?_) z hz
      rw [Finset.card_eq_zero.mp hk,basis_list (k := 0) rfl]
      simp [word]
    | succ k => exact (Submodule.mem_bot R).mp hz.2
  refine (cls_zero _).mpr (mem_B.mpr ⟨vtx R a * (show E R V from z),
    join_mem R (K := K) (L := K) a (fun _ ht _ => ha _ ht) (Z_le hz),0,Submodule.zero_mem _,?_⟩)
  change d R (vtx R a * (show E R V from z)) + 0 = (show E R V from z)
  rw [d_join,dz,mul_zero,sub_zero,add_zero]

/-- The complex of all faces of `s` is a cone, so it has no reduced homology. -/
lemma cone_zero {s : Finset V} (h : s.Nonempty) (k : ℕ) :
    Subsingleton (H (sc R (simplex s)) (none _) k) :=
  apex_zero (a := h.choose) (fun _ ht => Finset.insert_subset h.choose_spec ht) k

/-- The map that `θ` induces from `(K,L)` to the chains of `|K|` modulo those of `|L|`. -/
abbrev th {K L : Complex V} (k : ℕ) :
    H (sc R K) (sc R L) k →ₗ[R] H (within R (sp K)) (within R (sp L)) k :=
  map (Th R V) (θ_into K) (θ_into L) k
/-- The same for reduced homology. -/
abbrev thr (K : Complex V) (k : ℕ) :
    H (sc R K) (none _) k →ₗ[R] H (within R (sp K)) (none _) k :=
  map (Th R V) (θ_into K) (into_none _ _) k

/-! ### Step 1 -/
variable {K : Complex V} {s : Finset V}

/-- If `θ` gives isomorphisms for `∂s`, it does so for `(|s|,|∂s|)` and hence for `(|K|,|L|)`. -/
theorem step₁ (h : Top K s) (ih : ∀ k, Bijective (thr (R := R) (drop (top_simplex h.ne)) k))
    (k : ℕ) : Bijective (th (R := R) (K := K) (L := drop h) k) := by
  have s₁ : (drop (top_simplex h.ne)).faces ⊆ (simplex s).faces := fun _ g => g.1
  have s₂ : (drop (top_simplex h.ne)).faces ⊆ (drop h).faces :=
    fun _ g => ⟨K.down h.mem g.1,g.2⟩
  have s₃ : (drop h).faces ⊆ K.faces := fun _ g => g.1
  have s₄ : (simplex s).faces ⊆ K.faces := fun _ g => K.down h.mem g
  -- Both reduced homologies of the simplex vanish.
  have full (k) : Bijective (thr (R := R) (simplex s) k) := by
    have := cone_zero (R := R) h.ne k
    have := flat (R := R) h.ne k
    exact ⟨injective_of_subsingleton _,fun y => ⟨0,Subsingleton.elim _ _⟩⟩
  have pair : Bijective (th (R := R) (K := simplex s) (L := drop (top_simplex h.ne)) k) :=
    five_rel (Th R V) _ _ _ (sc_mono s₁) (none_le _)
      (within_mono (sp_mono s₁)) (none_le _) ih full k
  -- `C(s)/C(∂s) = C(K)/C(L)`, both with the basis `s`.
  have hM : ∀ k, (sc R (drop (top_simplex h.ne))).S k =
      (sc R (simplex s)).S k ⊓ (sc R (drop h)).S k := by
    intro k
    ext x
    constructor
    · exact fun g => ⟨sc_mono s₁ k g,sc_mono s₂ k g⟩
    · intro g
      refine supports.mpr fun t ht => ?_
      have a := supports.mp g.1 t ht
      exact ⟨⟨a.1,(supports.mp g.2 t ht).1.2⟩,a.2⟩
  have hJ : ∀ k, (sc R K).S k = (sc R (simplex s)).S k ⊔ (sc R (drop h)).S k := by
    intro k
    refine (sc_span K k).trans (Eq.trans ?_
      (congrArg₂ (· ⊔ ·) (sc_span (simplex s) k) (sc_span (drop h) k)).symm)
    change (Submodule.span R _ : Submodule R (E R V)) = Submodule.span R _ ⊔ Submodule.span R _
    rw [← Submodule.span_union,← Set.image_union]
    congr 2
    ext t
    constructor
    · rintro ⟨a,b⟩
      by_cases e : t = s
      · exact .inl ⟨e.subset,b⟩
      · exact .inr ⟨⟨a,e⟩,b⟩
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · exact ⟨K.down h.mem a,b⟩
      · exact ⟨a.1,b⟩
  have alg := Sequences.second (C := Amb R V) hM hJ (sc_mono s₄) (sc_mono s₂) k
  refine (Bijective.of_comp_iff _ alg).mp ?_
  convert (one_simplex R h k).comp pair using 1
  funext x
  obtain ⟨z,hz,rfl⟩ := rep x
  rfl

/-! ### Step 2 -/

/-- The empty complex: `θ` is the identity of `R` in the degree `-1`. -/
lemma empty_complex (hK : ∀ t ∈ K.faces, t = ∅) (k : ℕ) : Bijective (thr (R := R) K k) := by
  have none₁ (k : ℕ) (x) (hx : x ∈ (within R (sp K)).S (k+1)) : x = 0 := by
    refine supported_into (f := LinearMap.id) (S := (⊥ : Submodule R (C(Δ (k+1),full V) →₀ R)))
      (fun σ hσ => ?_) x hx
    exact absurd (hK _ (hσ (corner 0))) (supp_ne _).ne_empty
  have none₂ (k : ℕ) (x) (hx : x ∈ (sc R K).S (k+1)) : x = 0 := by
    refine sc_eq (f := LinearMap.id) (g := 0) (fun t ht hk => ?_) x hx
    rw [hK t ht] at hk
    simp at hk
  cases k with
  | succ k =>
    constructor
    · intro x y _
      obtain ⟨z,hz,rfl⟩ := rep x
      obtain ⟨w,hw,rfl⟩ := rep y
      exact cls_congr _ _ ((none₂ _ _ (Z_le hz)).trans (none₂ _ _ (Z_le hw)).symm)
    · intro y
      obtain ⟨z,hz,rfl⟩ := rep y
      refine ⟨0,?_⟩
      rw [map_zero]
      exact ((cls_zero hz).mpr (by rw [none₁ _ _ (Z_le hz)]; exact Submodule.zero_mem _)).symm
  | zero =>
    have h₀ : (∅ : Finset V).card = 0 := rfl
    let c : C(Δ 0,full V) →₀ R := Finsupp.single (ray ((∅ : Finset V).orderEmbOfFin h₀)) 1
    have hc : θ R V 0 (basis R ∅) = c := θ_basis h₀
    have line (x) (hx : x ∈ (sc R K).S 0) : ∃ r : R, r • basis R (∅ : Finset V) = x := by
      rw [sc_span] at hx
      have : basis R '' {t | t ∈ K.faces ∧ t.card = 0} ⊆ {basis R (∅ : Finset V)} := by
        rintro _ ⟨t,ht,rfl⟩; rw [hK t ht.1]; rfl
      exact Submodule.mem_span_singleton.mp (Submodule.span_mono this hx)
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨z,hz,rfl⟩ := rep x
      obtain ⟨r,rfl⟩ := line z hz
      obtain ⟨y,hy,q,hq,e⟩ := mem_B.mp ((cls_zero _).mp hx)
      have e : (Sing R (full V)).d 0 y + q = θ R V 0 (r • basis R ∅) := e
      rw [none₁ 0 y hy,(Submodule.mem_bot R).mp hq,map_zero,add_zero,map_smul,hc] at e
      have e : (0 : C(Δ 0,full V) →₀ R) = r • c := e
      have hr : r = 0 := by
        have := congrArg (fun z : C(Δ 0,full V) →₀ R =>
          z (ray ((∅ : Finset V).orderEmbOfFin h₀))) e
        simpa [c] using this.symm
      refine (cls_zero _).mpr ?_
      rw [hr,zero_smul]
      exact Submodule.zero_mem _
    · intro y
      obtain ⟨z,hz,rfl⟩ := rep y
      let r := (show C(Δ 0,full V) →₀ R from z) (ray ((∅ : Finset V).orderEmbOfFin h₀))
      refine ⟨cls (z := r • basis R (∅ : Finset V))
        (Submodule.smul_mem _ r (basis_sc K.empty h₀)),cls_congr _ _ ?_⟩
      change θ R V 0 (r • basis R ∅) = z
      rw [map_smul,hc]
      refine Finsupp.ext fun σ => ?_
      have : σ = ray ((∅ : Finset V).orderEmbOfFin h₀) :=
        ContinuousMap.ext fun t => isEmptyElim t
      rw [this]
      simp [c,r]

/-- Step 2 for reduced homology, by induction on the number of simplices. -/
theorem step₂ (K : Complex V) (k : ℕ) : Bijective (thr (R := R) K k) := by
  induction hN : K.faces.ncard using Nat.strong_induction_on generalizing K k with
  | _ N ih =>
    by_cases hK : ∀ t ∈ K.faces, t = ∅
    · exact empty_complex hK k
    push Not at hK
    obtain ⟨t,ht,hne⟩ := hK
    -- A simplex of the largest dimension.
    obtain ⟨s,hs,hmax⟩ := Set.exists_max_image K.faces Finset.card (Set.toFinite _) ⟨t,ht⟩
    have h : Top K s := ⟨Finset.card_pos.mp ((Finset.card_pos.mpr hne).trans_le (hmax t ht)),hs,
      fun u hu g => (Finset.eq_of_subset_of_card_le g (hmax u hu)).symm⟩
    have less {L : Complex V} (hL : L.faces ⊆ (drop h).faces) (k) : Bijective (thr (R := R) L k) :=
      ih _ (by
        rw [← hN]
        exact Set.ncard_lt_ncard ⟨fun _ g => (hL g).1,fun g => (hL (g hs)).2 rfl⟩
          (Set.toFinite _)) L k rfl
    exact five_mid (Th R V) (θ_into K) (θ_into (drop h)) (into_none _ _)
      (sc_mono fun _ g => g.1) (none_le _) (within_mono (sp_mono fun _ g => g.1)) (none_le _)
      (less (Set.Subset.refl _)) (step₁ h (less fun _ g => ⟨K.down hs g.1,g.2⟩)) k

/-- Part (a) for the chains in the surrounding space. -/
theorem partA {K L : Complex V} (h : L.faces ⊆ K.faces) (k : ℕ) :
    Bijective (th (R := R) (K := K) (L := L) k) :=
  five_rel (Th R V) _ _ _ (sc_mono h) (none_le _) (within_mono (sp_mono h)) (none_le _)
    (step₂ L) (step₂ K) k

/-- The homology of the pair of spaces `(|K|,|L|)`, in the degree `k - 1`. -/
abbrev HSp (R : Type) [CommRing R] (K L : Complex V) (k : ℕ) :=
  H (all (Sing R (sp K))) (within R (val (sp K) ⁻¹' sp L)) k

lemma sp_bij {K L : Complex V} (h : L.faces ⊆ K.faces) (k : ℕ) : Bijective
    (map (push R (val (sp K))) (val_into (sp K))
      (push_into _ (Set.mapsTo_preimage (val (sp K)) (sp L))) k) :=
  sub_bij (Set.mapsTo_preimage _ _) (fun _ g => ⟨sp_mono h g,g⟩) k

/-- The isomorphism `H(K,L) → H(|K|,|L|)` that `θ` induces. -/
def iso {K L : Complex V} (h : L.faces ⊆ K.faces) (k : ℕ) :
    H (sc R K) (sc R L) k ≃ₗ[R] HSp R K L k :=
  (LinearEquiv.ofBijective _ (partA h k)).trans (LinearEquiv.ofBijective _ (sp_bij h k)).symm

/-- `iso` sends the class of `z` to the class of `θ(z)`, a chain in `|K|`. -/
lemma iso_rule {K L : Complex V} (h : L.faces ⊆ K.faces) {k : ℕ} {z : E R V}
    (hz : z ∈ Z (sc R K) (sc R L) k) {y : (Sing R (sp K)).M k}
    (hy : y ∈ Z (all _) (within R (val (sp K) ⁻¹' sp L)) k)
    (e : (push R (val (sp K))).f k y = θ R V k z) : iso h k (cls (C := Amb R V) hz) = cls hy := by
  rw [iso,LinearEquiv.trans_apply,LinearEquiv.symm_apply_eq]
  exact cls_congr _ _ e.symm

/-! ### Step 3 -/
section natural
variable {W : Type} [Fintype W] [LinearOrder W]

/-- `φ_*` on simplicial chains. -/
def star (R : Type) [CommRing R] (φ : V → W) : Hom (Amb R V) (Amb R W) :=
  ⟨fun _ => (Arche.Lessons.Simplicial.Chains.push R φ).toLinearMap,fun _ x => by
    refine LinearMap.congr_fun
      (f := d R ∘ₗ (Arche.Lessons.Simplicial.Chains.push R φ).toLinearMap)
      (g := (Arche.Lessons.Simplicial.Chains.push R φ).toLinearMap ∘ₗ d R)
      ((basis R).ext fun s => ?_) x
    rw [canonical]
    exact commuteWord R φ _⟩

/-- `|φ|(x)(w) = Σ x(v)` over all `v` with `φ(v) = w`. -/
def geo (φ : V → W) : C(full V,full W) where
  toFun x := ⟨fun w => ∑ v, if φ v = w then x.1 v else 0,
    fun w => Finset.sum_nonneg fun v _ => by split_ifs; exacts [x.2.1 v,le_rfl],by
    rw [Finset.sum_comm]
    simpa using x.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun w => continuous_finsetSum _ fun v _ => ?_) _
    split_ifs
    · exact (continuous_apply v).comp continuous_subtypeVal
    · exact continuous_const

lemma geo_supp (φ : V → W) (x : full V) : supp (geo φ x) ⊆ (supp x).image φ := by
  intro w hw
  rw [mem_supp] at hw
  obtain ⟨v,_,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hw)
  split_ifs at hv with e
  · exact Finset.mem_image.mpr ⟨v,by by_contra g; exact hv (not_supp.mp g),e⟩
  · exact absurd rfl hv

lemma geo_sp {φ : V → W} {K : Complex V} {K' : Complex W} (hφ : IsMap K K' φ) :
    Set.MapsTo (geo φ) (sp K) (sp K') := fun x hx => K'.down (hφ _ hx) (geo_supp φ x)

lemma star_into {φ : V → W} {K : Complex V} {K' : Complex W} (hφ : IsMap K K' φ) :
    Into (star R φ) (sc R K) (sc R K') := fun _ _ h => preserves R hφ h

/-- A map of complexes composed with another one. -/
def comp {C C' C'' : Cx.{0} R} (g : Hom C' C'') (f : Hom C C') : Hom C C'' :=
  ⟨fun k => g.f k ∘ₗ f.f k,fun k x => by
    change C''.d k (g.f _ (f.f _ x)) = g.f _ (f.f _ _); rw [g.comm,f.comm]⟩

/-- `|φ| ∘ θ` and `θ ∘ φ_*` agree on homology, because both respect the carriers `C(|φ(s)|)`. -/
theorem square {φ : V → W} {K L : Complex V} {K' L' : Complex W} (h : L.faces ⊆ K.faces)
    (hK : IsMap K K' φ) (hL : IsMap L L' φ) (k : ℕ) :
    map (comp (push R (geo φ)) (Th R V)) (P := sc R K) (Q := sc R L)
        (fun k x g => push_into _ (geo_sp hK) k _ (θ_into K k x g))
        (fun k x g => push_into _ (geo_sp hL) k _ (θ_into L k x g)) k =
      map (comp (Th R W) (star R φ)) (fun k x g => θ_into K' k _ (star_into hK k x g))
        (fun k x g => θ_into L' k _ (star_into hL k x g)) k := by
  have own (s : Finset V) : IsMap (simplex s) (simplex (s.image φ)) φ :=
    fun _ g => Finset.image_subset_image g
  refine carriers _ _ (K := K) (fun s => within R (sp (simplex (s.image φ))))
    (fun s t g => within_mono (sp_mono fun _ u => Finset.Subset.trans u
      (Finset.image_subset_image g)))
    (fun s _ g k => flat (g.image φ) k) ?_ ?_ ?_ h _ _ _ _ ?_ ?_ k
  · intro s _ k hk
    exact push_into _ (geo_sp (own s)) k _ (θ_into _ k _ (basis_sc (Finset.Subset.refl s) hk))
  · intro s _ k hk
    exact θ_into _ k _ (star_into (own s) k _ (basis_sc (Finset.Subset.refl s) hk))
  · -- In the lowest degree both maps send `1` to the empty simplex.
    have h₀ (U : Type) [Fintype U] [LinearOrder U] : basis R (∅ : Finset U) =
        word R (List.ofFn (Fin.elim0 : Fin 0 → U)) := by
      rw [basis_list (k := 0) rfl]; simp
    change psh R (geo φ) 0 (θ R V 0 (basis R ∅)) =
      θ R W 0 (Arche.Lessons.Simplicial.Chains.push R φ (basis R ∅))
    rw [h₀,Arche.Lessons.Simplicial.Boundary.onWord,θ_list _ (fun i => i.elim0),psh_single]
    have : List.map φ (List.ofFn (Fin.elim0 : Fin 0 → V)) = List.ofFn (Fin.elim0 : Fin 0 → W) := by
      simp
    rw [this,θ_list _ (fun i => i.elim0)]
    congr 1
    exact ContinuousMap.ext fun t => isEmptyElim t
  · exact fun s hs => within_mono (sp_mono fun _ g => K'.down (hK s hs) g)
  · exact fun s hs => within_mono (sp_mono fun _ g => L'.down (hL s hs) g)

/-- `|φ|` as a map of the spaces `|K| → |K'|`. -/
def geoOn {φ : V → W} {K : Complex V} {K' : Complex W} (hφ : IsMap K K' φ) : C(sp K,sp K') :=
  ⟨fun x => ⟨geo φ x.1,geo_sp hφ x.2⟩,by fun_prop⟩

/-- top.singular.simplicial.proof, part (b): the isomorphisms commute with simplicial maps. -/
theorem partB {φ : V → W} {K L : Complex V} {K' L' : Complex W} (h : L.faces ⊆ K.faces)
    (h' : L'.faces ⊆ K'.faces) (hK : IsMap K K' φ) (hL : IsMap L L' φ) (k : ℕ)
    (x : H (sc R K) (sc R L) k) :
    map (push R (geoOn hK)) (into_all _ (all _)) (push_into (A := val (sp K) ⁻¹' sp L)
        (B := val (sp K') ⁻¹' sp L') (geoOn hK) fun _ g => geo_sp hL g) k (iso h k x) =
      iso h' k (map (star R φ) (star_into hK) (star_into hL) k x) := by
  apply (sp_bij (R := R) h' k).1
  have e₁ : ∀ y, map (push R (val (sp K'))) (val_into (sp K'))
      (push_into _ (Set.mapsTo_preimage (val (sp K')) (sp L'))) k (iso h' k y) = th k y := by
    intro y
    exact (LinearEquiv.ofBijective _ (sp_bij h' k)).apply_symm_apply _
  rw [e₁]
  have e₂ : map (push R (val (sp K))) (val_into (sp K))
      (push_into _ (Set.mapsTo_preimage (val (sp K)) (sp L))) k (iso h k x) = th k x :=
    (LinearEquiv.ofBijective _ (sp_bij h k)).apply_symm_apply _
  have sq := LinearMap.congr_fun (square (R := R) h hK hL k) x
  obtain ⟨z,hz,rfl⟩ := rep x
  refine Eq.trans ?_ sq
  generalize iso h k (cls hz) = y at e₂ ⊢
  obtain ⟨w,hw,rfl⟩ := rep y
  -- Both sides are the image under `|φ|` of the class of `θ(z)`.
  have := congrArg (map (push R (geo φ)) (push_into _ (geo_sp hK)) (push_into _ (geo_sp hL)) k) e₂
  refine Eq.trans (cls_congr _ _ ?_) this
  exact (push_comp (val (sp K')) (geoOn hK) k w).trans (push_comp (geo φ) (val (sp K)) k w).symm
end natural

/-- Part (b): for two orders of the vertices the isomorphisms agree on each class. -/
theorem order_free {V : Type} [Fintype V] (i j : LinearOrder V) {K L : Complex V}
    (h : L.faces ⊆ K.faces) (k : ℕ) (z : E R V)
    (hi : z ∈ Z (@sc R _ V _ i K) (@sc R _ V _ i L) k)
    (hj : z ∈ Z (@sc R _ V _ j K) (@sc R _ V _ j L) k) :
    @iso R _ V _ i K L h k (@cls _ _ (@Amb R _ V _ i) _ _ k z hi) =
      @iso R _ V _ j K L h k (@cls _ _ (@Amb R _ V _ j) _ _ k z hj) := by
  have hK : @IsMap V V _ _ (@LinearOrder.toDecidableEq _ j) K K id := fun t g => by
    rw [@Finset.image_id]; exact g
  have hL : @IsMap V V _ _ (@LinearOrder.toDecidableEq _ j) L L id := fun t g => by
    rw [@Finset.image_id]; exact g
  have e := @partB R _ V _ i V _ j id K L K L h h hK hL k (@cls _ _ (@Amb R _ V _ i) _ _ k z hi)
  have one : Arche.Lessons.Simplicial.Chains.push R (id : V → V) z = z := by
    have : Arche.Lessons.Simplicial.Chains.push R (id : V → V) = AlgHom.id R _ := by
      rw [Arche.Lessons.Simplicial.Chains.push,← ExteriorAlgebra.map_id]
      congr 1
      exact Finsupp.lhom_ext' fun a => LinearMap.ext_ring (by simp)
    rw [this]; rfl
  have gid : @geoOn V _ i V _ j id K K hK = ContinuousMap.id _ := by
    ext x v
    simp [geoOn,geo]
  refine Eq.trans ?_ (e.trans (congrArg _ (cls_congr _ _ one)))
  generalize @iso R _ V _ i K L h k (@cls _ _ (@Amb R _ V _ i) _ _ k z hi) = y
  obtain ⟨w,hw,rfl⟩ := rep y
  refine cls_congr _ _ (Eq.trans (push_id k w).symm ?_)
  rw [gid]
  rfl

/-! ### Step 4, and the ordinary homology of a complex -/

/-- The empty complex. -/
def pt (V : Type) [Fintype V] [LinearOrder V] : Complex V :=
  ⟨{∅},rfl,fun h g => Finset.subset_empty.mp ((Set.mem_singleton_iff.mp h) ▸ g)⟩
lemma pt_le (K : Complex V) : (pt V).faces ⊆ K.faces := by rintro _ rfl; exact K.empty
lemma sp_pt : sp (pt V) = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => (supp_ne x).ne_empty hx

lemma pt_high (k : ℕ) : (sc R (pt V)).S (k+1) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  refine sc_eq (f := LinearMap.id) (g := 0) (fun t ht hk => ?_) x hx
  rw [Set.mem_singleton_iff.mp ht] at hk
  simp at hk
lemma pt_low (K : Complex V) : (sc R (pt V)).S 0 = (sc R K).S 0 := by
  refine le_antisymm (sc_mono (pt_le K) 0) ?_
  exact sc_into (f := LinearMap.id) fun t _ hk => basis_sc (Finset.card_eq_zero.mp hk) hk

/-- `H_n(K)` of `Arche.Lessons.Simplicial.Chains` is the homology of the pair with the empty
complex. -/
lemma ordinary (K : Complex V) (n : ℕ) :
    ∃ e : Arche.Lessons.Simplicial.Chains.H R K false (n+1) ≃ₗ[R]
      H (sc R K) (sc R (pt V)) (n+1),
      ∀ (z : E R V) (hz : z ∈ Arche.Lessons.Simplicial.Chains.Z R K false (n+1)),
        ∃ hz' : z ∈ Z (sc R K) (sc R (pt V)) (n+1),
          e (Arche.Lessons.Simplicial.Boundary.cls ⟨z,hz⟩) = cls (C := Amb R V) hz' := by
  have hB : Arche.Lessons.Simplicial.Chains.B R K false (n+1) = B (sc R K) (sc R (pt V)) (n+1) := by
    rw [B,pt_high]
    refine Eq.trans ?_ (sup_bot_eq _).symm
    change Submodule.map (Arche.Lessons.Simplicial.Chains.diff R false (n+2)) _ = _
    rw [Arche.Lessons.Simplicial.Chains.diff,ite_eq_left (Or.inr (by omega))]
    rfl
  have hZ : Arche.Lessons.Simplicial.Chains.Z R K false (n+1) = Z (sc R K) (sc R (pt V)) (n+1) := by
    ext x
    refine and_congr_right fun hx => ?_
    cases n with
    | zero =>
      refine ⟨fun _ => ?_,fun _ => by simp [Arche.Lessons.Simplicial.Chains.diff]⟩
      change d R x ∈ (sc R (pt V)).S 0
      rw [pt_low K]
      exact (sc R K).cl 0 x hx
    | succ n =>
      change Arche.Lessons.Simplicial.Chains.diff R false (n+2) x = 0 ↔ d R x ∈ (sc R (pt V)).S (n+1)
      rw [pt_high,Arche.Lessons.Simplicial.Chains.diff,ite_eq_left (Or.inr (by omega))]
      exact (Submodule.mem_bot R).symm
  have gen : ∀ (Z₁ Z₂ B₁ B₂ : Submodule R (E R V)), Z₁ = Z₂ → B₁ = B₂ →
      ∃ e : (Z₁ ⧸ B₁.comap Z₁.subtype) ≃ₗ[R] (Z₂ ⧸ B₂.comap Z₂.subtype), ∀ z (hz : z ∈ Z₁),
        ∃ hz' : z ∈ Z₂, e (Submodule.Quotient.mk ⟨z,hz⟩) = Submodule.Quotient.mk ⟨z,hz'⟩ := by
    rintro Z₁ _ B₁ _ rfl rfl
    exact ⟨LinearEquiv.refl _ _,fun z hz => ⟨hz,rfl⟩⟩
  exact gen _ _ _ _ hZ hB

/-- Part (a) without a subcomplex: `H_n(K) ≅ H_n(|K|)`, induced by `θ`. -/
theorem partA_abs (K : Complex V) (n : ℕ) :
    ∃ e : Arche.Lessons.Simplicial.Chains.H R K false (n+1) ≃ₗ[R] HAbs R (sp K) n,
      ∀ (z : E R V) (hz : z ∈ Arche.Lessons.Simplicial.Chains.Z R K false (n+1))
        (y : (Sing R (sp K)).M (n+1)) (hy : y ∈ Z (all _) (within R ∅) (n+1)),
        (push R (val (sp K))).f (n+1) y = θ R V (n+1) z →
          e (Arche.Lessons.Simplicial.Boundary.cls ⟨z,hz⟩) = cls hy := by
  have h : val (sp K) ⁻¹' sp (pt V) = ∅ := by rw [sp_pt,Set.preimage_empty]
  obtain ⟨e,he⟩ := ordinary (R := R) K n
  have rule := fun z hz y hy => iso_rule (R := R) (pt_le K) (k := n+1) (z := z) hz (y := y) hy
  generalize iso (R := R) (pt_le K) (n+1) = f at rule
  revert f
  delta HSp
  rw [h]
  intro f rule
  refine ⟨e.trans f,fun z hz y hy g => ?_⟩
  obtain ⟨hz',q⟩ := he z hz
  rw [LinearEquiv.trans_apply,q]
  exact rule z hz' y hy g

/-- top.singular.simplicial.proof, part (c). -/
theorem partC {W : Type} [Fintype W] [LinearOrder W] {K : Complex V} {K' : Complex W}
    (e : sp K ≃ₕ sp K') (n : ℕ) : Nonempty (Arche.Lessons.Simplicial.Chains.H R K false (n+1) ≃ₗ[R]
      Arche.Lessons.Simplicial.Chains.H R K' false (n+1)) :=
  ⟨(partA_abs K n).choose.trans ((LinearEquiv.ofBijective _
    (Homotopy.partB (R := R) e n)).trans (partA_abs K' n).choose.symm)⟩

/-- top.singular.simplicial.proof: parts (a), (b) and (c). A complex contains the empty face, and
a subcomplex `L` may be the empty complex `{∅}`. The index `k` stands for the degree `k - 1`. -/
theorem certificate (R : Type) [CommRing R] :
    -- (a) `θ` commutes with the boundaries and induces isomorphisms, also for pairs.
    (∀ (V : Type) [Fintype V] [LinearOrder V],
      (∀ k x, bd R (full V) k (θ R V (k+1) x) = θ R V k (d R x)) ∧
      (∀ (k : ℕ) (f : Fin k → V), StrictMono f →
        θ R V k (word R (List.ofFn f)) = Finsupp.single (aff convex_full (vertex ∘ f)) 1) ∧
      (∀ (K : Complex V) (n : ℕ),
        ∃ e : Arche.Lessons.Simplicial.Chains.H R K false (n+1) ≃ₗ[R] HAbs R (sp K) n,
          ∀ (z : E R V) (hz : z ∈ Arche.Lessons.Simplicial.Chains.Z R K false (n+1))
            (y : (Sing R (sp K)).M (n+1)) (hy : y ∈ Z (all _) (within R ∅) (n+1)),
            (push R (val (sp K))).f (n+1) y = θ R V (n+1) z →
              e (Arche.Lessons.Simplicial.Boundary.cls ⟨z,hz⟩) = cls hy) ∧
      (∀ (K L : Complex V) (h : L.faces ⊆ K.faces) (k : ℕ) (z : E R V)
        (hz : z ∈ Z (sc R K) (sc R L) k) (y : (Sing R (sp K)).M k)
        (hy : y ∈ Z (all _) (within R (val (sp K) ⁻¹' sp L)) k),
        (push R (val (sp K))).f k y = θ R V k z → iso h k (cls (C := Amb R V) hz) = cls hy)) ∧
    -- (b) The isomorphisms do not depend on the order and commute with simplicial maps.
    (∀ (V : Type) [Fintype V] (i j : LinearOrder V) (K L : Complex V) (h : L.faces ⊆ K.faces)
      (k : ℕ) (z : E R V) (hi : z ∈ Z (@sc R _ V _ i K) (@sc R _ V _ i L) k)
      (hj : z ∈ Z (@sc R _ V _ j K) (@sc R _ V _ j L) k),
      @iso R _ V _ i K L h k (@cls _ _ (@Amb R _ V _ i) _ _ k z hi) =
        @iso R _ V _ j K L h k (@cls _ _ (@Amb R _ V _ j) _ _ k z hj)) ∧
    (∀ (V W : Type) [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W] (φ : V → W)
      (K L : Complex V) (K' L' : Complex W) (h : L.faces ⊆ K.faces) (h' : L'.faces ⊆ K'.faces)
      (hK : IsMap K K' φ) (hL : IsMap L L' φ) (k : ℕ) (x : H (sc R K) (sc R L) k),
      map (push R (geoOn hK)) (into_all _ (all _)) (push_into (A := val (sp K) ⁻¹' sp L)
        (B := val (sp K') ⁻¹' sp L') (geoOn hK) fun _ g => geo_sp hL g) k (iso h k x) =
      iso h' k (map (star R φ) (star_into hK) (star_into hL) k x)) ∧
    -- (c) Homotopy equivalent spaces have the same simplicial homology.
    (∀ (V W : Type) [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
      (K : Complex V) (K' : Complex W), Nonempty (sp K ≃ₕ sp K') → ∀ n,
      Nonempty (Arche.Lessons.Simplicial.Chains.H R K false (n+1) ≃ₗ[R]
        Arche.Lessons.Simplicial.Chains.H R K' false (n+1))) :=
  ⟨fun _ _ _ => ⟨θ_bd,fun _ f hf => θ_list f hf,partA_abs,
      fun _ _ h _ _ hz _ hy e => iso_rule h hz hy e⟩,
    fun _ _ i j _ _ h k z hi hj => order_free i j h k z hi hj,
    fun _ _ _ _ _ _ _ _ _ _ _ h h' hK hL k x => partB h h' hK hL k x,
    fun _ _ _ _ _ _ _ _ ⟨e⟩ n => partC e n⟩
end Arche.Lessons.Singular.Simplicial
