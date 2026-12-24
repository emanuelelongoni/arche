import Arche.Lessons.CharacteristicClasses.Thom

/-! Step 1 of top.bundles.projective-bundle.proof: the product with a generator of `H^d(K,K^*)` is
an isomorphism `H^n(Y,B) → H^{n+d}(Y × K, B × K ∪ Y × K^*)` for `K = ℝ` and for `K = ℂ`. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Cross
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative Arche.Lessons.CharacteristicClasses.Cup
open Arche.Lessons.CharacteristicClasses.Cohomology Arche.Lessons.CharacteristicClasses.Thom
open Arche.Lessons.Singular.Small (within_mono within_small incl)
universe u v w

section thom
variable {R : Type v} [CommRing R] {Y : Type u} [TopologicalSpace Y] {Z : Type w} [TopologicalSpace Z]
variable (e : Z ≃ₜ Y × ℝ) (B : Set Y)

/-- The part of `Z` ovr `B`. -/
abbrev ovr : Set Z := pr e ⁻¹' B
lemma inv_mem (p : B × ℝ) : e.symm (p.1.1,p.2) ∈ ovr e B := by
  change (e (e.symm _)).1 ∈ B; rw [e.apply_symm_apply]; exact p.1.2
def eInv (p : B × ℝ) : ↥(ovr e B) := ⟨e.symm (p.1.1,p.2),inv_mem e B p⟩
def eFun (z : ↥(ovr e B)) : B × ℝ := (⟨pr e z.1,z.2⟩,ht e z.1)
/-- It is `B × ℝ`. -/
def eB : ↥(ovr e B) ≃ₜ B × ℝ where
  toFun := eFun e B
  invFun := eInv e B
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv p := Prod.ext (Subtype.ext (congrArg (fun q : Y × ℝ => q.1) (e.apply_symm_apply (p.1.1,p.2))))
    (congrArg (fun q : Y × ℝ => q.2) (e.apply_symm_apply (p.1.1,p.2)))
  continuous_toFun := by unfold eFun; fun_prop
  continuous_invFun := by
    unfold eInv
    exact (e.symm.continuous.comp (by fun_prop)).subtype_mk _

/-- Step 1 for `K = ℝ`, for cochains with values in those that vanish on both sets. -/
theorem step (k : ℕ) : Bijective (hm (times (R := R) (B := B) (pr e) (ht e)
    (push_into (A := ovr e B) (pr e) fun _ h => h) (good (A := ovr e B) (B := off (ht e)))) k) := by
  have s := short_restrict (R := R) (S := B) (P := fun _ => {σ | ∀ t, σ t ∈ B})
    (Q := fun _ => {σ | ∀ t, σ t ∈ (∅ : Set Y)}) (T := fun _ => {σ | ∀ t, σ t ∈ (∅ : Set B)})
    (hP := fun _ _ h i t => h (face i t)) (hQ := fun _ _ h i t => h (face i t))
    (hT := fun _ _ h i t => h (face i t))
    (fun _ _ => ⟨.inr,fun g => g.elim (fun g t => (g t).elim) id⟩) (fun _ _ => Iff.rfl)
    (fun k => within_mono (Set.empty_subset B) k) (nothing (val B))
  have s' := short_restrict (R := R) (S := ovr e B)
    (P := fun k => {σ | k = 0 ∨ ∃ U ∈ ({ovr e B,off (ht e)} : Set (Set Z)), ∀ t, σ t ∈ U})
    (Q := fun _ => {σ | ∀ t, σ t ∈ off (ht e)}) (T := fun _ => {σ | ∀ t, σ t ∈ off (ht (eB e B))})
    (hP := fun k σ h i => (small_mem _).mpr (((small_mem _).mp h).imp
      (fun h t => h (face i t)) fun h t => h (face i t)))
    (hQ := fun _ _ h i t => h (face i t)) (hT := fun _ _ h i t => h (face i t))
    (fun k σ => (small_mem σ).trans or_comm) (fun _ _ => Iff.rfl)
    (fun k => within_small (U := off (ht e)) (𝒰 := {ovr e B,off (ht e)}) (Or.inr rfl) k)
    (push_into (val (ovr e B)) fun _ h => h)
  refine two_three s (shShort s') _ (times (pr e) (ht e) (nothing _) goodR)
    (times (pr (eB e B)) (ht (eB e B)) (nothing _) goodR) (fun k x => ?_) (fun k x => ?_)
    (first e) (first (eB e B)) k
  · cases k with
    | zero =>
      rw [low_zero x]
      change (0 : (CC R Z (off (ht e))).M 1) = _
      exact (map_zero ((shMap (chmap (Hom.id (Sing R Z)) _)).f 0)).symm
    | succ k =>
      refine cc_ext (R := R) (X := Z) (k := k+2) fun σ => ?_
      refine (ev_times _ _ _ _ k _ σ).trans ?_
      exact (ev_times (S := Small.small R {ovr e B,off (ht e)}) _ _ _ (good (A := ovr e B) (B := off (ht e))) k x σ).symm
  · cases k with
    | zero =>
      rw [low_zero x]
      exact (map_zero ((shMap (chmap (push R (val (ovr e B))) _)).f 0)).symm
    | succ k =>
      refine cc_ext (R := R) (X := ovr e B) (k := k+2) fun σ => ?_
      refine (ev_times _ _ _ _ k _ σ).trans (.trans ?_ (ev_push (val (ovr e B))
        (push_into (A := off (ht (eB e B))) (B := off (ht e)) (val (ovr e B)) fun _ h => h) _ σ).symm)
      refine .trans ?_ (ev_times (S := within R (off (ht e))) _ _ _ goodR k x _).symm
      refine congrArg₂ (· * ·) (ev_push (val B) (nothing (val B)) x _) ?_
      rw [uu,uu,ev_coc,ev_coc]; rfl
end thom

/-! ### The product of three relative classes -/
section assoc
variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- For open sets the cochains that vanish on each of them have the cohomology of `(X, ⋃)`. -/
theorem cover_bij (𝒰 : Set (Set X)) (hU : ∀ U ∈ 𝒰, IsOpen U) {D : Set X} (hD : D = ⋃₀ 𝒰)
    (i : Into (Hom.id (Sing R X)) (Small.small R 𝒰) (within R D)) (k : ℕ) :
    Bijective (hm (chmap (R := R) (Hom.id _) i) k) := by
  have cover : ∀ x : D, ∃ U ∈ (Set.preimage (val D) '' 𝒰), x ∈ interior U := fun x => by
    have hx : x.1 ∈ ⋃₀ 𝒰 := by rw [← hD]; exact x.2
    obtain ⟨U,h,hx⟩ := hx
    exact ⟨_,⟨U,h,rfl⟩,by rwa [((hU U h).preimage (val D).continuous).interior_eq]⟩
  have hs {X : Type u} [TopologicalSpace X] {𝒰 : Set (Set X)} (k) (σ : C(Δ (k+1),X)) (i : Fin (k+1))
      (h : k + 1 = 0 ∨ ∃ U ∈ 𝒰, ∀ t, σ t ∈ U) : k = 0 ∨ ∃ U ∈ 𝒰, ∀ t, σ.comp (face i) t ∈ U := by
    rcases h with h|⟨U,hU,h⟩
    · simp at h
    · exact .inr ⟨U,hU,fun t => h _⟩
  have e (k) (τ : C(Δ k,D)) : (k = 0 ∨ ∃ U ∈ (Set.preimage (val D) '' 𝒰), ∀ t, τ t ∈ U) ↔
      (k = 0 ∨ ∃ U ∈ 𝒰, ∀ t, (val D).comp τ t ∈ U) := by
    refine or_congr_right ⟨?_,?_⟩
    · rintro ⟨_,⟨U,hU,rfl⟩,h⟩; exact ⟨U,hU,h⟩
    · rintro ⟨U,hU,h⟩; exact ⟨_,⟨U,hU,rfl⟩,h⟩
  have s := short_restrict (R := R) (S := D) (P := fun _ => {σ | ∀ t, σ t ∈ D})
    (Q := fun k => {σ | k = 0 ∨ ∃ U ∈ 𝒰, ∀ t, σ t ∈ U})
    (T := fun k => {σ | k = 0 ∨ ∃ U ∈ (Set.preimage (val D) '' 𝒰), ∀ t, σ t ∈ U})
    (hP := fun _ _ h i t => h (face i t)) (hQ := fun k σ h i => hs k σ i h) (hT := fun k σ h i => hs k σ i h)
    (fun k σ => ⟨.inr,fun g => g.elim (fun g t => by
      rcases g with rfl|⟨U,hU,h⟩
      · exact isEmptyElim t
      · rw [hD]; exact ⟨U,hU,h t⟩) id⟩) e i (into_push _ fun k σ hσ => (e k σ).mp hσ)
  exact s.bij_left (small_acyclic cover) k

variable {A B C D₁ D₂ D : Set X}
lemma mem3 {k} (σ : C(Δ k,X)) :
    (k = 0 ∨ ∃ U ∈ ({A,B,C} : Set (Set X)), ∀ t, σ t ∈ U) ↔
      (∀ t, σ t ∈ A) ∨ (∀ t, σ t ∈ B) ∨ ∀ t, σ t ∈ C := by
  constructor
  · rintro (rfl|⟨U,rfl|rfl|rfl,h⟩)
    · exact .inl fun t => isEmptyElim t
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (h|h|h)
    · exact .inr ⟨A,Or.inl rfl,h⟩
    · exact .inr ⟨B,Or.inr (Or.inl rfl),h⟩
    · exact .inr ⟨C,Or.inr (Or.inr rfl),h⟩
lemma ev_small {k} (f : (Join (X := X) R A B).M k) {σ : C(Δ k,X)} (h : (∀ t, σ t ∈ A) ∨ ∀ t, σ t ∈ B) :
    ev f σ = 0 := ev_van f ((small_mem σ).mpr h)
lemma ev_sub {Q : Sub (Sing R X)} {k} (f g : (Ch (Sing R X) Q).M k) (σ) : ev (f - g) σ = ev f σ - ev g σ := rfl
lemma cup_sub_left {P Q S : Sub (Sing R X)} {p q n : ℕ} (G : Good P Q S) (h : p + q = n)
    (f f' : (Ch (Sing R X) P).M (p+1)) (g) : cup G h (f - f') g = cup G h f g - cup G h f' g :=
  cc_ext fun σ => by rw [ev_sub,ev_cup,ev_cup,ev_cup,ev_sub,sub_mul]
lemma cup_sub_right {P Q S : Sub (Sing R X)} {p q n : ℕ} (G : Good P Q S) (h : p + q = n)
    (f : (Ch (Sing R X) P).M (p+1)) (g g') : cup G h f (g - g') = cup G h f g - cup G h f g' :=
  cc_ext fun σ => by rw [ev_sub,ev_cup,ev_cup,ev_cup,ev_sub,mul_sub]
lemma goodl : Good (Small.small R {A,B}) (within R C) (Small.small R {A,B,C}) := fun h f g =>
  fam_van fun σ hσ => by
    rw [Finsupp.linearCombination_single,one_smul]
    rcases (mem3 σ).mp hσ with hσ|hσ|hσ
    · rw [cupf,ev_small f (.inl fun t => hσ _),zero_mul]
    · rw [cupf,ev_small f (.inr fun t => hσ _),zero_mul]
    · rw [cupf,ev_in g fun t => hσ _,mul_zero]
lemma goodr : Good (within R A) (Small.small R {B,C}) (Small.small R {A,B,C}) := fun h f g =>
  fam_van fun σ hσ => by
    rw [Finsupp.linearCombination_single,one_smul]
    rcases (mem3 σ).mp hσ with hσ|hσ|hσ
    · rw [cupf,ev_in f fun t => hσ _,zero_mul]
    · rw [cupf,ev_small g (.inl fun t => hσ _),mul_zero]
    · rw [cupf,ev_small g (.inr fun t => hσ _),mul_zero]
lemma low_join (f : (Join (X := X) R A B).M 0) : f = 0 :=
  cc_ext fun _ => ev_van f ((small_mem _).mpr (.inl fun t => isEmptyElim t))
variable {p q r n m l : ℕ}
lemma Bd_l (h : p + q = n) {f : (Join (X := X) R A B).M (p+1)} {g : (CC R X C).M (q+1)}
    (hf : f ∈ Bd (Join R A B) (p+1)) (hg : (CC R X C).δ _ g = 0) :
    cup goodl h f g ∈ Bd (Ch (Sing R X) (Small.small R {A,B,C})) (n+1) := by
  obtain ⟨a,rfl⟩ := hf
  cases p with
  | zero =>
    rw [low_join a,map_zero]
    convert Submodule.zero_mem _
    exact cc_ext fun σ => by simp [ev_cup]
  | succ p =>
    obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨p+q,by omega⟩
    refine ⟨cup goodl (by omega) a g,?_⟩
    rw [leibniz goodl (by omega) h (by omega),hg]
    exact cc_ext fun σ => by simp [ev_cup]
lemma Bd_r (h : p + q = n) {f : (CC R X A).M (p+1)} {g : (Join (X := X) R B C).M (q+1)}
    (hf : (CC R X A).δ _ f = 0) (hg : g ∈ Bd (Join R B C) (q+1)) :
    cup goodr h f g ∈ Bd (Ch (Sing R X) (Small.small R {A,B,C})) (n+1) := by
  obtain ⟨b,rfl⟩ := hg
  cases q with
  | zero =>
    rw [low_join b,map_zero]
    convert Submodule.zero_mem _
    exact cc_ext fun σ => by simp [ev_cup]
  | succ q =>
    obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨p+q,by omega⟩
    refine ⟨(-1 : R)^p • cup goodr (by omega) f b,?_⟩
    rw [map_smul,leibniz goodr (by omega) (by omega) h,hf]
    refine cc_ext fun σ => ?_
    simp only [ev_smul,ev_add,ev_cup,ev_zero,zero_mul,zero_add,← mul_assoc,← pow_add]
    rw [Even.neg_one_pow ⟨p,rfl⟩,one_mul]

/-- `(x ∪ y) ∪ z = x ∪ (y ∪ z)` for relative classes. -/
theorem prod_assoc (hA : IsOpen A) (hB : IsOpen B) (hC : IsOpen C) (h₁ : IsOpen D₁) (h₂ : IsOpen D₂)
    (e₁ : D₁ = A ∪ B) (e₂ : D₂ = B ∪ C) (e₃ : D = D₁ ∪ C) (e₄ : D = A ∪ D₂)
    (a₁ : p + q = m) (a₂ : m + r = n) (a₃ : q + r = l) (a₄ : p + l = n)
    (x : HC R X A p) (y : HC R X B q) (z : HC R X C r) :
    prod h₁ hC e₃ a₂ (prod hA hB e₁ a₁ x y) z = prod hA h₂ e₄ a₄ x (prod hB hC e₂ a₃ y z) := by
  have i : Into (Hom.id (Sing R X)) (Small.small R {A,B,C}) (within R D) := into_fam fun k σ hσ t => by
    rw [e₃,e₁]
    exact ((mem3 σ).mp hσ).elim (fun h => .inl (.inl (h t))) fun h => h.elim (fun h => .inl (.inr (h t))) fun h => .inr (h t)
  refine (cover_bij {A,B,C} (by rintro U (rfl|rfl|rfl) <;> assumption) (by
    rw [e₃,e₁]; ext x; simp [or_assoc]) i (n+1)).1 ?_
  have i₁ : Into (Hom.id (Sing R X)) (Small.small R {A,B,C}) (Small.small R {D₁,C}) := into_fam fun k σ hσ =>
    (small_mem σ).mpr (((mem3 σ).mp hσ).elim (fun h => .inl fun t => by rw [e₁]; exact .inl (h t))
      fun h => h.elim (fun h => .inl fun t => by rw [e₁]; exact .inr (h t)) .inr)
  have i₂ : Into (Hom.id (Sing R X)) (Small.small R {A,B,C}) (Small.small R {A,D₂}) := into_fam fun k σ hσ =>
    (small_mem σ).mpr (((mem3 σ).mp hσ).elim .inl
      fun h => .inr (h.elim (fun h t => by rw [e₂]; exact .inl (h t)) fun h t => by rw [e₂]; exact .inr (h t)))
  generalize hu : prod hA hB e₁ a₁ x y = u
  generalize hv : prod hB hC e₂ a₃ y z = v
  generalize hs : prod h₁ hC e₃ a₂ u z = s
  generalize ht : prod hA h₂ e₄ a₄ x v = t
  rw [prod_iff] at hu hv hs ht
  obtain ⟨f,hf,rfl⟩ := Cochains.rep x
  obtain ⟨g,hg,rfl⟩ := Cochains.rep y
  obtain ⟨h,hh,rfl⟩ := Cochains.rep z
  obtain ⟨u,hu',rfl⟩ := Cochains.rep u
  obtain ⟨v,hv',rfl⟩ := Cochains.rep v
  obtain ⟨s,hs',rfl⟩ := Cochains.rep s
  obtain ⟨t,ht',rfl⟩ := Cochains.rep t
  rw [hm_cl,cupJ_cl] at hu hv hs ht
  have hu := (cl_eq _ _).mp hu
  have hv := (cl_eq _ _).mp hv
  have hs := congrArg (hm (chmap (Hom.id _) i₁) (n+1)) hs
  have ht := congrArg (hm (chmap (Hom.id _) i₂) (n+1)) ht
  rw [hm_cl,hm_cl] at hs ht
  have c₁ := (cl_eq (cup_coc (goodl (C := C)) a₂ (hm_coc (chmap (Hom.id _) (into_join e₁)) hu') hh)
    (cup_coc (goodl (C := C)) a₂ (cup_coc good a₁ hf hg) hh)).mpr (by
      have := Bd_l (C := C) a₂ hu hh
      rwa [cup_sub_left] at this)
  have c₂ := (cl_eq (cup_coc (goodr (A := A)) a₄ hf (hm_coc (chmap (Hom.id _) (into_join e₂)) hv'))
    (cup_coc (goodr (A := A)) a₄ hf (cup_coc good a₃ hg hh))).mpr (by
      have := Bd_r (A := A) a₄ hf hv
      rwa [cup_sub_right] at this)
  rw [hm_cl,hm_cl]
  refine (cl_ev _ _ fun σ => ?_).trans (hs.trans (.trans (cl_ev _ _ fun σ => ?_) (c₁.trans (.trans (cl_ev _ _ fun σ => ?_)
    (c₂.symm.trans (.trans (cl_ev _ _ fun σ => ?_) (ht.symm.trans (cl_ev _ _ fun σ => ?_))))))))
  · rw [ev_id,ev_id,ev_id]
  · rw [ev_id,ev_cup,ev_cup,ev_id]
  · simp only [ev_cup,Cup.sub_sub,mul_assoc]
    have e₁ : fst a₂ ∘ fst a₁ = fst a₄ := rfl
    have e₂ : fst a₂ ∘ lst a₁ = lst a₄ ∘ fst a₃ := rfl
    have e₃ : lst a₂ = lst a₄ ∘ lst a₃ := funext fun i => Fin.ext (by
      simp only [comp_apply,lst]; omega)
    rw [e₁,e₂,e₃]
  · rw [ev_id,ev_cup,ev_cup,ev_id]
  · rw [ev_id,ev_id,ev_id]
end assoc
end Arche.Lessons.CharacteristicClasses.Cross
