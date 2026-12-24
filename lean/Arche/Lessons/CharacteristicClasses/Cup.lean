import Arche.Lessons.CharacteristicClasses.Relative

/-! The product of cochains and of classes (top.singular.cohomology.proof, Steps 3 and 4). -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Cup
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.Singular.Small (within_mono within_small incl)
universe u v w

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]

/-! ### Simplices with corners among the corners of a simplex -/
/-- The simplex `[e_{a 0}, e_{a 1}, …]`. -/
def vert {k l : ℕ} (a : Fin k → Fin l) : C(Δ k,Δ l) := aff (convex_splx l) (corner ∘ a)
lemma vert_comp {j k l : ℕ} (a : Fin k → Fin l) (b : Fin j → Fin k) :
    (vert a).comp (vert b) = vert (a ∘ b) := by
  rw [vert,vert,aff_aff]
  simp only [comp_apply,aff_corner]
  rfl
lemma vert_id {k : ℕ} : vert (id : Fin k → Fin k) = ContinuousMap.id _ := aff_id k
lemma face_vert {k : ℕ} (i : Fin (k+1)) : face i = vert i.succAbove := rfl
/-- `σ ∘ [e_{a 0}, …]`. -/
abbrev sub {k l : ℕ} (σ : C(Δ l,X)) (a : Fin k → Fin l) : C(Δ k,X) := σ.comp (vert a)
lemma sub_sub {j k l : ℕ} (σ : C(Δ l,X)) (a : Fin k → Fin l) (b : Fin j → Fin k) :
    sub (sub σ a) b = sub σ (a ∘ b) := by rw [sub,sub,ContinuousMap.comp_assoc,vert_comp]

/-- The first `p+1` corners `e_0, …, e_p`. -/
def fst {p q n : ℕ} (h : p + q = n) (i : Fin (p+1)) : Fin (n+1) := ⟨i,by omega⟩
/-- The last `q+1` corners `e_p, …, e_{p+q}`. -/
def lst {p q n : ℕ} (h : p + q = n) (i : Fin (q+1)) : Fin (n+1) := ⟨p+i,by omega⟩

variable {P Q S : Sub (Sing R X)} {p q n : ℕ}

/-- `(f ∪ g)(σ) = f(σ[e_0,…,e_p]) g(σ[e_p,…,e_{p+q}])`. -/
def cupf (h : p + q = n) (f : (Ch (Sing R X) P).M (p+1)) (g : (Ch (Sing R X) Q).M (q+1))
    (σ : C(Δ (n+1),X)) : R := ev f (sub σ (fst h)) * ev g (sub σ (lst h))

/-- The product takes values in the cochains that vanish on `S`. -/
def Good (P Q S : Sub (Sing R X)) : Prop := ∀ {p q n : ℕ} (h : p + q = n)
  (f : (Ch (Sing R X) P).M (p+1)) (g : (Ch (Sing R X) Q).M (q+1)),
  ∀ x ∈ S.S (n+1), Finsupp.linearCombination R (cupf h f g) x = 0

def cup (G : Good P Q S) (h : p + q = n) (f : (Ch (Sing R X) P).M (p+1))
    (g : (Ch (Sing R X) Q).M (q+1)) : (Ch (Sing R X) S).M (n+1) :=
  mk (C := Sing R X) (Finsupp.linearCombination R (cupf h f g)) (G h f g)
lemma ev_cup (G : Good P Q S) (h : p + q = n) (f : (Ch (Sing R X) P).M (p+1))
    (g : (Ch (Sing R X) Q).M (q+1)) (σ) :
    ev (cup G h f g) σ = ev f (sub σ (fst h)) * ev g (sub σ (lst h)) :=
  (Finsupp.linearCombination_single R (1:R) σ (v := cupf h f g)).trans (one_smul _ _)

section rules
variable (G : Good P Q S) (h : p + q = n)
lemma cup_add_left (f f' : (Ch (Sing R X) P).M (p+1)) (g) :
    cup G h (f + f') g = cup G h f g + cup G h f' g := cc_ext fun σ => by
  simp only [ev_cup,ev_add,add_mul]
lemma cup_add_right (f) (g g' : (Ch (Sing R X) Q).M (q+1)) :
    cup G h f (g + g') = cup G h f g + cup G h f g' := cc_ext fun σ => by
  simp only [ev_cup,ev_add,mul_add]
lemma cup_smul_left (r : R) (f : (Ch (Sing R X) P).M (p+1)) (g) :
    cup G h (r • f) g = r • cup G h f g := cc_ext fun σ => by
  simp only [ev_cup,ev_smul,mul_assoc]
lemma cup_smul_right (r : R) (f) (g : (Ch (Sing R X) Q).M (q+1)) :
    cup G h f (r • g) = r • cup G h f g := cc_ext fun σ => by
  simp only [ev_cup,ev_smul,mul_left_comm]

/-- Leaving out the corner with the number `i`. -/
def skip (i m : ℕ) : ℕ := if m < i then m else m+1

/-- The terms with the number `p+1` in the first sum and `p` in the second one cancel. -/
lemma alternating (p q : ℕ) (F E : ℕ → R) (a b : R) (hE : ∀ i, i ≤ p → E i = b)
    (hF : ∀ i, p+1 ≤ i → F i = a) : ∑ i ∈ Finset.range (p+q+2), (-1 : R)^i * (F i * E i) =
      (∑ i ∈ Finset.range (p+2), (-1 : R)^i * F i) * b +
        a * ∑ i ∈ Finset.range (q+2), (-1 : R)^(p+i) * E (p+i) := by
  rw [show p + q + 2 = (p+1) + (q+1) by omega,Finset.sum_range_add,Finset.sum_range_succ _ (p+1),
    Finset.sum_range_succ' _ (q+1),add_mul,mul_add,Finset.sum_mul,Finset.mul_sum]
  have e₁ : ∑ i ∈ Finset.range (p+1), (-1 : R)^i * (F i * E i) =
      ∑ i ∈ Finset.range (p+1), (-1 : R)^i * F i * b :=
    Finset.sum_congr rfl fun i hi => by
      rw [hE i (by have := Finset.mem_range.mp hi; omega),mul_assoc]
  have e₂ : ∑ i ∈ Finset.range (q+1), (-1 : R)^(p+1+i) * (F (p+1+i) * E (p+1+i)) =
      ∑ i ∈ Finset.range (q+1), a * ((-1 : R)^(p+(i+1)) * E (p+(i+1))) :=
    Finset.sum_congr rfl fun i _ => by
      rw [hF _ (by omega),show p+1+i = p+(i+1) by omega]; ring
  rw [e₁,e₂,hF (p+1) le_rfl,add_zero,hE p le_rfl,pow_succ]
  ring

/-- `δ(f ∪ g) = δf ∪ g + (-1)^p f ∪ δg`. -/
theorem leibniz (h₁ : (p+1) + q = n+1) (h₂ : p + (q+1) = n+1) (f : (Ch (Sing R X) P).M (p+1))
    (g : (Ch (Sing R X) Q).M (q+1)) :
    (Ch (Sing R X) S).δ (n+1) (cup G h f g) = cup G h₁ ((Ch (Sing R X) P).δ _ f) g +
      (-1 : R)^p • cup G h₂ f ((Ch (Sing R X) Q).δ _ g) := by
  refine cc_ext fun σ => ?_
  -- the values with one corner left out, for all `i`
  let F (i : ℕ) : R := ev f (sub σ fun j : Fin (p+1) => ⟨skip i j,by unfold skip; split_ifs <;> omega⟩)
  let E (i : ℕ) : R := ev g (sub σ fun j : Fin (q+1) => ⟨skip i (p+j),by unfold skip; split_ifs <;> omega⟩)
  have hE (i) (hi : i ≤ p) : E i = ev g (sub σ (lst h₁)) := by
    refine congrArg (fun a => ev g (sub σ a)) (funext fun j => Fin.ext ?_)
    simp only [skip,lst]; rw [ite_eq_right (by omega)]; omega
  have hF (i) (hi : p+1 ≤ i) : F i = ev f (sub σ (fst h₂)) := by
    refine congrArg (fun a => ev f (sub σ a)) (funext fun j => Fin.ext ?_)
    simp only [skip,fst]; rw [ite_eq_left (by omega)]
  have l : ev ((Ch (Sing R X) S).δ (n+1) (cup G h f g)) σ =
      ∑ i ∈ Finset.range (n+2), (-1 : R)^i * (F i * E i) := by
    rw [ev_δ,← Fin.sum_univ_eq_sum_range (fun i => (-1 : R)^i * (F i * E i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ev_cup,face_vert,← sub,sub_sub,sub_sub]
    congr 3
    · refine congrArg (sub σ) (funext fun j => Fin.ext ?_)
      simp only [comp_apply,Homotopy.sav,skip,fst]
    · refine congrArg (sub σ) (funext fun j => Fin.ext ?_)
      simp only [comp_apply,Homotopy.sav,skip,lst]
  have a : ev ((Ch (Sing R X) P).δ (p+1) f) (sub σ (fst h₁)) =
      ∑ i ∈ Finset.range (p+2), (-1 : R)^i * F i := by
    rw [ev_δ,← Fin.sum_univ_eq_sum_range (fun i => (-1 : R)^i * F i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [face_vert,← sub,sub_sub]
    congr 2
    refine congrArg (sub σ) (funext fun j => Fin.ext ?_)
    simp only [comp_apply,Homotopy.sav,skip,fst]
  have b : (-1 : R)^p * ev ((Ch (Sing R X) Q).δ (q+1) g) (sub σ (lst h₂)) =
      ∑ i ∈ Finset.range (q+2), (-1 : R)^(p+i) * E (p+i) := by
    rw [ev_δ,← Fin.sum_univ_eq_sum_range (fun i => (-1 : R)^(p+i) * E (p+i)),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [face_vert,← sub,sub_sub,pow_add,mul_assoc]
    congr 3
    refine congrArg (sub σ) (funext fun j => Fin.ext ?_)
    simp only [comp_apply,Homotopy.sav,skip,lst]
    split_ifs <;> omega
  rw [ev_add,ev_smul,ev_cup,ev_cup,l,a,mul_left_comm,b]
  exact (congrArg (fun m => ∑ i ∈ Finset.range (m+2), (-1 : R)^i * (F i * E i)) h.symm).trans
    (alternating p q F E _ _ hE hF)

/-- The product of cocycles is a cocycle. -/
lemma cup_coc {f : (Ch (Sing R X) P).M (p+1)} {g : (Ch (Sing R X) Q).M (q+1)}
    (hf : (Ch (Sing R X) P).δ _ f = 0) (hg : (Ch (Sing R X) Q).δ _ g = 0) :
    (Ch (Sing R X) S).δ _ (cup G h f g) = 0 := by
  rw [leibniz G h (by omega) (by omega),hf,hg]
  exact cc_ext fun σ => by simp [ev_cup]
end rules

/-! ### The product of classes with values in the cochains that vanish on `P` and on `Q` -/
variable {A B D : Set X}
/-- Cochains that vanish on the simplices in `A` and on those in `B`. -/
abbrev Join (R : Type v) [CommRing R] (A B : Set X) : Co.{max u v} R :=
  Ch (Sing R X) (Small.small R {A,B})
/-- If `f` is `0` on `A` and `g` is `0` on `B`, then `f ∪ g` is `0` on both. -/
lemma good : Good (within R A) (within R B) (Small.small R {A,B}) := fun h f g =>
  fam_van fun σ hσ => by
    rw [Finsupp.linearCombination_single,one_smul]
    rcases (small_mem σ).mp hσ with hσ|hσ
    · rw [cupf,ev_in f fun t => hσ _,zero_mul]
    · rw [cupf,ev_in g fun t => hσ _,mul_zero]

lemma Bd_left (h : p + q = n) {f : (CC R X A).M (p+1)} {g : (CC R X B).M (q+1)}
    (hf : f ∈ Bd (CC R X A) (p+1)) (hg : (CC R X B).δ _ g = 0) :
    cup good h f g ∈ Bd (Join R A B) (n+1) := by
  obtain ⟨a,rfl⟩ := hf
  cases p with
  | zero =>
    rw [low_zero a,map_zero]
    convert Submodule.zero_mem _
    exact cc_ext fun σ => by simp [ev_cup]
  | succ p =>
    obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨p+q,by omega⟩
    refine ⟨cup good (by omega) a g,?_⟩
    rw [leibniz good (by omega) h (by omega),hg]
    exact cc_ext fun σ => by simp [ev_cup]
lemma Bd_right (h : p + q = n) {f : (CC R X A).M (p+1)} {g : (CC R X B).M (q+1)}
    (hf : (CC R X A).δ _ f = 0) (hg : g ∈ Bd (CC R X B) (q+1)) :
    cup good h f g ∈ Bd (Join R A B) (n+1) := by
  obtain ⟨b,rfl⟩ := hg
  cases q with
  | zero =>
    rw [low_zero b,map_zero]
    convert Submodule.zero_mem _
    exact cc_ext fun σ => by simp [ev_cup]
  | succ q =>
    obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨p+q,by omega⟩
    refine ⟨(-1 : R)^p • cup good (by omega) f b,?_⟩
    rw [map_smul,leibniz good (by omega) (by omega) h,hf]
    refine cc_ext fun σ => ?_
    simp only [ev_smul,ev_add,ev_cup,ev_zero,zero_mul,zero_add,← mul_assoc,← pow_add]
    rw [Even.neg_one_pow ⟨p,rfl⟩,one_mul]

/-- The product of cocycles, as a bilinear map to classes. -/
def cupZ (h : p + q = n) : LinearMap.ker ((CC R X A).δ (p+1)) →ₗ[R]
    LinearMap.ker ((CC R X B).δ (q+1)) →ₗ[R] HH (Join (X := X) R A B) (n+1) :=
  LinearMap.mk₂ R (fun f g => cl (cup_coc good h f.2 g.2))
    (fun f f' g => (cl_congr _ _ (cup_add_left good h f.1 f'.1 g.1)).trans (cl_add _ _).symm)
    (fun r f g => (cl_congr _ _ (cup_smul_left good h r f.1 g.1)).trans (cl_smul _ _).symm)
    (fun f g g' => (cl_congr _ _ (cup_add_right good h f.1 g.1 g'.1)).trans (cl_add _ _).symm)
    (fun r f g => (cl_congr _ _ (cup_smul_right good h r f.1 g.1)).trans (cl_smul _ _).symm)
/-- The product of a class and a cocycle. -/
def cupL (h : p + q = n) : HC R X A p →ₗ[R] LinearMap.ker ((CC R X B).δ (q+1)) →ₗ[R]
    HH (Join (X := X) R A B) (n+1) :=
  Submodule.liftQ _ (cupZ h) fun _ hf => LinearMap.ext fun g => (cl_zero _).mpr (Bd_left h hf g.2)
/-- The product of classes, with values in the cohomology of `Join`. -/
def cupJ (h : p + q = n) : HC R X A p →ₗ[R] HC R X B q →ₗ[R] HH (Join (X := X) R A B) (n+1) :=
  (Submodule.liftQ _ (cupL h).flip fun g hg => LinearMap.ext fun x => by
    obtain ⟨f,hf,rfl⟩ := Cochains.rep x
    exact (cl_zero _).mpr (Bd_right h hf hg)).flip
lemma cupJ_cl (h : p + q = n) {f : (CC R X A).M (p+1)} {g : (CC R X B).M (q+1)}
    (hf : (CC R X A).δ _ f = 0) (hg : (CC R X B).δ _ g = 0) :
    cupJ h (cl hf) (cl hg) = cl (cup_coc good h hf hg) := rfl

lemma cl_ev {Q : Sub (Sing R X)} {k} {f g : (Ch (Sing R X) Q).M k} (hf : (Ch (Sing R X) Q).δ k f = 0)
    (hg : (Ch (Sing R X) Q).δ k g = 0) (e : ∀ σ, ev f σ = ev g σ) : cl hf = cl hg :=
  cl_congr _ _ (cc_ext e)

/-! ### The product `H^p(X,A) × H^q(X,B) → H^{p+q}(X, A ∪ B)` for open sets -/
lemma into_fam {T T' : ∀ k, Set C(Δ k,X)} {h h'} (l : ∀ k, T k ⊆ T' k) :
    Into (Hom.id (Sing R X)) (fam R T h) (fam R T' h') := fun k _ hx => Finsupp.supported_mono (l k) hx
lemma into_push {T : ∀ k, Set C(Δ k,X)} {T' : ∀ k, Set C(Δ k,Y)} {h h'} (φ : C(X,Y))
    (l : ∀ k, ∀ σ ∈ T k, φ.comp σ ∈ T' k) : Into (push R φ) (fam R T h) (fam R T' h') := fun k =>
  supported_into (f := psh R φ k) fun σ hσ => by
    rw [psh_single]; exact Finsupp.single_mem_supported R _ (l k σ hσ)
lemma into_join (hD : D = A ∪ B) : Into (Hom.id (Sing R X)) (Small.small R {A,B}) (within R D) :=
  into_fam fun k σ hσ t => by
    rw [hD]; exact ((small_mem σ).mp hσ).imp (fun h => h t) fun h => h t

/-- For open sets the cochains that vanish on `A` and on `B` have the cohomology of `(X, A ∪ B)`. -/
theorem join_bij (hA : IsOpen A) (hB : IsOpen B) (hD : D = A ∪ B) (k : ℕ) :
    Bijective (hm (chmap (R := R) (Hom.id _) (into_join hD)) k) := by
  have cover : ∀ x : D, ∃ U ∈ ({val D ⁻¹' A,val D ⁻¹' B} : Set (Set D)), x ∈ interior U :=
    fun x => cover_two (hA.preimage (val D).continuous) (hB.preimage (val D).continuous) (by
      subst hD; exact Set.eq_univ_of_forall fun x => x.2) x
  have s := short_restrict (R := R) (S := D) (P := fun _ => {σ | ∀ t, σ t ∈ D})
    (Q := fun k => {σ | k = 0 ∨ ∃ U ∈ ({A,B} : Set (Set X)), ∀ t, σ t ∈ U})
    (T := fun k => {σ | k = 0 ∨ ∃ U ∈ ({val D ⁻¹' A,val D ⁻¹' B} : Set (Set D)), ∀ t, σ t ∈ U})
    (hP := fun _ _ h i t => h (face i t))
    (hQ := fun k σ h i => (small_mem _).mpr (((small_mem _).mp h).imp
      (fun h t => h (face i t)) fun h t => h (face i t)))
    (hT := fun k σ h i => (small_mem _).mpr (((small_mem _).mp h).imp
      (fun h t => h (face i t)) fun h t => h (face i t)))
    (fun k σ => ⟨.inr,fun g => g.elim (fun g t => by
      rw [hD]; exact ((small_mem σ).mp g).imp (fun h => h t) fun h => h t) id⟩)
    (fun k τ => (small_mem τ).trans (small_mem ((val D).comp τ)).symm) (into_join hD)
    (into_push _ fun k σ hσ => (small_mem ((val D).comp σ)).mpr ((small_mem σ).mp hσ))
  exact s.bij_left (small_acyclic cover) k

/-- The product of classes. -/
def prod (hA : IsOpen A) (hB : IsOpen B) (hD : D = A ∪ B) (h : p + q = n) :
    HC R X A p →ₗ[R] HC R X B q →ₗ[R] HC R X D n :=
  (cupJ h).compr₂ (LinearEquiv.ofBijective _ (join_bij hA hB hD (n+1))).symm.toLinearMap

variable (hA : IsOpen A) (hB : IsOpen B) (hD : D = A ∪ B) (h : p + q = n)
/-- The product is determined by its image in the cohomology of `Join`. -/
lemma prod_iff (x : HC R X A p) (y : HC R X B q) (z : HC R X D n) :
    prod hA hB hD h x y = z ↔ hm (chmap (Hom.id _) (into_join hD)) (n+1) z = cupJ h x y :=
  (LinearEquiv.symm_apply_eq _).trans eq_comm
/-- If a cocycle `w` on `(X, A ∪ B)` has the values of `f ∪ g`, then its class is the product. -/
lemma prod_cl {f : (CC R X A).M (p+1)} {g : (CC R X B).M (q+1)} {w : (CC R X D).M (n+1)}
    (hf : (CC R X A).δ _ f = 0) (hg : (CC R X B).δ _ g = 0) (hw : (CC R X D).δ _ w = 0)
    (e : ∀ σ, ev w σ = ev f (sub σ (fst h)) * ev g (sub σ (lst h))) :
    prod hA hB hD h (cl hf) (cl hg) = cl hw := by
  rw [prod_iff,hm_cl,cupJ_cl]
  exact cl_ev _ _ fun σ => (ev_id _ w σ).trans ((e σ).trans (ev_cup good h f g σ).symm)
/-- `φ^*(x ∪ y) = φ^*x ∪ φ^*y`. -/
lemma prod_natural {A' B' D' : Set Y} (hA' : IsOpen A') (hB' : IsOpen B') (hD' : D' = A' ∪ B')
    (φ : C(X,Y)) (a : Set.MapsTo φ A A') (b : Set.MapsTo φ B B') (d : Set.MapsTo φ D D') (x y) :
    pull R φ d n (prod hA' hB' hD' h x y) = prod hA hB hD h (pull R φ a p x) (pull R φ b q y) := by
  symm
  rw [prod_iff]
  generalize hz : prod hA' hB' hD' h x y = z
  rw [prod_iff] at hz
  obtain ⟨f,hf,rfl⟩ := Cochains.rep x
  obtain ⟨g,hg,rfl⟩ := Cochains.rep y
  obtain ⟨w,hw,rfl⟩ := Cochains.rep z
  have m : Into (push R φ) (Small.small R {A,B}) (Small.small R {A',B'}) :=
    into_push φ fun k σ hσ => (small_mem (φ.comp σ)).mpr (((small_mem σ).mp hσ).imp
        (fun h t => a (h t)) fun h t => b (h t))
  refine Eq.trans ?_ ((congrArg (hm (chmap (push R φ) m) (n+1)) hz).trans ?_)
  · rw [hm_cl,hm_cl,hm_cl,hm_cl]
    exact cl_ev _ _ fun σ => by rw [ev_id,ev_push,ev_push,ev_id]
  · rw [hm_cl,hm_cl,cupJ_cl,cupJ_cl,hm_cl]
    exact cl_ev _ _ fun σ => by rw [ev_push,ev_cup,ev_cup,ev_push,ev_push]; rfl

/-! ### Step 4: the reversal of the corners -/
/-- `ε = (-1)^{n(n+1)/2}` for a simplex with `k = n+1` corners. -/
def sg (R : Type v) [CommRing R] (k : ℕ) : R := (-1)^(k*(k-1)/2)
lemma sg_succ (k : ℕ) : sg R (k+1) * (-1)^k = sg R k := by
  rw [sg,sg,Nat.triangle_succ,pow_add,mul_assoc,← pow_add _ k k,Even.neg_one_pow ⟨k,rfl⟩,mul_one]
lemma sg_mul (p q : ℕ) : sg R (p+1) * sg R (q+1) * sg R (p+q+1) = (-1)^(p*q) := by
  induction q with
  | zero =>
    have : sg R 1 = 1 := by simp [sg]
    rw [this,mul_one,sg,← pow_add,mul_zero,pow_zero]
    exact Even.neg_one_pow ⟨_,rfl⟩
  | succ q ih =>
    have h₁ := sg_succ (R := R) (q+1)
    have h₂ := sg_succ (R := R) (p+q+1)
    have s (k : ℕ) : ((-1 : R)^k) * (-1)^k = 1 := by rw [← pow_add]; exact Even.neg_one_pow ⟨k,rfl⟩
    have h₁' : sg R (q+1+1) = sg R (q+1) * (-1)^(q+1) := by rw [← h₁,mul_assoc,s,mul_one]
    have h₂' : sg R (p+(q+1)+1) = sg R (p+q+1) * (-1)^(p+q+1) := by
      rw [← h₂,mul_assoc,s,mul_one]; rfl
    have e : (-1 : R)^(p+q+1) = (-1)^p * (-1)^(q+1) := by rw [← pow_add,add_assoc]
    rw [h₁',h₂',Nat.mul_succ,pow_add _ (p*q) p,← ih,e]
    linear_combination (sg R (p+1) * sg R (q+1) * sg R (p+q+1) * (-1)^p) * s (q+1)

variable (R) in
/-- `ρ σ = ε σ ∘ [e_n, …, e_0]`. -/
def rev (X : Type u) [TopologicalSpace X] (k : ℕ) : (C(Δ k,X) →₀ R) →ₗ[R] (C(Δ k,X) →₀ R) :=
  Finsupp.linearCombination R fun σ => sg R k • Finsupp.single (sub σ Fin.rev) 1
@[simp] lemma rev_single {k : ℕ} (σ : C(Δ k,X)) :
    rev R X k (Finsupp.single σ 1) = sg R k • Finsupp.single (sub σ Fin.rev) 1 := by simp [rev]
lemma rev_psh (φ : C(X,Y)) (k : ℕ) (x) : rev R Y k (psh R φ k x) = psh R φ k (rev R X k x) := by
  refine hom_ext (f := rev R Y k ∘ₗ psh R φ k) (g := psh R φ k ∘ₗ rev R X k) (fun σ => ?_) x
  simp only [LinearMap.comp_apply,psh_single,rev_single,map_smul,ContinuousMap.comp_assoc]
/-- `∂ρ = ρ∂`. -/
lemma rev_bd (k : ℕ) (x) : bd R X k (rev R X (k+1) x) = rev R X k (bd R X k x) := by
  refine hom_ext (f := bd R X k ∘ₗ rev R X (k+1)) (g := rev R X k ∘ₗ bd R X k) (fun σ => ?_) x
  simp only [LinearMap.comp_apply,rev_single,bd_single,map_smul,map_sum]
  rw [Finset.smul_sum,← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (sub σ Fin.rev).comp (face (Fin.revPerm i)) = sub (σ.comp (face i)) Fin.rev := by
    rw [face_vert,face_vert,← sub,← sub,sub_sub,sub_sub]
    refine congrArg (sub σ) (funext fun j => ?_)
    simp [Fin.revPerm_apply,Fin.succAbove_rev_left]
  rw [e,smul_smul,smul_smul]
  congr 1
  rw [← sg_succ k,Fin.revPerm_apply,Fin.val_rev]
  have : (-1 : R)^k = (-1)^(k+1-(i+1)) * (-1)^(i:ℕ) := by rw [← pow_add]; congr 1; omega
  have s : ((-1 : R)^(i:ℕ)) * (-1)^(i:ℕ) = 1 := by rw [← pow_add]; exact Even.neg_one_pow ⟨i,rfl⟩
  rw [this]
  linear_combination (-(sg R (k+1) * (-1)^(k+1-(i+1)))) * s

/-- The operator given by a chain `c` in `Δ^n`: `D σ = σ_# c`. -/
def op (X : Type u) [TopologicalSpace X] {k : ℕ} (c : C(Δ (k+1),Δ k) →₀ R) :
    (C(Δ k,X) →₀ R) →ₗ[R] (C(Δ (k+1),X) →₀ R) :=
  Finsupp.linearCombination R fun σ => psh R σ (k+1) c
@[simp] lemma op_single {k : ℕ} (c : C(Δ (k+1),Δ k) →₀ R) (σ : C(Δ k,X)) :
    op X c (Finsupp.single σ 1) = psh R σ (k+1) c := by simp [op]
lemma op_psh {k : ℕ} (c : C(Δ (k+1),Δ k) →₀ R) (φ : C(X,Y)) (x) :
    op Y c (psh R φ k x) = psh R φ (k+1) (op X c x) := by
  refine hom_ext (f := op Y c ∘ₗ psh R φ k) (g := psh R φ (k+1) ∘ₗ op X c) (fun σ => ?_) x
  simp only [LinearMap.comp_apply,psh_single,op_single]
  exact (push_comp (R := R) φ σ (k+1) c).symm

lemma rev_zero (x) : rev R X 0 x = x := by
  refine hom_ext (f := rev R X 0) (g := LinearMap.id) (fun σ => ?_) x
  rw [rev_single,show sub σ Fin.rev = σ from ContinuousMap.ext fun t => isEmptyElim t]
  simp [sg]
lemma op_zero {k : ℕ} (x) : op X (0 : C(Δ (k+1),Δ k) →₀ R) x = 0 := by
  refine hom_ext (f := op X (0 : C(Δ (k+1),Δ k) →₀ R)) (g := 0) (fun σ => ?_) x
  rw [op_single,map_zero,LinearMap.zero_apply]

variable (R) in
/-- The simplex `id` of `Δ`. -/
def one (k : ℕ) : C(Δ k,Δ k) →₀ R := Finsupp.single (ContinuousMap.id _) 1
lemma single_one {k : ℕ} (σ : C(Δ k,X)) : (Finsupp.single σ 1 : C(Δ k,X) →₀ R) = psh R σ k (one R k) := by
  rw [one,psh_single,ContinuousMap.comp_id]

/-- If the relation `∂D + D∂ = ρ - 1` holds for the simplex `id`, then it holds in every space. -/
lemma op_rel {k : ℕ} (c : C(Δ (k+1),Δ k) →₀ R) (c' : C(Δ (k+2),Δ (k+1)) →₀ R)
    (h : bd R _ (k+1) c' = rev R _ (k+1) (one R _) - one R _ - op _ c (bd R _ k (one R _))) (x) :
    bd R X (k+1) (op X c' x) + op X c (bd R X k x) = rev R X (k+1) x - x := by
  refine hom_ext (f := bd R X (k+1) ∘ₗ op X c' + op X c ∘ₗ bd R X k)
    (g := rev R X (k+1) - LinearMap.id) (fun σ => ?_) x
  change bd R X (k+1) (op X c' (Finsupp.single σ 1)) + op X c (bd R X k (Finsupp.single σ 1)) =
    rev R X (k+1) (Finsupp.single σ 1) - Finsupp.single σ 1
  rw [op_single,psh_bd,h,single_one,psh_bd,op_psh,rev_psh,map_sub,map_sub,sub_add_cancel]

/-- What the next step of the construction needs. -/
def Next (k : ℕ) (c : C(Δ (k+1),Δ k) →₀ R) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (x),
  bd R Y k (op Y c (bd R Y k x)) = rev R Y k (bd R Y k x) - bd R Y k x

/-- `(ρ - 1 - D∂)(id)` is a cycle in the convex set `Δ`, so it is a boundary. -/
lemma fill {k : ℕ} (c : C(Δ (k+1),Δ k) →₀ R) (h : Next k c) : ∃ c' : C(Δ (k+2),Δ (k+1)) →₀ R,
    bd R _ (k+1) c' = rev R _ (k+1) (one R _) - one R _ - op _ c (bd R _ k (one R _)) := by
  have := Homotopy.partC (R := R) (X := Δ (k+1)) (corner 0)
    (Homotopy.convex_contract (convex_splx (k+1)) _) (k+1)
  have cyc : bd R _ k (rev R _ (k+1) (one R (k+1)) - one R _ - op _ c (bd R _ k (one R _))) = 0 := by
    rw [map_sub,map_sub,rev_bd,h,sub_self]
  have hz : rev R _ (k+1) (one R _) - one R _ - op _ c (bd R _ k (one R _)) ∈
      Z (all (Sing R (Δ (k+1)))) (none _) (k+1) := ⟨trivial,(Submodule.mem_bot R).mpr cyc⟩
  obtain ⟨y,_,a,ha,e⟩ := mem_B.mp ((cls_zero hz).mp (Subsingleton.elim _ _))
  rw [(Submodule.mem_bot R).mp ha,add_zero] at e
  exact ⟨y,e⟩

variable (R) in
/-- Step 4: chains `D(id)` that give `∂D + D∂ = ρ - 1` in every space. -/
theorem acyclicModels : ∃ c : ∀ k, C(Δ (k+1),Δ k) →₀ R, c 0 = 0 ∧
    ∀ k, bd R _ (k+1) (c (k+1)) =
      rev R _ (k+1) (one R _) - one R _ - op _ (c k) (bd R _ k (one R _)) := by
  choose nx hnx using fun k (c : {c : C(Δ (k+1),Δ k) →₀ R // Next k c}) => fill c.1 c.2
  have next (k) (c : {c : C(Δ (k+1),Δ k) →₀ R // Next k c}) : Next (k+1) (nx k c) := fun Y _ x => by
    have := op_rel (X := Y) c.1 (nx k c) (hnx k c) (bd R Y (k+1) x)
    rwa [bdd,map_zero,add_zero] at this
  let c (k : ℕ) : {c : C(Δ (k+1),Δ k) →₀ R // Next k c} := Nat.rec ⟨0,fun Y _ x => by
    rw [op_zero,map_zero,rev_zero,sub_self]⟩ (fun k c => ⟨nx k c,next k c⟩) k
  exact ⟨fun k => (c k).1,rfl,fun k => hnx k (c k)⟩

/-- `ρ` as a map of complexes. -/
def revHom (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X] : Hom (Sing R X) (Sing R X) :=
  ⟨rev R X,rev_bd⟩
lemma rev_into {T : ∀ k, Set C(Δ k,X)} {hT} (h : ∀ k, ∀ σ ∈ T k, ∀ l (a : Fin l → Fin k), sub σ a ∈ T l) :
    Into (revHom R X) (fam R T hT) (fam R T hT) := fun k => supported_into (f := rev R X k) fun σ hσ => by
  rw [rev_single]
  exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported R _ (h k σ hσ _ _))

/-- `ρ^*` is the identity on cohomology, for each family of simplices that contains with `σ` all
simplices in the image of `σ`. -/
theorem rev_id {T : ∀ k, Set C(Δ k,X)} {hT}
    (h : ∀ k, ∀ σ ∈ T k, ∀ l (φ : C(Δ l,Δ k)), σ.comp φ ∈ T l) (k : ℕ) (x) :
    hm (chmap (revHom R X) (rev_into (hT := hT) fun k σ hσ l a => h k σ hσ l (vert a))) k x = x := by
  obtain ⟨c,h₀,h₁⟩ := acyclicModels R
  have r₀ (x) : bd R X 0 (op X (c 0) x) = rev R X 0 x - x := by
    rw [h₀,op_zero,map_zero,rev_zero,sub_self]
  have i : Into (Hom.id (Sing R X)) (fam R T hT) (fam R T hT) := fun _ _ h => h
  have := ch_homotopic (Hom.id (Sing R X)) (revHom R X) i
    (rev_into (hT := hT) fun k σ hσ l a => h k σ hσ l (vert a)) (fun k => op X (c k)) r₀
    (fun k => op_rel (c k) (c (k+1)) (h₁ k)) (fun k => supported_into (f := op X (c k)) fun σ hσ => by
      rw [op_single]
      refine supported_into (T := Set.univ) (f := psh R σ (k+1)) (fun τ _ => ?_) _
        (by rw [Finsupp.supported_univ]; trivial)
      rw [psh_single]
      exact Finsupp.single_mem_supported R _ (h k σ hσ _ _)) k
  rw [← this]
  obtain ⟨z,hz,rfl⟩ := Cochains.rep x
  rfl
lemma ev_rev {Q Q' : Sub (Sing R X)} (h : Into (revHom R X) Q Q') {k}
    (f : (Ch (Sing R X) Q').M k) (σ) :
    ev ((chmap (revHom R X) h).f k f) σ = sg R k * ev f (sub σ Fin.rev) :=
  (congrArg (fn f) (rev_single σ)).trans (map_smul (fn f) _ _)

lemma rev_within (A : Set X) (k : ℕ) (i : Into (revHom R X) (within R A) (within R A)) (x) :
    hm (chmap (revHom R X) i) k x = x :=
  rev_id (R := R) (T := fun k => {σ : C(Δ k,X) | ∀ t, σ t ∈ A})
    (hT := fun _ _ h i t => h (face i t)) (fun _ _ hσ _ _ _ => hσ _) k x
lemma rev_small (A B : Set X) (k : ℕ) (i : Into (revHom R X) (Small.small R {A,B}) (Small.small R {A,B}))
    (x) : hm (chmap (revHom R X) i) k x = x :=
  rev_id (R := R) (T := fun k => {σ : C(Δ k,X) | k = 0 ∨ ∃ U ∈ ({A,B} : Set (Set X)), ∀ t, σ t ∈ U})
    (hT := fun k σ h i => (small_mem (σ.comp (face i))).mpr (((small_mem σ).mp h).imp
      (fun h t => h (face i t)) fun h t => h (face i t))) (fun k σ hσ l φ => (small_mem (σ.comp φ)).mpr
        (((small_mem σ).mp hσ).imp (fun h t => h _) fun h t => h _)) k x

/-- Part (b): `y ∪ x = (-1)^{pq} x ∪ y`. -/
theorem prod_comm (h' : q + p = n) (hD' : D = B ∪ A) (x : HC R X A p) (y : HC R X B q) :
    prod hB hA hD' h' y x = (-1 : R)^(p*q) • prod hA hB hD h x y := by
  have iA : Into (revHom R X) (within R A) (within R A) := rev_into fun _ _ h _ _ _ => h _
  have iB : Into (revHom R X) (within R B) (within R B) := rev_into fun _ _ h _ _ _ => h _
  have iJ : Into (revHom R X) (Small.small R {A,B}) (Small.small R {A,B}) :=
    rev_into fun k σ hσ l a => (small_mem (sub σ a)).mpr
      (((small_mem σ).mp hσ).imp (fun h t => h _) fun h t => h _)
  rw [prod_iff]
  generalize hz : prod hA hB hD h x y = z
  rw [prod_iff] at hz
  obtain ⟨f,hf,rfl⟩ := Cochains.rep x
  obtain ⟨g,hg,rfl⟩ := Cochains.rep y
  obtain ⟨w,hw,rfl⟩ := Cochains.rep z
  -- the two orders of `A` and `B`
  have sw : Into (Hom.id (Sing R X)) (Small.small R {B,A}) (Small.small R {A,B}) :=
    into_fam fun k σ hσ => (small_mem σ).mpr ((small_mem σ).mp hσ).symm
  have sw' : Into (Hom.id (Sing R X)) (Small.small R {A,B}) (Small.small R {B,A}) :=
    into_fam fun k σ hσ => (small_mem σ).mpr ((small_mem σ).mp hσ).symm
  have key : cupJ (R := R) h (cl hf) (cl hg) = (-1 : R)^(p*q) •
      hm (chmap (Hom.id _) sw') (n+1) (cupJ h' (cl hg) (cl hf)) := by
    rw [← rev_small A B (n+1) iJ (hm (chmap (Hom.id _) sw') (n+1) (cupJ h' (cl hg) (cl hf)))]
    conv_lhs => rw [← rev_within A (p+1) iA (cl hf),← rev_within B (q+1) iB (cl hg)]
    rw [hm_cl,hm_cl,cupJ_cl,cupJ_cl,hm_cl,hm_cl,cl_smul]
    refine cl_ev _ _ fun σ => ?_
    rw [ev_smul,ev_cup,ev_rev,ev_rev,ev_rev,ev_id,ev_cup,sub_sub,sub_sub,sub_sub,sub_sub]
    have e₁ : fst h ∘ Fin.rev = Fin.rev ∘ lst h' := by
      funext i; apply Fin.ext; simp only [comp_apply,fst,lst,Fin.val_rev]; omega
    have e₂ : lst h ∘ Fin.rev = Fin.rev ∘ fst h' := by
      funext i; apply Fin.ext; simp only [comp_apply,fst,lst,Fin.val_rev]; omega
    rw [e₁,e₂,← sg_mul,h]
    have s : sg R (n+1) * sg R (n+1) = 1 := by
      rw [sg,← pow_add]; exact Even.neg_one_pow ⟨_,rfl⟩
    linear_combination (-(sg R (p+1) * sg R (q+1) * ev f (sub σ (Fin.rev ∘ lst h')) *
      ev g (sub σ (Fin.rev ∘ fst h')))) * s
  have : hm (chmap (Hom.id (Sing R X)) sw) (n+1) (hm (chmap (Hom.id _) sw') (n+1)
      (cupJ h' (cl hg) (cl hf))) = cupJ (R := R) h' (cl hg) (cl hf) := rfl
  have hz' := congrArg (hm (chmap (Hom.id (Sing R X)) sw) (n+1)) (hz.trans key)
  rw [map_smul,this] at hz'
  have two : (-1 : R)^(p*q) • (-1 : R)^(p*q) • cupJ (R := R) h' (cl hg) (cl hf) =
      cupJ h' (cl hg) (cl hf) := by
    rw [smul_smul,← pow_add,Even.neg_one_pow ⟨_,rfl⟩,one_smul]
  rw [← two,← hz',map_smul]
  rfl
end Arche.Lessons.CharacteristicClasses.Cup
