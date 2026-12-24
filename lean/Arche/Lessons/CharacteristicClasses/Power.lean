import Arche.Lessons.CharacteristicClasses.Iterate

/-! The product with `m` relative classes one after the other, the power of a class, and the last
claim of Step 1 of top.bundles.projective-bundle.proof: `y ↦ y ∪ u^{(m)}` is an isomorphism
`H^n(Y) → H^{n+dm}(Y × K^m, Y × (K^m ∖ 0))`. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Power
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative Arche.Lessons.CharacteristicClasses.Cup
open Arche.Lessons.CharacteristicClasses.Cohomology
open Arche.Lessons.CharacteristicClasses.Cross Arche.Lessons.CharacteristicClasses.Iterate

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d n : ℕ}

/-- The product of absolute classes. -/
abbrev ab {p q n : ℕ} (h : p + q = n) : HC R X ∅ p →ₗ[R] HC R X ∅ q →ₗ[R] HC R X ∅ n :=
  prod isOpen_empty isOpen_empty (un ∅) h
abbrev abs' (R : Type) [CommRing R] (A : Set X) (n : ℕ) : HC R X A n →ₗ[R] HC R X ∅ n :=
  pull R (.id X) (Set.mapsTo_empty _ _) n
abbrev pul (φ : C(X,Y)) (n : ℕ) : HC R Y ∅ n →ₗ[R] HC R X ∅ n := pull R φ (Set.mapsTo_empty _ _) n
lemma unit_coc : (CC R X ∅).δ 1 (unit R X) = 0 := cc_ext fun σ => by
  refine (ev_δ _ σ).trans ((Fin.sum_univ_two _).trans ?_)
  rw [unit,ev_coc,ev_coc,ev_zero]; simp
/-- The class `1`. -/
def one (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] : HC R X ∅ 0 := cl (unit_coc (R := R) (X := X))
lemma ab_one (x : HC R X ∅ n) : ab (add_zero n) x (one R X) = x := by
  obtain ⟨f,hf,rfl⟩ := Cochains.rep x
  exact prod_cl _ _ _ _ hf unit_coc hf fun σ => by
    rw [← ev_cup goodL (add_zero n)]; exact congrArg (fun g => ev g σ) (mul_unit _ f).symm
lemma pul_one (φ : C(X,Y)) : pul φ 0 (one R Y) = one R X := by
  refine cl_ev (hm_coc (chmap (push R φ) (push_into φ (Set.mapsTo_empty _ _))) unit_coc) unit_coc fun σ => ?_
  rw [ev_push,unit,unit,ev_coc,ev_coc]
lemma ab_assoc {p q r m l n : ℕ} (a₁ : p + q = m) (a₂ : m + r = n) (a₃ : q + r = l) (a₄ : p + l = n)
    (x : HC R X ∅ p) (y : HC R X ∅ q) (z : HC R X ∅ r) : ab a₂ (ab a₁ x y) z = ab a₄ x (ab a₃ y z) :=
  prod_assoc isOpen_empty isOpen_empty isOpen_empty isOpen_empty isOpen_empty (un ∅) (un ∅) (un ∅) (un ∅) a₁ a₂ a₃ a₄ x y z
/-- `a^j`. -/
def pw (a : HC R X ∅ d) : ∀ j, HC R X ∅ (d*j)
  | 0 => one R X
  | j+1 => ab (Nat.mul_succ d j).symm (pw a j) a
lemma pul_ab {p q n : ℕ} (h : p + q = n) (φ : C(X,Y)) (x : HC R Y ∅ p) (y : HC R Y ∅ q) :
    pul φ n (ab h x y) = ab h (pul φ p x) (pul φ q y) := prod_natural _ _ _ _ _ _ _ φ _ _ _ x y
lemma pul_pw (φ : C(X,Y)) (a : HC R Y ∅ d) : ∀ j, pul φ (d*j) (pw a j) = pw (pul φ d a) j
  | 0 => pul_one φ
  | j+1 => by rw [pw,pul_ab,pul_pw φ a j]; rfl

/-! ### Products with relative classes -/
/-- The union of the sets. -/
def U {m : ℕ} (O : Fin m → Set X) : Set X := {x | ∃ i, x ∈ O i}
lemma U_open {m : ℕ} {O : Fin m → Set X} (hO : ∀ i, IsOpen (O i)) : IsOpen (U O) := by
  have : U O = ⋃ i, O i := by ext; simp [U]
  rw [this]; exact isOpen_iUnion hO
lemma none' {O : Fin 0 → Set X} (φ : X → Y) (A : Set Y) : Set.MapsTo φ (U O) A := fun _ h => h.choose.elim0
lemma U_succ {m : ℕ} (O : Fin (m+1) → Set X) : U O = U (fun i : Fin m => O i.castSucc) ∪ O (Fin.last m) := by
  ext x; exact Fin.exists_fin_succ'
lemma deg (n d m : ℕ) : n + d*m + d = n + d*(m+1) := by rw [Nat.mul_succ]; omega
/-- `((x ∪ α_0) ∪ α_1) ∪ ⋯ ∪ α_{m-1}`. -/
def It : ∀ {m : ℕ} (O : Fin m → Set X) (hO : ∀ i, IsOpen (O i)) (α : ∀ i, HC R X (O i) d),
    HC R X ∅ n → HC R X (U O) (n + d*m)
  | 0, O, hO, α, x => pull R (.id X) (none' _ _) n x
  | m+1, O, hO, α, x => prod (U_open fun i => hO _) (hO _) (U_succ O) (deg n d m)
      (It (fun i : Fin m => O i.castSucc) (fun i => hO _) (fun i => α i.castSucc) x) (α (Fin.last m))
lemma It_pull (φ : C(X,Y)) : ∀ {m : ℕ} (O : Fin m → Set Y) (hO : ∀ i, IsOpen (O i)) (α : ∀ i, HC R Y (O i) d)
    (x : HC R Y ∅ n), pull R φ (A := U fun i => φ ⁻¹' O i) (fun _ h => h) _ (It O hO α x) =
      It (fun i => φ ⁻¹' O i) (fun i => (hO i).preimage φ.continuous) (fun i => pull R φ (fun _ h => h) d (α i)) (pul φ n x)
  | 0, O, hO, α, x => by
    rw [It,It]
    refine (pull_comp φ (.id Y) _ _ (none' _ _) n x).trans ?_
    exact (pull_comp (.id X) φ _ _ (none' _ _) n x).symm
  | m+1, O, hO, α, x => by
    rw [It,It]
    refine (prod_natural (R := R) (U_open fun i : Fin m => (hO i.castSucc).preimage φ.continuous)
      ((hO (Fin.last m)).preimage φ.continuous) (U_succ fun i => φ ⁻¹' O i) (deg n d m) _ _ (U_succ O) φ
      (fun _ h => h) (fun _ h => h) (fun _ h => h) _ _).trans ?_
    exact congrArg (fun s => prod _ _ _ _ s _) (It_pull φ (fun i : Fin m => O i.castSucc) _ _ x)
lemma abs_prod {A B D : Set X} (hA : IsOpen A) (hB : IsOpen B) (hD : D = A ∪ B) {p q n : ℕ} (h : p + q = n)
    (s : HC R X A p) (t : HC R X B q) : abs' R D n (prod hA hB hD h s t) = ab h (abs' R A p s) (abs' R B q t) :=
  prod_natural isOpen_empty isOpen_empty (un ∅) h hA hB hD (.id X) (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _)
    (Set.mapsTo_empty _ _) s t
/-- If each `α_i` goes to `a`, the product goes to `x ∪ a^m`. -/
lemma It_abs (a : HC R X ∅ d) : ∀ {m : ℕ} (O : Fin m → Set X) (hO : ∀ i, IsOpen (O i)) (α : ∀ i, HC R X (O i) d)
    (hα : ∀ i, abs' R (O i) d (α i) = a) (x : HC R X ∅ n), abs' R (U O) _ (It O hO α x) = ab rfl x (pw a m)
  | 0, O, hO, α, hα, x => by
    rw [It]
    refine (pull_comp (.id X) (.id X) _ _ (Set.mapsTo_empty _ _) n x).trans ?_
    exact (pull_id _ n x).trans (ab_one x).symm
  | m+1, O, hO, α, hα, x => by
    have h₁ := It_abs a (fun i : Fin m => O i.castSucc) (fun i => hO _) (fun i => α i.castSucc) (fun i => hα _) x
    have h₂ := hα (Fin.last m)
    rw [It]
    generalize It (fun i : Fin m => O i.castSucc) (fun i => hO _) (fun i => α i.castSucc) x = s at h₁ ⊢
    generalize α (Fin.last m) = t at h₂ ⊢
    refine (abs_prod _ _ _ _ s t).trans ?_
    rw [h₁,h₂]
    exact ab_assoc rfl (deg n d m) (Nat.mul_succ d m).symm rfl x (pw a m) a

/-! ### The last claim of Step 1 -/
section chart
variable {K : Type} [TopologicalSpace K] [Zero K] [T1Space K] {u : HC R K {x | x ≠ 0} d}
def co {m : ℕ} (c : C(X,Fin m → K)) (i : Fin m) : C(X,K) := ⟨fun x => c x i,by fun_prop⟩
abbrev Oc {m : ℕ} (c : C(X,Fin m → K)) (i : Fin m) : Set X := {x | co c i x ≠ 0}
/-- The classes `r_i pr_i^* u`. -/
def al (u : HC R K {x | x ≠ 0} d) {m : ℕ} (c : C(X,Fin m → K)) (r : Fin m → R) (i : Fin m) : HC R X (Oc c i) d :=
  pull R (co c i) (fun _ h => h) d (r i • u)
theorem iterated (hu : Gen K d u) : ∀ (m : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y × (Fin m → K)) (π : C(X,Y)) (c : C(X,Fin m → K)) (he : ∀ x, e x = (π x,c x)) (r : Fin m → R)
    (hr : ∀ i, IsUnit (r i)),
    (∀ n, Bijective fun y : HC R Y ∅ n => It (Oc c) (fun i => off_open _) (al u c r) (pul π n y)) ∧
      ∀ n, n < d*m → ∀ x : HC R X (U (Oc c)) n, x = 0 := by
  intro m
  induction m with
  | zero =>
    intro X Y _ _ e π c he r hr
    refine ⟨fun n => ?_,fun n hn => absurd hn (by simp)⟩
    let s : C(Y,X) := ⟨fun y => e.symm (y,0),e.symm.continuous.comp (by fun_prop)⟩
    have h₁ : π.comp s = .id Y := ContinuousMap.ext fun y => by
      have := he (e.symm (y,0)); rw [e.apply_symm_apply] at this
      exact (congrArg Prod.fst this).symm
    have h₂ : s.comp π = .id X := ContinuousMap.ext fun x => by
      refine e.injective ((e.apply_symm_apply _).trans ?_)
      exact Prod.ext (congrArg Prod.fst (he x)).symm (Subsingleton.elim _ _)
    have b := pull_homeo (R := R) (A := U (Oc c)) (B := ∅) π s h₁ h₂ (none' _ _) (fun _ h => h.elim) n
    convert b using 2 with y
    exact pull_comp (.id X) π _ _ _ n y
  | succ m ih =>
    intro X Y _ _ e π c he r hr
    let ρ : C(X,Y × (Fin m → K)) := ⟨fun x => (π x,fun i => c x i.castSucc),by fun_prop⟩
    let c' : C(Y × (Fin m → K),Fin m → K) := ContinuousMap.snd
    obtain ⟨b₁,z₁⟩ := ih (Y × (Fin m → K)) Y (.refl _) ContinuousMap.fst c' (fun _ => rfl)
      (fun i => r i.castSucc) (fun i => hr _)
    let e' : X ≃ₜ (Y × (Fin m → K)) × K := {
      toFun := fun x => (ρ x,co c (Fin.last m) x)
      invFun := fun p => e.symm (p.1.1,Fin.snoc p.1.2 p.2)
      left_inv := fun x => by
        have : (Fin.snoc (fun i : Fin m => c x i.castSucc) (c x (Fin.last m)) : Fin (m+1) → K) = c x :=
          Fin.snoc_init_self (c x)
        change e.symm (π x,Fin.snoc (fun i : Fin m => c x i.castSucc) (c x (Fin.last m))) = x
        rw [this,← he,e.symm_apply_apply]
      right_inv := fun p => by
        have h := e.apply_symm_apply (p.1.1,(Fin.snoc p.1.2 p.2 : Fin (m+1) → K))
        rw [he] at h
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        refine Prod.ext (Prod.ext h₁ (funext fun i => ?_)) ?_
        · exact (congrFun h₂ i.castSucc).trans (Fin.snoc_castSucc (α := fun _ => K) _ _ _)
        · exact (congrFun h₂ (Fin.last m)).trans (Fin.snoc_last (α := fun _ => K) _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine e.symm.continuous.comp (Continuous.prodMk (by fun_prop) (continuous_pi fun i => ?_))
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last]; fun_prop
        · simp only [Fin.snoc_castSucc]; fun_prop }
    have hB : IsOpen (U (Oc c')) := U_open fun i => off_open _
    have g := hu _ X e' ρ (co c (Fin.last m)) (fun _ => rfl) _ hB (off_open _) (U (Oc c)) (U_succ _)
    constructor
    · intro n
      obtain ⟨w,hw⟩ := hr (Fin.last m)
      have b₂ := (g.1 (n + d*m) (n + d*(m+1)) (deg n d m)).comp (b₁ n)
      have b₃ : Bijective fun x : HC R X (U (Oc c)) (n + d*(m+1)) => (r (Fin.last m)) • x := by
        rw [← hw]
        exact bijective_iff_has_inverse.mpr ⟨fun x => (↑w⁻¹ : R) • x,fun x => by simp [smul_smul],
          fun x => by simp [smul_smul]⟩
      convert b₃.comp b₂ using 2 with y
      rw [comp_apply,comp_apply,It]
      have h := It_pull (R := R) ρ (Oc c') (fun i => off_open _) (al u c' fun i => r i.castSucc)
        (pul ContinuousMap.fst n y)
      have h₁ : pul ρ n (pul (R := R) ContinuousMap.fst n y) = pul π n y :=
        pull_comp ρ ContinuousMap.fst _ _ (Set.mapsTo_empty _ _) n y
      have h₂ : (fun i => pull R ρ (A := ρ ⁻¹' Oc c' i) (fun _ h => h) d (al u c' (fun i => r i.castSucc) i)) =
          fun i : Fin m => al u c r i.castSucc := funext fun i =>
        pull_comp ρ (co c' i) _ _ (fun _ h => h) d _
      rw [h₁,h₂] at h
      rw [al,map_smul,map_smul]
      exact congrArg (fun s => r (Fin.last m) • prod _ _ _ _ s _) h.symm
    · intro n hn x
      by_cases h : n < d
      · exact g.2 n h x
      · obtain ⟨k,rfl⟩ : ∃ k, n = k + d := ⟨n-d,by omega⟩
        obtain ⟨y,rfl⟩ := (g.1 k _ rfl).2 x
        dsimp only
        rw [z₁ k (by rw [Nat.mul_succ] at hn; omega) y,map_zero,map_zero,LinearMap.zero_apply]
end chart
end Arche.Lessons.CharacteristicClasses.Power
