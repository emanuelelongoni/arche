import Arche.Lessons.CharacteristicClasses.Cross

/-! Step 1 of top.bundles.projective-bundle.proof, for classes: the product with the generator of
`H^d(K,K^*)`, once and `m` times. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Iterate
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative Arche.Lessons.CharacteristicClasses.Cup
open Arche.Lessons.CharacteristicClasses.Cohomology Arche.Lessons.CharacteristicClasses.Thom
open Arche.Lessons.CharacteristicClasses.Cross

variable {R : Type} [CommRing R]

lemma pull_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} (φ : C(X,Y)) (ψ : C(Y,Z)) (h : Set.MapsTo φ A B)
    (g : Set.MapsTo ψ B C) (k : Set.MapsTo (ψ.comp φ) A C) (n : ℕ) (x : HC R Z C n) :
    pull R φ h n (pull R ψ g n x) = pull R (ψ.comp φ) k n x := by
  obtain ⟨z,hz,rfl⟩ := Cochains.rep x
  exact cl_ev (hm_coc (chmap (push R φ) (push_into φ h)) (hm_coc (chmap (push R ψ) (push_into ψ g)) hz))
    (hm_coc (chmap (push R (ψ.comp φ)) (push_into _ k)) hz) fun σ => by
      rw [ev_push,ev_push,ev_push]; rfl
lemma pull_id {X : Type} [TopologicalSpace X] {A : Set X} (h : Set.MapsTo (ContinuousMap.id X) A A) (n : ℕ)
    (x : HC R X A n) : pull R (ContinuousMap.id X) h n x = x := by
  obtain ⟨z,hz,rfl⟩ := Cochains.rep x
  exact cl_ev (hm_coc (chmap (push R (ContinuousMap.id X)) (push_into _ h)) hz) hz fun σ => by
    rw [ev_push]; rfl
/-- A homeomorphism of pairs gives an isomorphism. -/
lemma pull_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (φ : C(X,Y)) (ψ : C(Y,X)) (h₁ : φ.comp ψ = .id Y) (h₂ : ψ.comp φ = .id X)
    (h : Set.MapsTo φ A B) (g : Set.MapsTo ψ B A) (n : ℕ) : Bijective (pull R φ h n) := by
  refine bijective_iff_has_inverse.mpr ⟨pull R ψ g n,fun x => ?_,fun x => ?_⟩
  · rw [pull_comp _ _ _ _ (h₁ ▸ Set.mapsTo_id _)]
    have := pull_id (R := R) (A := B) (Set.mapsTo_id _) n x
    convert this
    exact Set.mapsTo_id _
  · rw [pull_comp _ _ _ _ (h₂ ▸ Set.mapsTo_id _)]
    have := pull_id (R := R) (A := A) (Set.mapsTo_id _) n x
    convert this
    exact Set.mapsTo_id _

/-- `x ↦ π^*x ∪ κ^*u` is an isomorphism `H^n(Y,B) → H^{n+d}(Y × K, B × K ∪ Y × K^*)` for every `Y`
and every open `B`, and the target is `0` in the degrees below `d`. The space `Z` stands for
`Y × K`. -/
def Gen (K : Type) [TopologicalSpace K] [Zero K] (d : ℕ) (u : HC R K {x | x ≠ 0} d) : Prop :=
  ∀ (Y Z : Type) [TopologicalSpace Y] [TopologicalSpace Z] (e : Z ≃ₜ Y × K) (π : C(Z,Y)) (κ : C(Z,K)),
    (∀ z, e z = (π z,κ z)) → ∀ (B : Set Y) (hB : IsOpen B) (h0 : IsOpen {z | κ z ≠ 0}) (D : Set Z)
      (hD : D = π ⁻¹' B ∪ {z | κ z ≠ 0}),
      (∀ n m (l : n + d = m), Bijective fun x : HC R Y B n =>
        prod (hB.preimage π.continuous) h0 hD l (pull R π (fun _ h => h) n x)
          (pull R κ (A := {z | κ z ≠ 0}) (fun _ h => h) d u)) ∧
      ∀ n, n < d → ∀ x : HC R Z D n, x = 0

/-- The generator `u_1` of `H^1(ℝ,ℝ^*)`. -/
def u₁ (R : Type) [CommRing R] : HC R ℝ {x | x ≠ 0} 1 := cl (uu_coc (R := R) (ContinuousMap.id ℝ))
lemma gen_real : Gen (R := R) ℝ 1 (u₁ R) := by
  intro Y Z _ _ e π κ he B hB h0 D hD
  have h1 : pr e = π := ContinuousMap.ext fun z => congrArg Prod.fst (he z)
  have h2 : ht e = κ := ContinuousMap.ext fun z => congrArg Prod.snd (he z)
  subst h1 h2
  have J := join_bij (R := R) (hB.preimage (pr e).continuous) h0 hD
  constructor
  · rintro n _ rfl
    have s := step (R := R) e B (n+1)
    have c : ∀ x, hm (chmap (Hom.id _) (into_join hD)) (n+1+1) (prod (hB.preimage (pr e).continuous) h0 hD rfl
        (pull R (pr e) (fun _ h => h) n x) (pull R (ht e) (A := {z | ht e z ≠ 0}) (fun _ h => h) 1 (u₁ R))) =
        hm (times (R := R) (B := B) (pr e) (ht e) (push_into (A := ovr e B) (pr e) fun _ h => h)
          (good (A := ovr e B) (B := off (ht e)))) (n+1) x := fun x => by
      rw [(prod_iff _ _ _ _ _ _ _).mp rfl]
      obtain ⟨f,hf,rfl⟩ := Cochains.rep x
      refine (cupJ_cl (R := R) (A := pr e ⁻¹' B) (B := {z | ht e z ≠ 0}) (p := n) (q := 1) rfl
        (hm_coc (chmap (push R (pr e)) (push_into (A := pr e ⁻¹' B) (B := B) (pr e) fun _ h => h)) hf)
        (hm_coc (chmap (push R (ht e)) (push_into (A := {z | ht e z ≠ 0}) (B := {x | x ≠ 0}) (ht e) fun _ h => h))
          (uu_coc (R := R) (ContinuousMap.id ℝ)))).trans ?_
      refine cl_ev (R := R) (X := Z) (k := n+2) _ _ fun σ => ?_
      refine .trans ?_ (ev_times (S := Small.small R {ovr e B,off (ht e)}) _ _ _ (good (A := ovr e B) (B := off (ht e))) n f σ).symm
      rw [ev_cup,ev_push]
      refine congrArg _ ((ev_push (ht e) (push_into (A := {z | ht e z ≠ 0}) (B := {x | x ≠ 0}) (ht e)
        fun _ h => h) (uu R (ContinuousMap.id ℝ)) _).trans ?_)
      rw [uu,uu,ev_coc]
      exact ev_coc (A := off (ContinuousMap.id ℝ)) _ _ _
    refine ⟨fun x y h => s.1 ?_,fun z => ?_⟩
    · rw [← c,← c]; exact congrArg _ h
    · obtain ⟨x,hx⟩ := s.2 (hm (chmap (Hom.id _) (into_join hD)) (n+1+1) z)
      exact ⟨x,(J (n+1+1)).1 ((c x).trans hx)⟩
  · intro n hn x
    obtain rfl : n = 0 := by omega
    obtain ⟨z,hz,rfl⟩ := Cochains.rep x
    let A := Ch (Sing R Z) (Small.small R {ovr e B,off (ht e)})
    let z' : A.M 1 := (chmap (Hom.id _) (into_join hD)).f 1 z
    have hz' : (Sh A).δ 0 z' = 0 := hm_coc (chmap (Hom.id _) (into_join hD)) hz
    obtain ⟨y,hy⟩ := (step (R := R) e B 0).2 (cl hz')
    have : y = 0 := by
      obtain ⟨f,hf,rfl⟩ := Cochains.rep y
      exact (cl_zero _).mpr (by rw [low_zero f]; exact Submodule.zero_mem _)
    rw [this,map_zero] at hy
    have h0 : z' = 0 := (Submodule.mem_bot R).mp ((cl_zero hz').mp hy.symm)
    have : z = 0 := cc_ext fun σ => congrArg (fun a : A.M 1 => ev a σ) h0
    refine (cl_zero hz).mpr ?_
    rw [this]; exact Submodule.zero_mem _

/-- `ℂ = ℝ²`: the product of the two pullbacks of `u_1`. -/
def reC : C(ℂ,ℝ) := ⟨Complex.re,Complex.continuous_re⟩
def imC : C(ℂ,ℝ) := ⟨Complex.im,Complex.continuous_im⟩
lemma off_open {X K : Type} [TopologicalSpace X] [TopologicalSpace K] [T1Space K] [Zero K] (f : C(X,K)) :
    IsOpen {x | f x ≠ 0} := isOpen_ne.preimage f.continuous
lemma offC : {z : ℂ | z ≠ 0} = {z | reC z ≠ 0} ∪ {z | imC z ≠ 0} := by
  ext z
  change z ≠ 0 ↔ z.re ≠ 0 ∨ z.im ≠ 0
  rw [Ne,Complex.ext_iff,not_and_or]; rfl
def u₂ (R : Type) [CommRing R] : HC R ℂ {x | x ≠ 0} 2 :=
  prod (off_open reC) (off_open imC) offC (p := 1) (q := 1) rfl
    (pull R reC (A := {z | reC z ≠ 0}) (fun _ h => h) 1 (u₁ R)) (pull R imC (A := {z | imC z ≠ 0}) (fun _ h => h) 1 (u₁ R))
set_option maxHeartbeats 800000 in
lemma gen_complex : Gen (R := R) ℂ 2 (u₂ R) := by
  intro Y Z _ _ e π κ he B hB h0 D hD
  let e₁ : (Y × ℝ) ≃ₜ Y × ℝ := .refl _
  let ρ : C(Z,(Y × ℝ)) := ⟨fun z => (π z,(κ z).re),by fun_prop⟩
  let e₂ : Z ≃ₜ (Y × ℝ) × ℝ := {
    toFun := fun z => (ρ z,(κ z).im)
    invFun := fun p => e.symm (p.1.1,⟨p.1.2,p.2⟩)
    left_inv := fun z => by
      change e.symm (π z,(⟨(κ z).re,(κ z).im⟩ : ℂ)) = z
      rw [Complex.eta,← he,e.symm_apply_apply]
    right_inv := fun p => by
      have h := e.apply_symm_apply (p.1.1,(⟨p.1.2,p.2⟩ : ℂ))
      rw [he] at h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact Prod.ext (Prod.ext h₁ (congrArg Complex.re h₂)) (congrArg Complex.im h₂)
    continuous_toFun := by fun_prop
    continuous_invFun := by
      refine e.symm.continuous.comp (Continuous.prodMk (by fun_prop) ?_)
      have : (fun p : (Y × ℝ) × ℝ => (⟨p.1.2,p.2⟩ : ℂ)) = fun p => (p.1.2 : ℂ) + (p.2 : ℂ) * Complex.I :=
        funext fun p => Complex.mk_eq_add_mul_I _ _
      rw [this]; fun_prop }
  let D₁ : Set (Y × ℝ) := (ContinuousMap.fst : C((Y × ℝ),Y)) ⁻¹' B ∪ {w | (ContinuousMap.snd : C((Y × ℝ),ℝ)) w ≠ 0}
  have hD₁ : IsOpen D₁ := (hB.preimage (map_continuous _)).union (off_open _)
  have g₁ := gen_real (R := R) Y (Y × ℝ) e₁ ContinuousMap.fst ContinuousMap.snd (fun _ => rfl) B hB (off_open _) D₁ rfl
  have hD₂ : D = ρ ⁻¹' D₁ ∪ {z | (imC.comp κ) z ≠ 0} := by
    rw [hD]; ext z
    have := Set.ext_iff.mp offC (κ z)
    change _ ∨ _ ↔ (_ ∨ _) ∨ _
    rw [or_assoc]; exact or_congr_right this
  have g₂ := gen_real (R := R) (Y × ℝ) Z e₂ ρ (imC.comp κ) (fun _ => rfl) D₁ hD₁ (off_open _) D hD₂
  constructor
  · rintro n _ rfl
    have b := (g₂.1 (n+1) (n+2) rfl).comp (g₁.1 n (n+1) rfl)
    convert b using 2 with x
    have N₁ := prod_natural (R := R) (p := n) (q := 1) (n := n+1) (A := π ⁻¹' B) (B := {z | (reC.comp κ) z ≠ 0})
      (D := ρ ⁻¹' D₁) (hB.preimage π.continuous) (off_open (reC.comp κ)) rfl rfl
      (hB.preimage (map_continuous (ContinuousMap.fst : C(Y × ℝ,Y)))) (off_open _) (D' := D₁) rfl ρ (fun _ h => h)
      (fun _ h => h) (fun _ h => h) (pull R ContinuousMap.fst (fun _ h => h) n x)
      (pull R ContinuousMap.snd (A := {w : Y × ℝ | (ContinuousMap.snd : C(Y × ℝ,ℝ)) w ≠ 0}) (fun _ h => h) 1 (u₁ R))
    have N₂ := prod_natural (R := R) (p := 1) (q := 1) (n := 2) (A := {z | (reC.comp κ) z ≠ 0})
      (B := {z | (imC.comp κ) z ≠ 0}) (D := {z | κ z ≠ 0}) (off_open (reC.comp κ)) (off_open (imC.comp κ))
      (by ext z; exact Set.ext_iff.mp offC (κ z)) rfl (off_open reC) (off_open imC) offC κ (fun _ h => h)
      (fun _ h => h) (fun _ h => h) (pull R reC (A := {z | reC z ≠ 0}) (fun _ h => h) 1 (u₁ R))
      (pull R imC (A := {z | imC z ≠ 0}) (fun _ h => h) 1 (u₁ R))
    let X : HC R Z (π ⁻¹' B) n := pull R π (fun _ h => h) n x
    let a : HC R Z {z | (reC.comp κ) z ≠ 0} 1 := pull R (reC.comp κ) (fun _ h => h) 1 (u₁ R)
    let b : HC R Z {z | (imC.comp κ) z ≠ 0} 1 := pull R (imC.comp κ) (fun _ h => h) 1 (u₁ R)
    have hκ : {z | κ z ≠ 0} = {z | (reC.comp κ) z ≠ 0} ∪ {z | (imC.comp κ) z ≠ 0} := by
      ext z; exact Set.ext_iff.mp offC (κ z)
    have N₁' := N₁.trans (congrArg₂ (fun s t => prod (R := R) (hB.preimage π.continuous) (off_open (reC.comp κ))
      (D := ρ ⁻¹' D₁) rfl (rfl : n + 1 = n + 1) s t)
      (pull_comp ρ ContinuousMap.fst (fun _ h => h) (fun _ h => h) (fun _ h => h) n x : _ = X)
      (pull_comp ρ ContinuousMap.snd (fun _ h => h) (fun _ h => h) (fun _ h => h) 1 (u₁ R) : _ = a))
    have N₂' := N₂.trans (congrArg₂ (fun s t => prod (R := R) (off_open (reC.comp κ)) (off_open (imC.comp κ))
      hκ (rfl : 1 + 1 = 2) s t)
      (pull_comp κ reC (fun _ h => h) (fun _ h => h) (fun _ h => h) 1 (u₁ R) : _ = a)
      (pull_comp κ imC (fun _ h => h) (fun _ h => h) (fun _ h => h) 1 (u₁ R) : _ = b))
    have A := prod_assoc (R := R) (hB.preimage π.continuous) (off_open (reC.comp κ)) (off_open (imC.comp κ))
      (D₁ := ρ ⁻¹' D₁) (hD₁.preimage ρ.continuous) h0 rfl hκ hD₂ hD (rfl : n + 1 = n + 1) (rfl : n + 1 + 1 = n + 2)
      (rfl : 1 + 1 = 2) (rfl : n + 2 = n + 2) X a b
    refine (congrArg (fun t => prod (R := R) (hB.preimage π.continuous) h0 hD (rfl : n + 2 = n + 2) X t) N₂').trans ?_
    refine A.symm.trans ?_
    exact (congrArg (fun t => prod (R := R) (hD₁.preimage ρ.continuous) (off_open (imC.comp κ)) hD₂
      (rfl : n + 1 + 1 = n + 2) t b) N₁').symm
  · intro n hn x
    by_cases h : n = 0
    · exact g₂.2 n (by omega) x
    · obtain rfl : n = 1 := by omega
      obtain ⟨y,rfl⟩ := (g₂.1 0 1 rfl).2 x
      dsimp only
      rw [g₁.2 0 (by omega) y,map_zero,map_zero,LinearMap.zero_apply]
end Arche.Lessons.CharacteristicClasses.Iterate
