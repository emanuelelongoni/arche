import Arche.Lessons.CharacteristicClasses.Hyper

/-! Step 2 of top.bundles.projective-bundle.proof, second half: the restriction of the class
`α_i ∈ H^d(P,O_i)` to the chart `K^m` is `r pr_i^* u` with an invertible `r`. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
local notation "I" => unitInterval
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Axis
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.Cup hiding one
open Arche.Lessons.CharacteristicClasses.Cohomology
open Arche.Lessons.CharacteristicClasses.Cross Arche.Lessons.CharacteristicClasses.Iterate
open Arche.Lessons.CharacteristicClasses.Power Arche.Lessons.CharacteristicClasses.Hyper
open scoped LinearAlgebra.Projectivization

variable {K : Type} [RCLike K] {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d n : ℕ}

lemma one_prod {A D : Set X} (hA : IsOpen A) (hD : D = ∅ ∪ A) (h : D = A) (y : HC R X A n) :
    prod isOpen_empty hA hD (zero_add n) (one R X) y = pull R (.id X) (fun x hx => h ▸ hx) n y := by
  subst h
  refine .trans ?_ (pull_id (Set.mapsTo_id _) n y).symm
  obtain ⟨f,hf,rfl⟩ := Cochains.rep y
  refine prod_cl _ _ _ _ unit_coc hf hf fun σ => ?_
  rw [unit,ev_coc,one_mul,show lst (zero_add n) = id from funext fun i => Fin.ext (Nat.zero_add _),
    sub,vert_id,ContinuousMap.comp_id]

/-- Every class in `H^d(K,K^*)` is a multiple of `u`. -/
lemma multiple {u : HC R K {x | x ≠ 0} d} (hu : Gen K d u) (g : HC R K {x | x ≠ 0} d) : ∃ r : R, g = r • u := by
  have h := ((hu PUnit K (Homeomorph.punitProd K).symm (.const _ ⟨⟩) (.id K) (fun _ => rfl) ∅ isOpen_empty
    (off_open (.id K)) {x | x ≠ 0} (by simp)).1 0 d (zero_add d)).2 g
  obtain ⟨x,hx⟩ := h
  obtain ⟨⟨E,hE⟩,-⟩ := point (R := R) (X := PUnit)
  have hx' : x = E x • one R PUnit := E.injective (by
    rw [map_smul,one,hE,unit,ev_coc,smul_eq_mul,mul_one])
  generalize E x = r at hx'
  refine ⟨r,?_⟩
  rw [← hx]; dsimp only
  rw [hx',map_smul,map_smul,LinearMap.smul_apply]
  have h₁ : pull R (.const K PUnit.unit : C(K,PUnit)) (A := (.const K PUnit.unit : C(K,PUnit)) ⁻¹' ∅) (B := ∅)
      (fun _ h => h) 0 (one R PUnit) = one R K := pul_one _
  have h₂ : pull R (.id K) (A := {z | (ContinuousMap.id K) z ≠ 0}) (B := {x | x ≠ 0}) (fun _ h => h) d u = u :=
    pull_id _ _ _
  rw [h₁,h₂]
  exact congrArg (r • ·) ((one_prod (R := R) (off_open (.id K)) _ rfl u).trans (pull_id _ _ _))

lemma bij_congr {A A' : Set X} {B : Set Y} {φ : C(X,Y)} (e : A = A') (h : Set.MapsTo φ A B)
    (h' : Set.MapsTo φ A' B) (b : Bijective (pull R φ h n)) : Bijective (pull R φ h' n) := by subst e; exact b
/-- The line of the lines that are spanned by `e_i` and `e_m`. -/
def Jl {m : ℕ} (i : Fin m) : V K 1 →ₗ[K] V K m where
  toFun v := Fin.snoc (Pi.single i (v 0)) (v 1)
  map_add' v w := funext fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simp [Pi.single_add]
  map_smul' c v := funext fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simp only [Fin.snoc_castSucc,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
lemma Jl_inj {m : ℕ} (i : Fin m) : Injective (Jl (K := K) i) := fun v w h => by
  have h₀ := congrFun h i.castSucc
  have h₁ := congrFun h (Fin.last m)
  simp only [Jl,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_castSucc,Fin.snoc_last,Pi.single_eq_same] at h₀ h₁
  funext j; fin_cases j
  · exact h₀
  · exact h₁
def J {m : ℕ} (i : Fin m) : C(PS K 1,PS K m) :=
  ⟨Projectivization.map (Jl i) (Jl_inj i),Projectivization.continuous_map _ (LinearMap.continuous_of_finiteDimensional _)⟩
lemma J_mk {m : ℕ} (i : Fin m) (v : V K 1) (hv : v ≠ 0) :
    J i (.mk K v hv) = .mk K (Jl i v) (fun h => hv (Jl_inj i (h.trans (map_zero _).symm))) := rfl
lemma J_mem {m : ℕ} (i : Fin m) (ℓ : PS K 1) (h : ℓ ∈ Ch' (K := K) (m := 1) 0) : J i ℓ ∈ Ch' i.castSucc := by
  induction ℓ using Projectivization.ind with | h v hv =>
  rw [J_mk,mem_ch]
  have := (mem_ch _ v hv).mp h
  simpa [Jl] using this
/-- The axis `K → K^m`. -/
def ax {m : ℕ} (i : Fin m) : C(K,Fin m → K) := ⟨fun x => Pi.single i x,by
  refine continuous_pi fun j => ?_
  by_cases h : j = i
  · subst h; simp only [Pi.single_eq_same]; exact continuous_id
  · simp only [Pi.single_eq_of_ne h]; exact continuous_const⟩
def pt1 (K : Type) [RCLike K] : C(K,Fin 1 → K) := ⟨fun x _ => x,by fun_prop⟩
lemma ax_chart {m : ℕ} (i : Fin m) (x : K) : chart K m (ax i x) = J i (chart K 1 (pt1 K x)) := by
  refine (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,?_⟩
  rw [one_smul]
  change (Fin.snoc (Pi.single i (sn (pt1 K x) 0)) (sn (pt1 K x) 1) : V K m) = Fin.snoc _ 1
  have h₀ : sn (pt1 K x) 0 = x := Fin.snoc_castSucc (α := fun _ => K) (1:K) (pt1 K x) 0
  have h₁ : sn (pt1 K x) 1 = 1 := Fin.snoc_last (α := fun _ => K) (1:K) (pt1 K x)
  rw [h₀,h₁]; rfl

theorem axis {u : HC R K {x | x ≠ 0} d} (hu : Gen K d u) {a₁ : HC R (PS K 1) ∅ d}
    (g₁ : ∀ x, ∃ r : R, x = r • a₁) (g₂ : ∀ r : R, r • a₁ = 0 → r = 0) {m : ℕ} (i : Fin m)
    {a : HC R (PS K m) ∅ d} (ha : pul (J i) d a = a₁) (α : HC R (PS K m) (Ch' i.castSucc) d)
    (hα : abs' R _ d α = a) : ∃ r : R, IsUnit r ∧
      pull R (chart K m) (A := Oc (.id (Fin m → K)) i) (fun w h => (chart_mem w i).mpr h) d α =
        pull R (co (.id _) i) (fun _ h => h) d (r • u) := by
  let α' : HC R (Fin m → K) (Oc (.id (Fin m → K)) i) d := pull R (chart K m) (fun w h => (chart_mem w i).mpr h) d α
  -- the restriction to the projective line and to its chart
  let β : HC R (PS K 1) (Ch' (m := 1) 0) d := pull R (J i) (J_mem i) d α
  let κ : C(K,PS K 1) := (chart K 1).comp (pt1 K)
  have hκ (x : K) : κ x ∈ Ch' (K := K) (m := 1) 0 ↔ x ≠ 0 := chart_mem (m := 1) (pt1 K x) 0
  have hκ' : κ ⁻¹' Ch' (K := K) (m := 1) 0 = {x | x ≠ 0} := Set.ext hκ
  have ex : Bijective (pull R κ (A := {x | x ≠ 0}) (B := Ch' (m := 1) 0) (fun x h => (hκ x).mpr h) d) := by
    obtain ⟨g,hg₁,hg₂⟩ := chart_inv (K := K) 1
    let g' : C(Ch' (K := K) (Fin.last 1),K) := ⟨fun ℓ => g ℓ 0,by fun_prop⟩
    have hn (x : K) : κ x ∈ Ch' (K := K) (Fin.last 1) := by
      refine (mem_ch _ _ _).mpr ?_
      rw [sn,Fin.snoc_last (α := fun _ => K)]; exact one_ne_zero
    have := excise (R := R) κ (ch_open (K := K) (m := 1) 0) _ (ch_open (Fin.last 1)) g' hn
      (fun x => congrFun (hg₁ (pt1 K x) (hn x)) 0) (fun ℓ => by
        have : pt1 K (g' ℓ) = g ℓ := funext fun j => by rw [Subsingleton.elim j 0]; rfl
        change chart K 1 (pt1 K (g' ℓ)) = _
        rw [this,hg₂]) (Set.eq_univ_of_forall fun ℓ => by
        induction ℓ using Projectivization.ind with | h v hv =>
        by_contra hn
        rw [Set.mem_union,not_or,mem_ch,mem_ch,not_not,not_not] at hn
        exact hv (funext fun j => by fin_cases j; exacts [hn.1,hn.2])) d
    exact bij_congr hκ' _ _ this
  obtain ⟨β₀,hβ₀⟩ := ex.2 u
  obtain ⟨r,hr⟩ := multiple hu (pull R κ (A := {x | x ≠ 0}) (B := Ch' (m := 1) 0) (fun x h => (hκ x).mpr h) d β)
  have hβ : β = r • β₀ := ex.1 (by rw [map_smul,hβ₀,hr])
  have hβa : abs' R _ d β = a₁ := by
    rw [← ha,← hα]
    exact (pull_comp (.id _) (J i) _ _ (Set.mapsTo_empty _ _) d α).trans
      (pull_comp (J i) (.id _) _ _ (Set.mapsTo_empty _ _) d α).symm
  obtain ⟨s,hs⟩ := g₁ (abs' R _ d β₀)
  have hrs : r * s = 1 := by
    have : (r * s - 1) • a₁ = 0 := by
      rw [sub_smul,one_smul,mul_smul,← hs,← map_smul,← hβ,hβa,sub_self]
    exact sub_eq_zero.mp (g₂ _ this)
  refine ⟨r,IsUnit.of_mul_eq_one s hrs,?_⟩
  -- the deformation to the axis
  let F : (((ax (K := K) i).comp (co (.id _) i))).Homotopy (.id (Fin m → K)) := {
    toFun := fun p => ax i (p.2 i) + ((p.1:ℝ):K) • (p.2 - ax i (p.2 i))
    continuous_toFun := by
      have h : Continuous fun p : I × (Fin m → K) => ax (K := K) i (p.2 i) := (ax i).continuous.comp ((continuous_apply i).comp continuous_snd)
      have h2 : Continuous fun p : I × (Fin m → K) => ((p.1:ℝ):K) :=
        RCLike.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)
      exact h.add (h2.smul (continuous_snd.sub h))
    map_zero_left := fun w => by simp [co]
    map_one_left := fun w => by simp }
  have hF (t w) : F (t,w) i = w i := by
    change (ax i (w i)) i + ((t:ℝ):K) • (w i - (ax i (w i)) i) = _
    simp [ax]
  have hmem : Set.MapsTo ((ax (K := K) i).comp (co (.id _) i)) (Oc (.id (Fin m → K)) i) (Oc (.id (Fin m → K)) i) :=
    fun w h => by
      change (ax i (w i)) i ≠ 0
      rw [show (ax i (w i)) i = w i from Pi.single_eq_same _ _]; exact h
  have H := homotopic (R := R) (A := Oc (.id (Fin m → K)) i) (B := Oc (.id (Fin m → K)) i) F
    (fun t w h => by change F (t,w) i ≠ 0; rw [hF]; exact h) hmem (Set.mapsTo_id _) d
  have hax : Set.MapsTo (ax (K := K) i) {x | x ≠ 0} (Oc (.id (Fin m → K)) i) := fun x h => by
    change (ax i x) i ≠ 0; simpa [ax] using h
  have e₁ : α' = pull R (co (.id _) i) (fun _ h => h) d (pull R (ax i) hax d α') :=
    ((pull_comp (co (.id _) i) (ax i) _ hax hmem d α').trans ((LinearMap.congr_fun H α').trans
      (pull_id (A := Oc (.id (Fin m → K)) i) (Set.mapsTo_id _) d α'))).symm
  have e₂ : pull R (ax i) hax d α' = r • u := by
    rw [← hr]
    have hc : (chart K m).comp (ax i) = (J i).comp κ := ContinuousMap.ext (ax_chart i)
    refine (pull_comp (ax i) (chart K m) _ _ (fun x h => (chart_mem _ i).mpr (hax h)) d α).trans ?_
    refine .trans ?_ (pull_comp κ (J i) _ _ (fun x h => J_mem i _ ((hκ x).mpr h)) d α).symm
    have cg {φ ψ : C(K,PS K m)} (e : φ = ψ) (h : Set.MapsTo φ {x | x ≠ 0} (Ch' i.castSucc))
        (h' : Set.MapsTo ψ {x | x ≠ 0} (Ch' i.castSucc)) : pull R φ h d α = pull R ψ h' d α := by subst e; rfl
    exact cg hc _ _
  change α' = _
  rw [e₁,e₂]
end Arche.Lessons.CharacteristicClasses.Axis
