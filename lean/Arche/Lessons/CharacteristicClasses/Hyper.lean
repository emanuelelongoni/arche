import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Topology.Maps.OpenQuotient
import Arche.Lessons.CharacteristicClasses.Power
import Arche.Lessons.CharacteristicClasses.Lines

/-! Step 2 of top.bundles.projective-bundle.proof: the class of a hyperplane, concentrated away from
the coordinate chart `x_i ≠ 0`, and its restriction to the chart `x_m ≠ 0`. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
local notation "I" => unitInterval
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Hyper
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative Arche.Lessons.CharacteristicClasses.Cup
open Arche.Lessons.CharacteristicClasses.Cohomology
open Arche.Lessons.CharacteristicClasses.Cross Arche.Lessons.CharacteristicClasses.Iterate
open Arche.Lessons.CharacteristicClasses.Power
open scoped LinearAlgebra.Projectivization

variable {K : Type} [RCLike K]
/-- `K^{m+1}` and its space of lines. -/
abbrev V (K : Type) (m : ℕ) := Fin (m+1) → K
abbrev PS (K : Type) [RCLike K] (m : ℕ) := ℙ K (V K m)

/-- A family of maps of vectors that is compatible with multiples gives a family of maps of lines. -/
lemma flow {T : Type} [TopologicalSpace T] {m l : ℕ} (S : Set (PS K m)) (F : T × V K m → V K l) (hF : Continuous F)
    (hom : ∀ t (c : K) v, F (t,c • v) = c • F (t,v)) (h0 : ∀ t v (hv : v ≠ 0), Projectivization.mk K v hv ∈ S → F (t,v) ≠ 0) :
    ∃ G : C(T × S,PS K l), ∀ t v (hv : v ≠ 0) (hS : Projectivization.mk K v hv ∈ S),
      G (t,⟨.mk K v hv,hS⟩) = .mk K (F (t,v)) (h0 t v hv hS) := by
  let g : T × S → PS K l := fun p => .mk K (F (p.1,p.2.1.rep)) (h0 _ _ p.2.1.rep_ne_zero (by
    rw [Projectivization.mk_rep]; exact p.2.2))
  have hg : ∀ t v (hv : v ≠ 0) (hS : Projectivization.mk K v hv ∈ S),
      g (t,⟨.mk K v hv,hS⟩) = .mk K (F (t,v)) (h0 t v hv hS) := fun t v hv hS => by
    obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
    refine (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨(c : K),?_⟩
    rw [← hom]; exact congrArg (fun w => F (t,w)) hc
  have q := (IsOpenQuotientMap.id (X := T)).prodMap
    ((Projectivization.isOpenQuotientMap_mk' (K := K) (V := V K m)).restrictPreimage S)
  refine ⟨⟨g,q.continuous_comp_iff.mp ?_⟩,hg⟩
  have : g ∘ Prod.map id (S.restrictPreimage (Projectivization.mk' K)) = fun p =>
      .mk K (F (p.1,p.2.1.1)) (h0 _ _ p.2.1.2 p.2.2) := funext fun p => hg _ _ _ _
  rw [this]
  exact Projectivization.continuous_mk (hF.comp (by fun_prop)) _

/-- The chart `x_i ≠ 0`. -/
def Ch' {m : ℕ} (i : Fin (m+1)) : Set (PS K m) := {x | x.rep i ≠ 0}
lemma mem_ch {m : ℕ} (i : Fin (m+1)) (v : V K m) (hv : v ≠ 0) : Projectivization.mk K v hv ∈ Ch' i ↔ v i ≠ 0 := by
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  change (Projectivization.mk K v hv).rep i ≠ 0 ↔ _
  rw [← hc]
  exact not_congr (smul_eq_zero_iff_eq c)
lemma ch_open {m : ℕ} (i : Fin (m+1)) : IsOpen (Ch' (K := K) i) := by
  rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
  have : Projectivization.mk' K ⁻¹' Ch' (K := K) i = {v : {v : V K m // v ≠ 0} | v.1 i ≠ 0} := by
    ext v; exact mem_ch i v.1 v.2
  rw [this]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtypeVal) continuous_const

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d n : ℕ}

/-- A space that can be contracted has no cohomology in positive degrees. -/
lemma contr (p : X) (F : (ContinuousMap.id X).Homotopy (.const X p)) (n : ℕ) (x : HC R X ∅ (n+1)) : x = 0 := by
  have h := homotopic (R := R) (A := ∅) (B := ∅) F (fun _ _ h => h.elim) (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) (n+1)
  have e := LinearMap.congr_fun h x
  rw [pull_id] at e
  let c : C(X,PUnit) := .const X ⟨⟩
  let s : C(PUnit,X) := .const _ p
  have : pull R (.const X p) (Set.mapsTo_empty _ _) (n+1) x = pul c (n+1) (pul s (n+1) x) :=
    (pull_comp c s _ _ (Set.mapsTo_empty _ _) (n+1) x).symm
  rw [e,this,point.2 n (pul s (n+1) x),map_zero]

/-- The chart can be contracted. -/
lemma ch_zero {m : ℕ} (i : Fin (m+1)) (n : ℕ) (x : HC R (Ch' (K := K) i) ∅ (n+1)) : x = 0 := by
  let F : I × V K m → V K m := fun p j => if j = i then p.2 i else ((1 - (p.1:ℝ) : ℝ) : K) * p.2 j
  have hF : Continuous F := continuous_pi fun j => by
    by_cases h : j = i
    · simp only [F,h,ite_true]; fun_prop
    · simp only [F,h,ite_false]
      exact (RCLike.continuous_ofReal.comp (by fun_prop)).mul (by fun_prop)
  have Fi (t v) : F (t,v) i = v i := by simp [F]
  have h0 : ∀ t v (hv : v ≠ 0), Projectivization.mk K v hv ∈ Ch' i → F (t,v) ≠ 0 := fun t v hv h g =>
    (mem_ch i v hv).mp h (by rw [← Fi t v,g]; rfl)
  obtain ⟨G,hG⟩ := flow (Ch' i) F hF (fun t c v => funext fun j => by
    simp only [F,Pi.smul_apply,smul_eq_mul]; split_ifs <;> ring) h0
  have hGm (p) : G p ∈ Ch' i := by
    obtain ⟨t,⟨ℓ,hℓ⟩⟩ := p
    induction ℓ using Projectivization.ind with | h v hv =>
    rw [hG,mem_ch,Fi]; exact (mem_ch i v hv).mp hℓ
  have hs : (Pi.single i (1:K) : V K m) ≠ 0 := by simp
  let p : Ch' (K := K) i := ⟨.mk K (Pi.single i 1) hs,by rw [mem_ch]; simp⟩
  refine contr p ⟨⟨fun q => ⟨G q,hGm q⟩,G.continuous.subtype_mk _⟩,fun ℓ => ?_,fun ℓ => ?_⟩ n x
  · obtain ⟨ℓ,hℓ⟩ := ℓ
    induction ℓ using Projectivization.ind with | h v hv =>
    refine Subtype.ext ((hG _ _ _ _).trans ?_)
    refine (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,?_⟩
    funext j; simp only [F,one_smul]; split_ifs with h
    · rw [h]
    · simp
  · obtain ⟨ℓ,hℓ⟩ := ℓ
    induction ℓ using Projectivization.ind with | h v hv =>
    refine Subtype.ext ((hG _ _ _ _).trans ?_)
    refine (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨v i,?_⟩
    funext j; simp only [F,Pi.smul_apply,smul_eq_mul]; split_ifs with h
    · rw [h]; simp
    · simp [Pi.single_eq_of_ne h]

/-- A class of positive degree on the projective space comes from `H^d(P,O_i)`. -/
lemma concentrate {m : ℕ} (i : Fin (m+1)) (a : HC R (PS K m) ∅ (d+1)) :
    ∃ α : HC R (PS K m) (Ch' i) (d+1), abs' R _ _ α = a := by
  obtain ⟨D,-,ex,-⟩ := triple (R := R) (A := Ch' (K := K) i) (B := ∅) (Set.empty_subset _)
  exact (ex (d+1) a).mp (ch_zero i d _)

/-- The chart `w ↦ [w : 1]`. -/
def sn {m : ℕ} (w : Fin m → K) : V K m := Fin.snoc w 1
lemma sn_ne {m : ℕ} (w : Fin m → K) : sn w ≠ 0 := fun h => one_ne_zero
  ((Fin.snoc_last (α := fun _ => K) (1:K) w).symm.trans (congrFun h (Fin.last m)))
lemma sn_cont {m : ℕ} : Continuous (sn (K := K) (m := m)) := continuous_pi fun i => by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [sn,Fin.snoc_last]; fun_prop
  · simp only [sn,Fin.snoc_castSucc]; fun_prop
def chart (K : Type) [RCLike K] (m : ℕ) : C(Fin m → K,PS K m) :=
  ⟨fun w => .mk K (sn w) (sn_ne w),Projectivization.continuous_mk sn_cont _⟩
lemma chart_mem {m : ℕ} (w : Fin m → K) (i : Fin m) : chart K m w ∈ Ch' i.castSucc ↔ w i ≠ 0 := by
  refine (mem_ch _ _ _).trans ?_
  rw [sn,Fin.snoc_castSucc (α := fun _ => K)]
/-- The inverse of the chart. -/
lemma chart_inv (m : ℕ) : ∃ g : C(Ch' (K := K) (Fin.last m),Fin m → K),
    (∀ w h, g ⟨chart K m w,h⟩ = w) ∧ ∀ ℓ, chart K m (g ℓ) = ℓ.1 := by
  let g : Ch' (K := K) (Fin.last m) → Fin m → K := fun ℓ i => ℓ.1.rep i.castSucc / ℓ.1.rep (Fin.last m)
  have hg (v : V K m) (hv h) : g ⟨.mk K v hv,h⟩ = fun i => v i.castSucc / v (Fin.last m) := by
    obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
    funext i
    change (Projectivization.mk K v hv).rep _ / (Projectivization.mk K v hv).rep _ = _
    rw [← hc]; exact mul_div_mul_left _ _ c.ne_zero
  have q := (Projectivization.isOpenQuotientMap_mk' (K := K) (V := V K m)).restrictPreimage (Ch' (Fin.last m))
  refine ⟨⟨g,q.continuous_comp_iff.mp ?_⟩,fun w h => ?_,fun ⟨ℓ,hℓ⟩ => ?_⟩
  · have : g ∘ (Ch' (Fin.last m)).restrictPreimage (Projectivization.mk' K) = fun p i =>
        p.1.1 i.castSucc / p.1.1 (Fin.last m) := funext fun p => hg _ _ _
    rw [this]
    exact continuous_pi fun i => Continuous.div₀
      ((continuous_apply _).comp (continuous_subtypeVal.comp continuous_subtypeVal))
      ((continuous_apply _).comp (continuous_subtypeVal.comp continuous_subtypeVal)) fun p => (mem_ch _ _ p.1.2).mp p.2
  · refine (hg _ _ _).trans (funext fun i => ?_)
    rw [sn,Fin.snoc_castSucc (α := fun _ => K),Fin.snoc_last (α := fun _ => K),div_one]
  · induction ℓ using Projectivization.ind with | h v hv =>
    have h := (mem_ch _ v hv).mp hℓ
    refine (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨(v (Fin.last m))⁻¹,?_⟩
    change _ = sn (g _)
    rw [hg]; funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [sn,Fin.snoc_last (α := fun _ => K)]; exact inv_mul_cancel₀ h
    · rw [sn,Fin.snoc_castSucc (α := fun _ => K)]; exact (div_eq_inv_mul _ _).symm

/-- Excision for an open embedding `φ : X → Y`: if `A` is open and `A` and the image of `φ` cover
`Y`, then `H^n(Y,A) ≅ H^n(X,φ⁻¹A)`. -/
lemma excise (φ : C(X,Y)) {A : Set Y} (hA : IsOpen A) (N : Set Y) (hN : IsOpen N) (g : C(N,X)) (hφ : ∀ x, φ x ∈ N)
    (h₁ : ∀ x, g ⟨φ x,hφ x⟩ = x) (h₂ : ∀ y, φ (g y) = y.1) (hc : A ∪ N = Set.univ) (n : ℕ) :
    Bijective (pull R φ (A := φ ⁻¹' A) (fun _ h => h) n) := by
  have hZ : closure Nᶜ ⊆ interior A := by
    rw [hN.isClosed_compl.closure_eq,hA.interior_eq]
    exact fun y hy => (hc ▸ Set.mem_univ y : y ∈ A ∪ N).resolve_right hy
  have b := excision (R := R) hZ n
  let φ' : C(X,↥(Nᶜᶜ)) := ⟨fun x => ⟨φ x,fun h => h (hφ x)⟩,φ.continuous.subtype_mk _⟩
  let g' : C(↥(Nᶜᶜ),X) := ⟨fun y => g ⟨y.1,not_not.mp y.2⟩,by fun_prop⟩
  have b' := pull_homeo (R := R) (A := φ ⁻¹' A) (B := val Nᶜᶜ ⁻¹' A) φ' g'
    (ContinuousMap.ext fun y => Subtype.ext (h₂ _)) (ContinuousMap.ext fun x => h₁ x) (fun _ h => h)
    (fun y h => by change φ (g _) ∈ A; rw [h₂]; exact h) n
  convert b'.comp b using 1
  exact funext fun x => (pull_comp φ' (val Nᶜᶜ) (fun _ h => h) (fun _ h => h) (fun _ h => h) n x).symm
end Arche.Lessons.CharacteristicClasses.Hyper
