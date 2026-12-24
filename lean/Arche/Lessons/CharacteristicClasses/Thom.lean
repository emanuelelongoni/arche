import Mathlib.Algebra.FiveLemma
import Arche.Lessons.CharacteristicClasses.Cohomology

/-! The product with the generator of `H^1(ℝ,ℝ^*)`: Step 1 of
top.bundles.projective-bundle.proof. For `B` open in `Y` the maps of the two exact sequences come
from maps of cochains that commute on the nose, so no rule for connecting maps of relative
classes is needed. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Thom
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative Arche.Lessons.CharacteristicClasses.Cup
open Arche.Lessons.CharacteristicClasses.Cohomology
universe u v w

/-! ### The five lemma for maps of short exact sequences of complexes -/
section five
variable {R : Type v} [CommRing R] {A B C : Co.{u} R} {A' B' C' : Co.{w} R}
theorem two_three {j : CoHom A B} {p : CoHom B C} {j' : CoHom A' B'} {p' : CoHom B' C'}
    (s : Short j p) (s' : Short j' p') (α : CoHom A A') (β : CoHom B B') (γ : CoHom C C')
    (h₁ : ∀ k x, β.f k (j.f k x) = j'.f k (α.f k x)) (h₂ : ∀ k x, γ.f k (p.f k x) = p'.f k (β.f k x))
    (hβ : ∀ k, Bijective (hm β k)) (hγ : ∀ k, Bijective (hm γ k)) (k : ℕ) : Bijective (hm α k) := by
  obtain ⟨D,rule,a₁,a₂,a₃,a₄⟩ := s.long
  obtain ⟨D',rule',b₁,b₂,b₃,b₄⟩ := s'.long
  have c₁ (k) : hm j' k ∘ₗ hm α k = hm β k ∘ₗ hm j k := LinearMap.ext fun x => by
    obtain ⟨z,hz,rfl⟩ := Cochains.rep x
    exact cl_congr _ _ (h₁ k z).symm
  have c₂ (k) : hm p' k ∘ₗ hm β k = hm γ k ∘ₗ hm p k := LinearMap.ext fun x => by
    obtain ⟨z,hz,rfl⟩ := Cochains.rep x
    exact cl_congr _ _ (h₂ k z).symm
  have c₃ (k) : D' k ∘ₗ hm γ k = hm α (k+1) ∘ₗ D k := LinearMap.ext fun x => by
    obtain ⟨c,hc,rfl⟩ := Cochains.rep x
    obtain ⟨b,a,rfl,ha,hz⟩ := s.pull k c hc
    change D' k (cl (hm_coc γ hc)) = hm α (k+1) (D k (cl hc))
    rw [rule k b a hc ha hz,hm_cl]
    have e := h₂ k b
    have hc' : C'.δ k (p'.f k (β.f k b)) = 0 := by rw [← e]; exact hm_coc γ hc
    rw [cl_congr (hm_coc γ hc) hc' e]
    exact rule' k _ _ hc' (by rw [← h₁,ha,β.comm]) _
  cases k with
  | zero =>
    constructor
    · intro x y h
      have := LinearMap.congr_fun (c₁ 0) x
      have h' := LinearMap.congr_fun (c₁ 0) y
      simp only [LinearMap.comp_apply] at this h'
      exact a₄ ((hβ 0).1 (by rw [← this,← h',h]))
    · intro y
      obtain ⟨x,hx⟩ := (hβ 0).2 (hm j' 0 y)
      have : hm p 0 x = 0 := (hγ 0).1 (by
        rw [map_zero]
        have := LinearMap.congr_fun (c₂ 0) x
        simp only [LinearMap.comp_apply] at this
        rw [← this,hx]; exact (b₁ 0 _).mpr ⟨y,rfl⟩)
      obtain ⟨z,rfl⟩ := (a₁ 0 x).mp this
      refine ⟨z,b₄ ?_⟩
      have := LinearMap.congr_fun (c₁ 0) z
      simp only [LinearMap.comp_apply] at this
      rw [this,hx]
  | succ k =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (hm p k) (D k) (hm j (k+1)) (hm p (k+1)) (hm p' k) (D' k) (hm j' (k+1)) (hm p' (k+1))
      (hm β k) (hm γ k) (hm α (k+1)) (hm β (k+1)) (hm γ (k+1))
      (c₂ k) (c₃ k) (c₁ (k+1)) (c₂ (k+1)) (a₂ k) (a₃ k) (a₁ (k+1)) (b₂ k) (b₃ k) (b₁ (k+1))
      (hβ k).2 (hγ k) (hβ (k+1)) (hγ (k+1)).1

/-- The complex with the indices shifted by one. -/
def Sh (A : Co.{u} R) : Co.{u} R := ⟨fun k => A.M (k+1),fun k => A.δ (k+1),fun k => A.δδ (k+1)⟩
def shMap (f : CoHom A A') : CoHom (Sh A) (Sh A') := ⟨fun k => f.f (k+1),fun k => f.comm (k+1)⟩
lemma shShort {j : CoHom A B} {p : CoHom B C} (s : Short j p) : Short (shMap j) (shMap p) :=
  ⟨fun k => s.inj (k+1),fun k => s.ex (k+1),fun k => s.surj (k+1)⟩
end five

variable {R : Type v} [CommRing R] {Y : Type u} [TopologicalSpace Y] {Z : Type w} [TopologicalSpace Z]

/-! ### The cochain `ε` and the map `f ↦ π^*f ∪ δε` -/
/-- The set `t ≠ 0`. -/
abbrev off (t : C(Z,ℝ)) : Set Z := {z | t z ≠ 0}
open Classical in
/-- `1` where `t > 0` and `0` elsewhere. -/
def stp (R : Type v) [CommRing R] (t : C(Z,ℝ)) (z : Z) : R := if 0 < t z then 1 else 0
/-- The `0`-cochain `1_+`, extended by `0`. -/
def eps (R : Type v) [CommRing R] (t : C(Z,ℝ)) : (CC R Z ∅).M 1 :=
  coc ∅ (fun σ => stp R t (σ (corner 0))) fun _ h => (h (corner 0)).elim

/-- A simplex where `t ≠ 0` lies on one side. -/
lemma side (t : C(Z,ℝ)) {k : ℕ} {σ : C(Δ k,Z)} (h : ∀ a, σ a ∈ off t) :
    (∀ a, 0 < t (σ a)) ∨ ∀ a, t (σ a) < 0 := by
  have : PreconnectedSpace (Δ k) := Subtype.preconnectedSpace (convex_splx k).isPreconnected
  by_contra hn
  push Not at hn
  obtain ⟨⟨a,ha⟩,b,hb⟩ := hn
  obtain ⟨c,hc⟩ := mem_range_of_exists_le_of_exists_ge (t.continuous.comp σ.continuous) ⟨a,ha⟩ ⟨b,hb⟩
  exact h c hc

/-- The generator `u_1 = δ1_+`, a relative cocycle. -/
def uu (R : Type v) [CommRing R] (t : C(Z,ℝ)) : (CC R Z (off t)).M 2 :=
  coc (off t) (fun σ => stp R t (σ (corner 1)) - stp R t (σ (corner 0))) fun σ h => by
    unfold stp
    rcases side t h with h | h
    · rw [ite_eq_left (h _),ite_eq_left (h _),sub_self]
    · rw [ite_eq_right (h _).not_gt,ite_eq_right (h _).not_gt,sub_self]
lemma dig {k : ℕ} (i : Fin (k+1)) (j : Fin k) : face i (corner j) = corner (i.succAbove j) := aff_corner _ _ _
lemma uu_eps (t : C(Z,ℝ)) (σ) : ev ((CC R Z ∅).δ 1 (eps R t)) σ = ev (uu R t) σ := by
  refine (ev_δ _ σ).trans ((Fin.sum_univ_two _).trans ?_)
  rw [eps,uu,ev_coc,ev_coc,ev_coc,ContinuousMap.comp_apply,ContinuousMap.comp_apply,dig,dig]
  change (-1)^0 * stp R t (σ (corner 1)) + (-1)^1 * stp R t (σ (corner 0)) = _
  ring
lemma uu_coc (t : C(Z,ℝ)) : (CC R Z (off t)).δ 2 (uu R t) = 0 := cc_ext fun σ => by
  have h := congrArg (fun g => ev g σ) ((CC R Z ∅).δδ 1 (eps R t))
  refine (ev_δ _ σ).trans (.trans ?_ (((ev_δ _ σ).symm.trans h).trans (ev_zero σ).symm))
  exact Finset.sum_congr rfl fun i _ => by rw [uu_eps]

section mult
variable {B : Set Y} {P Q S : Sub (Sing R Z)} (π : C(Z,Y)) (t : C(Z,ℝ))
  (i : Into (push R π) P (within R B)) (G : Good P (within R (off t)) S)
/-- `f ↦ π^*f ∪ u_1`, a map of complexes that raises the degree by one. -/
def times : CoHom (CC R Y B) (Sh (Ch (Sing R Z) S)) where
  f k := match k with
    | 0 => 0
    | k+1 =>
      { toFun := fun f => cup G (p := k) (q := 1) rfl ((chmap (push R π) i).f (k+1) f) (uu R t)
        map_add' := fun f g => by rw [map_add,cup_add_left]; rfl
        map_smul' := fun r f => by rw [map_smul,cup_smul_left]; rfl }
  comm k f := by
    cases k with
    | zero =>
      rw [low_zero f]
      change (Ch (Sing R Z) S).δ 1 0 = cup G _ ((chmap (push R π) i).f 1 ((CC R Y B).δ 0 0)) _
      rw [map_zero,map_zero,map_zero]
      exact cc_ext fun σ => by rw [ev_cup,ev_zero,ev_zero,zero_mul]
    | succ k =>
      change (Ch (Sing R Z) S).δ (k+2) (cup G _ _ _) = cup G _ ((chmap (push R π) i).f (k+2) _) _
      rw [leibniz G rfl rfl rfl,uu_coc,← (chmap (push R π) i).comm]
      exact cc_ext fun σ => by rw [ev_add,ev_smul,ev_cup,ev_cup,ev_zero,mul_zero,mul_zero,add_zero]
lemma ev_times (k : ℕ) (f : (CC R Y B).M (k+1)) (σ : C(Δ (k+2),Z)) :
    ev (Q := S) ((times π t i G).f (k+1) f) σ = ev f (π.comp (sub σ (fst (p := k) (q := 1) rfl))) *
      ev (uu R t) (sub σ (lst (p := k) (q := 1) rfl)) :=
  (ev_cup G rfl _ _ σ).trans (by rw [ev_push])
end mult

/-! ### The case `B = ∅` -/
lemma goodR {A : Set Z} : Good (within R (∅ : Set Z)) (within R A) (within R A) := fun h f g =>
  fam_van fun σ hσ => by
    rw [Finsupp.linearCombination_single,one_smul,cupf,ev_in g fun t => hσ _,mul_zero]
lemma nothing (φ : C(Y,Z)) : Into (push R φ) (within R (∅ : Set Y)) (within R ∅) :=
  push_into φ (Set.mapsTo_empty _ _)
/-- `i^*` is injective on classes if `i ∘ π` is homotopic to the identity. -/
lemma inj_of {i : C(Y,Z)} {π : C(Z,Y)} (F : (i.comp π).Homotopy (ContinuousMap.id Z)) {n : ℕ}
    {z : (CC R Z ∅).M (n+1)} (hz : (CC R Z ∅).δ (n+1) z = 0)
    (h : (chmap (push R i) (nothing i)).f (n+1) z ∈ Bd (CC R Y ∅) (n+1)) : z ∈ Bd (CC R Z ∅) (n+1) := by
  have e := homotopic (R := R) (A := ∅) (B := ∅) F (fun _ _ h => h.elim) (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) n
  have e₁ : pull R (i.comp π) (Set.mapsTo_empty _ _) n (cl hz) =
      pull R π (Set.mapsTo_empty _ _) n (pull R i (Set.mapsTo_empty _ _) n (cl hz)) :=
    cl_ev (hm_coc (chmap (push R (i.comp π)) (nothing _)) hz) (hm_coc (chmap (push R π) (nothing _))
      (hm_coc (chmap (push R i) (nothing _)) hz)) fun σ => by rw [ev_push,ev_push,ev_push]; rfl
  have e₂ : pull R (ContinuousMap.id Z) (Set.mapsTo_empty _ _) n (cl hz) = cl hz :=
    cl_ev (hm_coc (chmap (push R (ContinuousMap.id Z)) (nothing _)) hz) hz fun σ => by rw [ev_push]; rfl
  have e₃ : pull R i (Set.mapsTo_empty _ _) n (cl hz) = 0 := (cl_zero (hm_coc _ hz)).mpr h
  exact (cl_zero hz).mp (by rw [← e₂,← e,e₁,e₃,map_zero])

variable (e : Z ≃ₜ Y × ℝ)
def pr : C(Z,Y) := ⟨fun z => (e z).1,continuous_fst.comp e.continuous⟩
def ht : C(Z,ℝ) := ⟨fun z => (e z).2,continuous_snd.comp e.continuous⟩
/-- The section at the height `c`. -/
def at' (c : ℝ) : C(Y,Z) := ⟨fun y => e.symm (y,c),e.symm.continuous.comp (by fun_prop)⟩
@[simp] lemma pr_at (c : ℝ) (y : Y) : pr e (at' e c y) = y := by simp [pr,at']
@[simp] lemma ht_at (c : ℝ) (y : Y) : ht e (at' e c y) = c := by simp [ht,at']
/-- `Z` can be deformed to the height `c`. -/
def flat (c : ℝ) : ((at' e c).comp (pr e)).Homotopy (ContinuousMap.id Z) where
  toFun p := e.symm ((e p.2).1,(1-(p.1:ℝ))*c + p.1 * (e p.2).2)
  continuous_toFun := e.symm.continuous.comp (by fun_prop)
  map_zero_left z := by simp [at',pr]
  map_one_left z := by simp
/-- The part with the heights in `J`. -/
abbrev part (J : Set ℝ) : Set Z := {z | ht e z ∈ J}
def atP {J : Set ℝ} {c : ℝ} (hc : c ∈ J) : C(Y,part e J) :=
  ⟨fun y => ⟨at' e c y,by change ht e _ ∈ J; rwa [ht_at]⟩,by fun_prop⟩
def flatP {J : Set ℝ} (hJ : Convex ℝ J) {c : ℝ} (hc : c ∈ J) :
    ((atP e hc).comp ((pr e).comp (val (part e J)))).Homotopy (ContinuousMap.id _) where
  toFun p := ⟨flat e c (p.1,p.2.1),by
    change (e (e.symm _)).2 ∈ J
    rw [e.apply_symm_apply]
    exact hJ hc p.2.2 (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)⟩
  continuous_toFun := by fun_prop
  map_zero_left z := Subtype.ext ((flat e c).map_zero_left z.1)
  map_one_left z := Subtype.ext ((flat e c).map_one_left z.1)

/-- A cocycle on `t ≠ 0` with no class at the heights `1` and `-1` is a coboundary there. -/
lemma split_bd {j : ℕ} {h : (CC R Z ∅).M (j+1)}
    (hδ : ∀ σ : C(Δ (j+2),Z), (∀ a, σ a ∈ off (ht e)) → ev ((CC R Z ∅).δ (j+1) h) σ = 0)
    (h₁ : (chmap (push R (at' e 1)) (nothing _)).f (j+1) h = 0)
    (h₂ : (chmap (push R (at' e (-1))) (nothing _)).f (j+1) h = 0) :
    ∃ k : (CC R Z ∅).M j, ∀ σ : C(Δ (j+1),Z), (∀ a, σ a ∈ off (ht e)) →
      ev h σ = ev ((CC R Z ∅).δ j k) σ := by
  have one (J : Set ℝ) (hJ : Convex ℝ J) (h0 : ∀ x ∈ J, x ≠ 0) (c : ℝ) (hc : c ∈ J)
      (hz : (chmap (push R (at' e c)) (nothing _)).f (j+1) h = 0) :
      ∃ k : (CC R (part e J) ∅).M j, (CC R (part e J) ∅).δ j k = (res R (part e J)).f (j+1) h := by
    have hd : (CC R (part e J) ∅).δ (j+1) ((res R (part e J)).f (j+1) h) = 0 := cc_ext fun σ => by
      rw [(res R (part e J)).comm,ev_push,hδ _ fun a => h0 _ (σ a).2,ev_zero]
    refine inj_of (flatP e hJ hc) hd ?_
    convert Submodule.zero_mem _
    exact cc_ext fun σ => by
      rw [ev_push,ev_push,ev_zero]
      have := congrArg (fun g => ev g σ) hz
      exact (ev_push _ (nothing _) h σ).symm.trans this
  obtain ⟨k₁,hk₁⟩ := one (Set.Ioi 0) (convex_Ioi 0) (fun x h => (ne_of_gt h)) 1 (by simp) h₁
  obtain ⟨k₂,hk₂⟩ := one (Set.Iio 0) (convex_Iio 0) (fun x h => (ne_of_lt h)) (-1) (by simp) h₂
  let k : (CC R Z ∅).M j := coc ∅ (fun σ => ext (ev k₁) σ + ext (ev k₂) σ) fun σ hσ => by
    have h₁ : ext (ev k₁) σ = 0 := by
      obtain ⟨τ,hτ⟩ := lift (A := part e (Set.Ioi 0)) (σ := σ) fun t => (hσ t).elim
      rw [← hτ,ext_in]; exact ev_in _ fun t => hσ t
    have h₂ : ext (ev k₂) σ = 0 := by
      obtain ⟨τ,hτ⟩ := lift (A := part e (Set.Iio 0)) (σ := σ) fun t => (hσ t).elim
      rw [← hτ,ext_in]; exact ev_in _ fun t => hσ t
    rw [h₁,h₂,add_zero]
  -- a simplex on one side has the value `0` for the cochain of the other side
  have other (J J' : Set ℝ) (hd : ∀ x ∈ J, x ∉ J') (k' : (CC R (part e J') ∅).M j) (σ : C(Δ j,part e J)) :
      ext (ev k') ((val (part e J)).comp σ) = 0 := by
    by_cases g : ∀ t, ((val (part e J)).comp σ) t ∈ part e J'
    · have hσ : ∀ t, False := fun t => hd _ (σ t).2 (g t)
      obtain ⟨τ,hτ⟩ := lift g
      rw [← hτ,ext_in]; exact ev_in _ fun t => (hσ t).elim
    · exact ext_out _ g
  refine ⟨k,fun σ hσ => ?_⟩
  rcases side (ht e) hσ with g | g
  · obtain ⟨τ,rfl⟩ := lift (A := part e (Set.Ioi 0)) g
    have := congrArg (fun a => ev a τ) hk₁
    refine ((ev_push (R := R) _ _ h τ).symm.trans this.symm).trans ?_
    refine (ev_δ _ τ).trans (.trans ?_ (ev_δ _ _).symm)
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    refine .trans ?_ (ev_coc _ _ _).symm
    change _ = ext _ ((val _).comp (τ.comp (face i))) + ext _ ((val _).comp (τ.comp (face i)))
    rw [ext_in,other _ (Set.Iio 0) (fun x h h' => lt_asymm (Set.mem_Ioi.mp h) (Set.mem_Iio.mp h')),add_zero]
  · obtain ⟨τ,rfl⟩ := lift (A := part e (Set.Iio 0)) g
    have := congrArg (fun a => ev a τ) hk₂
    refine ((ev_push (R := R) _ _ h τ).symm.trans this.symm).trans ?_
    refine (ev_δ _ τ).trans (.trans ?_ (ev_δ _ _).symm)
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    refine .trans ?_ (ev_coc _ _ _).symm
    change _ = ext _ ((val _).comp (τ.comp (face i))) + ext _ ((val _).comp (τ.comp (face i)))
    rw [ext_in,other _ (Set.Ioi 0) (fun x h h' => lt_asymm (Set.mem_Ioi.mp h') (Set.mem_Iio.mp h)),zero_add]

/-- Step 1 for `B = ∅`: `y ↦ π^*y ∪ u_1` is an isomorphism `H^n(Y) → H^{n+1}(Z,t ≠ 0)`. -/
theorem first (k : ℕ) : Bijective (hm (times (R := R) (pr e) (ht e) (nothing _) goodR) k) := by
  let Ψ := times (R := R) (pr e) (ht e) (nothing _) goodR
  let Φ {j : ℕ} (f : (CC R Y ∅).M (j+1)) : (CC R Z (off (ht e))).M (j+2) := Ψ.f (j+1) f
  let sec (c : ℝ) : CoHom (CC R Z ∅) (CC R Y ∅) := chmap (push R (at' e c)) (nothing _)
  let pb : CoHom (CC R Y ∅) (CC R Z ∅) := chmap (push R (pr e)) (nothing _)
  have sec_pb (c k f) : (sec c).f k (pb.f k f) = f := cc_ext fun σ => by
    rw [ev_push,ev_push]; exact congrArg (ev f) (ContinuousMap.ext fun a => pr_at e c _)
  -- a relative cochain as an absolute one
  let W := wider (R := R) (Set.empty_subset (off (ht e)))
  have secW (c : ℝ) (hc : c ≠ 0) (k g) : (sec c).f k (W.f k g) = 0 := cc_ext fun σ => by
    rw [ev_push,ev_wider,ev_zero]
    exact ev_in g fun a => by change ht e (at' e c (σ a)) ≠ 0; rwa [ht_at]
  -- `δ(π^*f ∪ ε) = ± π^*f ∪ δε` for a cocycle `f`
  let E {j : ℕ} (f : (CC R Y ∅).M (j+1)) : (CC R Z ∅).M (j+1) :=
    (-1 : R)^j • mul (p := j) (q := 0) rfl (pb.f _ f) (eps R (ht e))
  have sq (j : ℕ) : (-1 : R)^j * (-1)^j = 1 := by rw [← pow_add]; exact Even.neg_one_pow ⟨j,rfl⟩
  have hE {j : ℕ} {f : (CC R Y ∅).M (j+1)} (hf : (CC R Y ∅).δ (j+1) f = 0) :
      (CC R Z ∅).δ (j+1) (E f) = W.f (j+2) (Φ f) := cc_ext fun σ => by
    change ev ((CC R Z ∅).δ (j+1) ((-1 : R)^j • mul (p := j) (q := 0) rfl (pb.f _ f) (eps R (ht e)))) σ =
      ev (Φ f) σ
    rw [show ev (Φ f) σ = _ from ev_times _ _ _ _ j f σ,map_smul,mul,
      leibniz (p := j) (q := 0) (n := j) (goodL (R := R) (A := (∅ : Set Z))) rfl rfl rfl,pb.comm,hf]
    rw [ev_smul,ev_add,ev_smul,ev_cup,ev_cup,uu_eps,map_zero,ev_zero,zero_mul,zero_add,← mul_assoc,sq,one_mul,ev_push]
  have secE (j : ℕ) (f : (CC R Y ∅).M (j+1)) (c : ℝ) :
      (sec c).f (j+1) (E f) = ((-1 : R)^j * (if 0 < c then 1 else 0)) • f := cc_ext fun σ => by
    classical
    rw [ev_push]
    change ev ((-1 : R)^j • mul (p := j) (q := 0) rfl (pb.f _ f) (eps R (ht e))) _ = _
    rw [ev_smul,ev_smul,ev_cup,ev_push,eps,ev_coc]
    have h₁ : (pr e).comp (sub ((at' e c).comp σ) (fst (p := j) (q := 0) rfl)) = σ := by
      rw [show fst (p := j) (q := 0) rfl = id from rfl,sub,vert_id,ContinuousMap.comp_id]
      exact ContinuousMap.ext fun a => pr_at e c _
    have h₂ : stp R (ht e) ((sub ((at' e c).comp σ) (lst (p := j) (q := 0) rfl)) (corner 0)) =
        if 0 < c then 1 else 0 := by
      unfold stp
      change (if 0 < ht e (at' e c _) then (1:R) else 0) = _
      rw [ht_at]
    rw [h₁,h₂]; ring
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨f,hf,rfl⟩ := Cochains.rep x
    refine (cl_zero hf).mpr ?_
    cases k with
    | zero => rw [low_zero f]; exact Submodule.zero_mem _
    | succ j =>
      obtain ⟨g₀,hg⟩ := (cl_zero _).mp hx
      let g : (CC R Z (off (ht e))).M (j+1) := g₀
      have hg : (CC R Z (off (ht e))).δ (j+1) g = Φ f := hg
      let z := E f - W.f (j+1) g
      have hz : (CC R Z ∅).δ (j+1) z = 0 := by
        rw [map_sub,hE hf,W.comm,hg,sub_self]
      have z₁ : (sec 1).f (j+1) z = (-1 : R)^j • f := by
        rw [map_sub,secE,secW 1 one_ne_zero,ite_eq_left one_pos,mul_one,sub_zero]
      have z₂ : (sec (-1)).f (j+1) z = 0 := by
        rw [map_sub,secE,secW (-1) (by norm_num),ite_eq_right (by norm_num),mul_zero,zero_smul,sub_zero]
      have hb : z ∈ Bd (CC R Z ∅) (j+1) := inj_of (flat e (-1)) hz (by
        have := z₂; change (sec (-1)).f (j+1) z ∈ _; rw [this]; exact Submodule.zero_mem _)
      have := Submodule.smul_mem _ ((-1 : R)^j) (Bd_map (sec 1) hb)
      rwa [z₁,smul_smul,sq,one_smul] at this
  · intro y
    obtain ⟨w,hw,rfl⟩ := Cochains.rep y
    let w' : (CC R Z (off (ht e))).M (k+1) := w
    have hw' : (CC R Z (off (ht e))).δ (k+1) w' = 0 := hw
    have hwb : W.f (k+1) w' ∈ Bd (CC R Z ∅) (k+1) := inj_of (flat e 1) (hm_coc W hw') (by
      have := secW 1 one_ne_zero (k+1) w'
      change (sec 1).f (k+1) (W.f (k+1) w') ∈ _; rw [this]; exact Submodule.zero_mem _)
    obtain ⟨h,hh⟩ := hwb
    cases k with
    | zero =>
      refine ⟨0,?_⟩
      rw [map_zero]
      have w0 : w' = 0 := cc_ext fun σ => by
        have := congrArg (fun g => ev g σ) hh
        rw [low_zero h] at this
        exact (this.symm.trans (congrArg (fun g => ev g σ) (map_zero ((CC R Z ∅).δ 0)))).trans rfl
      refine ((cl_zero _).mpr ?_).symm
      change w' ∈ _
      rw [w0]; exact Submodule.zero_mem _
    | succ j =>
      have cs (c : ℝ) (hc : c ≠ 0) : (CC R Y ∅).δ (j+1) ((sec c).f (j+1) h) = 0 := by
        rw [(sec c).comm,hh,secW c hc]
      let a := (sec 1).f (j+1) h
      let b := (sec (-1)).f (j+1) h
      have ha : (CC R Y ∅).δ (j+1) a = 0 := cs 1 one_ne_zero
      have hb : (CC R Y ∅).δ (j+1) b = 0 := cs (-1) (by norm_num)
      let d := (-1 : R)^j • (a - b)
      have hd : (CC R Y ∅).δ (j+1) d = 0 := by rw [map_smul,map_sub,ha,hb,sub_self,smul_zero]
      let h' := h - pb.f (j+1) b - E d
      have hδ : (CC R Z ∅).δ (j+1) h' = W.f (j+2) (w' - Φ d) := by
        rw [map_sub,map_sub,hE hd,hh,pb.comm,hb,map_zero,sub_zero,map_sub]
      obtain ⟨k,hk⟩ := split_bd e (h := h') (fun σ hσ => by rw [hδ,ev_wider]; exact ev_in _ hσ)
        (by
          change (sec 1).f (j+1) h' = 0
          rw [map_sub,map_sub,secE,sec_pb,ite_eq_left one_pos,mul_one,smul_smul,sq,one_smul]
          exact sub_self _)
        (by
          change (sec (-1)).f (j+1) h' = 0
          rw [map_sub,map_sub,secE,sec_pb,ite_eq_right (by norm_num),mul_zero,zero_smul,sub_zero]
          exact sub_self _)
      let g : (CC R Z (off (ht e))).M (j+1) := coc _ (ev (h' - (CC R Z ∅).δ j k)) fun σ hσ =>
        sub_eq_zero.mpr (hk σ hσ)
      have hg : W.f (j+1) g = h' - (CC R Z ∅).δ j k := cc_ext fun σ => by rw [ev_wider]; exact ev_coc _ _ σ
      refine ⟨cl hd,(cl_eq _ _).mpr ⟨-g,?_⟩⟩
      change (CC R Z (off (ht e))).δ (j+1) (-g) = Φ d - w'
      have key : W.f (j+2) ((CC R Z (off (ht e))).δ (j+1) g) = W.f (j+2) (w' - Φ d) := by
        rw [← W.comm,hg,map_sub,(CC R Z ∅).δδ,sub_zero,hδ]
      have key' : (CC R Z (off (ht e))).δ (j+1) g = w' - Φ d := cc_ext fun σ => by
        have := congrArg (fun g => ev g σ) key
        exact this
      rw [map_neg,key',neg_sub]
end Arche.Lessons.CharacteristicClasses.Thom
