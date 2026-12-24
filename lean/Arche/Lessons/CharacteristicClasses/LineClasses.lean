import Arche.Lessons.CharacteristicClasses.Dual
import Arche.Lessons.CharacteristicClasses.Lines
import Arche.Lessons.CharacteristicClasses.Disc
import Arche.Lessons.CharacteristicClasses.ComplexClass

/-! The classes of line bundles: Steps 4 and 5 of top.bundles.line-classes.proof and the statement.
The generators of the homology are found from the values of the cocycles: a cocycle with the value
`1` or `-1` on a cycle of a sphere shows that the cycle generates. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Real ComplexConjugate
local notation "I" => unitInterval
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.LineClasses
open Function Arche.Lessons.Singular.Chains Arche.Lessons.VectorBundles.Shared
open Arche.Lessons.VectorBundles.Shared.VBundle Arche.Lessons.Singular
open Arche.Lessons.Singular.Pairs (Z all none cls)
open Arche.Lessons.CharacteristicClasses.Cochains Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.Turning Arche.Lessons.CharacteristicClasses.Lines
open Arche.Lessons.CharacteristicClasses.RealClass Arche.Lessons.CharacteristicClasses.ComplexCount
open Arche.Lessons.CharacteristicClasses.ComplexClass
open scoped LinearAlgebra.Projectivization
universe u v w

lemma val_congr {K : Type} [RCLike K] (s : ∀ y, (γ K).Fib y) {y y' : PL K} (h : y = y') : (s y).1 = (s y').1 := by
  subst h; rfl
lemma smul_val {K : Type} [RCLike K] {x : PL K} {r : K} {v w : (γ K).Fib x} (h : v = r • w) :
    v.1 = r • w.1 := by subst h; rfl
lemma mem_cycle {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {k : ℕ}
    {c : (Sing R X).M (k+1)} (h : bd R X k c = 0) : c ∈ Z (all (Sing R X)) (none (Sing R X)) (k+1) :=
  ⟨trivial,(Submodule.mem_bot R).mpr h⟩
/-- The homology of a space that is homeomorphic to a sphere. -/
lemma red (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {n : ℕ} (h : X ≃ₜ Excision.Sph n) :
    Nonempty (HRed R X n ≃ₗ[R] R) ∧ ∀ k, k ≠ n → Subsingleton (HRed R X k) := by
  obtain ⟨⟨e⟩,o⟩ := Excision.sphere (R := R) n
  have b := fun k => Homotopy.partB_red (R := R) h.toHomotopyEquiv k
  exact ⟨⟨(LinearEquiv.ofBijective _ (b n)).trans e⟩,fun k hk => by
    have := o k hk; exact (b k).injective.subsingleton⟩

/-! ### The real projective line -/
/-- The loop `(1-t,t) ↦` the line through `(cos πt, sin πt)`. -/
def cs (z : Δ 2) : Fin 2 → ℝ := ![Real.cos (π * z.1 1),Real.sin (π * z.1 1)]
lemma cs_cont : Continuous cs := by
  have h : Continuous fun z : Δ 2 => z.1 1 := (continuous_apply 1).comp continuous_subtypeVal
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact Real.continuous_cos.comp (continuous_const.mul h)
  · exact Real.continuous_sin.comp (continuous_const.mul h)
lemma cs_ne (z : Δ 2) : cs z ≠ 0 := fun h => by
  have h0 : Real.cos (π * z.1 1) = 0 := congrFun h 0
  have h1 : Real.sin (π * z.1 1) = 0 := congrFun h 1
  have := Real.sin_sq_add_cos_sq (π * z.1 1)
  rw [h0,h1] at this; norm_num at this
def loop : C(Δ 2,PL ℝ) := line cs cs_cont cs_ne
lemma cs0 : cs (corner 0) = ![1,0] := by simp [cs,corner]
lemma cs1 : cs (corner 1) = -![1,0] := by simp [cs,corner]
lemma loop_closed : loop (corner 1) = loop (corner 0) :=
  (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨-1,by rw [cs0,cs1,neg_one_smul]⟩

/-- Step 4: `w = 1` on the loop. -/
lemma loop_value : ∃ e : ∀ y, (γ ℝ).Fib y, (∀ y, e y ≠ 0) ∧ IsW (γ ℝ) e loop 1 := by
  classical
  obtain ⟨e₀,h₀⟩ := RealClass.exists_choice (γ_rank (K := ℝ))
  let s : ∀ z, (γ ℝ).Fib (loop z) := fun z => ⟨cs z,mem_fib_mk _ (cs_ne z)⟩
  have hs0 (z) : s z ≠ 0 := fun h => cs_ne z (congrArg Subtype.val h)
  let e := update e₀ (loop (corner 0)) (s (corner 0))
  have e0 : e (loop (corner 0)) = s (corner 0) := update_self _ _ _
  refine ⟨e,fun y => ?_,s,isSec_iff.mpr ⟨γ_cont.mpr ⟨loop.continuous,cs_cont⟩,hs0⟩,e0.symm,?_,fun _ => rfl⟩
  · by_cases h : y = loop (corner 0)
    · subst h; rw [e0]; exact hs0 _
    · rw [show e y = e₀ y from update_of_ne h _ _]; exact h₀ y
  · rintro ⟨r,hr,h⟩
    have h₁ : (s (corner 1)).1 = r • (e (loop (corner 1))).1 := smul_val h
    rw [val_congr e loop_closed,e0] at h₁
    have h₂ : cs (corner 1) 0 = r * cs (corner 0) 0 := congrFun h₁ 0
    rw [cs0,cs1] at h₂
    have h₃ : (-1:ℝ) = r := Eq.trans h₂ (mul_one r)
    exact absurd hr (by rw [← h₃]; norm_num)

/-- The loop as a chain. -/
def loopChain : (Sing (ZMod 2) (PL ℝ)).M 2 := (Finsupp.single loop 1 : C(Δ 2,PL ℝ) →₀ ZMod 2)
lemma loop_cycle : loopChain ∈ Z (all _) (none (Sing (ZMod 2) (PL ℝ))) 2 := by
  refine mem_cycle ((bd_single (R := ZMod 2) loop).trans ?_)
  refine (Fin.sum_univ_two _).trans ?_
  have : loop.comp (face 0) = loop.comp (face 1) := ContinuousMap.ext fun t => by
    have ht : t = corner 0 := Subtype.ext (funext fun i => by
      have := t.2.2; rw [Fin.sum_univ_one] at this
      rw [Subsingleton.elim i 0,this]; simp [corner])
    rw [ht,ContinuousMap.comp_apply,ContinuousMap.comp_apply,face1,face1]
    exact loop_closed
  have two : (1 + 1 : ZMod 2) = 0 := by decide
  rw [this]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,ZMod.neg_eq_self_mod_two]
  rw [← Finsupp.single_add,two,Finsupp.single_zero]

/-! ### The complex projective line -/
section complex
variable (D : C(Δ 3,ℂ))
def pv (z : Δ 3) : Fin 2 → ℂ := ![1,D z]
def mv (z : Δ 3) : Fin 2 → ℂ := ![conj (D z),1]
lemma pv_cont : Continuous (pv D) := continuous_pi fun i => by
  fin_cases i
  · exact continuous_const
  · exact D.continuous
lemma mv_cont : Continuous (mv D) := continuous_pi fun i => by
  fin_cases i
  · exact Complex.continuous_conj.comp D.continuous
  · exact continuous_const
lemma pv_ne (z) : pv D z ≠ 0 := fun h => one_ne_zero (congrFun h 0)
lemma mv_ne (z) : mv D z ≠ 0 := fun h => one_ne_zero (congrFun h 1)
/-- `τ₊(z) = [1 : D(z)]`, in the half of the lines `[1 : w]` with `|w| ≤ 1`. -/
def τp : C(Δ 3,PL ℂ) := line (pv D) (pv_cont D) (pv_ne D)
/-- `τ₋(z) = [conj D(z) : 1]`, in the other half. -/
def τm : C(Δ 3,PL ℂ) := line (mv D) (mv_cont D) (mv_ne D)
variable {D} (hD : ∀ z ∈ border, ‖D z‖ = 1)
include hD
lemma mv_pv {z} (hz : z ∈ border) : mv D z = conj (D z) • pv D z := by
  have : conj (D z) * D z = 1 := by rw [Complex.conj_mul',hD z hz]; norm_num
  funext i
  fin_cases i
  · exact (mul_one _).symm
  · exact this.symm
lemma agree (i : Fin 3) : (τp D).comp (face i) = (τm D).comp (face i) := ContinuousMap.ext fun t =>
  ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨_,(mv_pv hD (face_border i t)).symm⟩).symm

/-- `τ₊ - τ₋`. -/
def sphereChain (D : C(Δ 3,ℂ)) : (Sing ℤ (PL ℂ)).M 3 :=
  (Finsupp.single (τp D) 1 - Finsupp.single (τm D) 1 : C(Δ 3,PL ℂ) →₀ ℤ)
lemma sphere_cycle : sphereChain D ∈ Z (all _) (none (Sing ℤ (PL ℂ))) 3 := by
  refine mem_cycle ?_
  refine (map_sub (bd ℤ (PL ℂ) 2) _ _).trans (sub_eq_zero.mpr ?_)
  rw [bd_single,bd_single]
  exact Finset.sum_congr rfl fun i _ => by rw [agree hD i]

/-- Step 5: `n(τ₊) - n(τ₋) = -1`. -/
lemma value (ht : Turn (D ∘ bord) 1) (c : Choice (γ ℂ)) {x y : ℝ} (hx : IsN c (τp D) x) (hy : IsN c (τm D) y) :
    x - y = -1 := by
  let Sp : ∀ z, (γ ℂ).Fib (τp D z) := fun z => ⟨pv D z,mem_fib_mk _ (pv_ne D z)⟩
  let Sm : ∀ z, (γ ℂ).Fib (τm D z) := fun z => ⟨mv D z,mem_fib_mk _ (mv_ne D z)⟩
  have hp : IsSec (γ ℂ) (τp D) Sp := isSec_iff.mpr ⟨γ_cont.mpr ⟨(τp D).continuous,pv_cont D⟩,
    fun z h => pv_ne D z (congrArg Subtype.val h)⟩
  have hm : IsSec (γ ℂ) (τm D) Sm := isSec_iff.mpr ⟨γ_cont.mpr ⟨(τm D).continuous,mv_cont D⟩,
    fun z h => mv_ne D z (congrArg Subtype.val h)⟩
  obtain ⟨m,hm₁,hm₂⟩ := well_defined γ_rank c (τm D)
  obtain ⟨n,hn₁,hn₂⟩ := well_defined γ_rank c (τp D)
  obtain ⟨⟨h,H⟩,hT⟩ := hm₂ Sm hm
  have s_congr {σ σ' : C(Δ 2,PL ℂ)} (g : σ = σ') (t) : (c.s σ t).1 = (c.s σ' t).1 := by subst g; rfl
  have H' : Fits c (τp D) Sp fun z => conj (D z) * h z := by
    refine ⟨(Complex.continuous_conj.comp D.continuous).continuousOn.mul H.1,fun i t => Subtype.ext ?_⟩
    refine (s_congr (agree hD i) t).trans ((congrArg Subtype.val (H.2 i t)).trans ?_)
    change h (face i t) • mv D (face i t) = (conj (D (face i t)) * h (face i t)) • pv D (face i t)
    rw [mv_pv hD (face_border i t),smul_smul,mul_comm]
  have t₁ := (hn₂ Sp hp).2 _ H'
  have t₂ := turn_mul (Disc.turn_conj ht) (hT h H)
  have := turn_unique (fun s => fits_ne H' (bord_border s)) t₁ t₂
  rw [(hn₁ x).mp hx,(hm₁ y).mp hy,this]
  ring
end complex

/-- top.bundles.line-classes.proof -/
theorem certificate :
    -- (a), (b) for real line bundles
    (∀ (Y : Type u) [TopologicalSpace Y] (L : VBundle.{u,v} ℝ Y) (hL : L.HasRank 1),
      (∀ e : ∀ y, L.Fib y, (∀ y, e y ≠ 0) →
        (∀ σ, ∃! x, IsW L e σ x) ∧
        ∀ f : (CC (ZMod 2) Y ∅).M 2, (∀ σ, IsW L e σ (ev f σ)) →
          ∃ h : (CC (ZMod 2) Y ∅).δ 2 f = 0, cl h = w₁ L hL) ∧
      (∀ (L' : VBundle.{u,w} ℝ Y) (hL' : L'.HasRank 1), Isom L L' → w₁ L hL = w₁ L' hL') ∧
      (∀ (X : Type w) [TopologicalSpace X] (φ : C(X,Y)) (h : Set.MapsTo φ ∅ ∅),
        w₁ (L.pull φ) (hL.pull φ) = pull (ZMod 2) φ h 1 (w₁ L hL)) ∧
      (L.IsTrivial → w₁ L hL = 0)) ∧
    -- (a), (b) for complex line bundles
    (∀ (Y : Type u) [TopologicalSpace Y] (L : VBundle.{u,v} ℂ Y) (hL : L.HasRank 1),
      (∀ e : ∀ y, L.Fib y, (∀ y, e y ≠ 0) → ∃ c : Choice L, c.e = e) ∧
      (∀ c : Choice L,
        (∀ τ, ∃ n : ℤ, (∀ x : ℝ, IsN c τ x ↔ x = n) ∧
          ∀ S, IsSec L τ S → (∃ h, Fits c τ S h) ∧ ∀ h, Fits c τ S h → Turn (h ∘ bord) n) ∧
        ∀ f : (CC ℤ Y ∅).M 3, (∀ τ, IsN c τ (ev f τ : ℤ)) →
          ∃ h : (CC ℤ Y ∅).δ 3 f = 0, cl h = c₁ L hL) ∧
      (∀ (L' : VBundle.{u,w} ℂ Y) (hL' : L'.HasRank 1), Isom L L' → c₁ L hL = c₁ L' hL') ∧
      (∀ (X : Type w) [TopologicalSpace X] (φ : C(X,Y)) (h : Set.MapsTo φ ∅ ∅),
        c₁ (L.pull φ) (hL.pull φ) = pull ℤ φ h 2 (c₁ L hL)) ∧
      (L.IsTrivial → c₁ L hL = 0)) ∧
    -- (c) for `ℝP¹`
    ((∀ y : HRed (ZMod 2) (PL ℝ) 2, ∃ r : ZMod 2, y = r • cls loop_cycle) ∧
      (∃ E : HC (ZMod 2) (PL ℝ) ∅ 1 ≃ₗ[ZMod 2] ZMod 2,
        (∀ g (hg : (CC (ZMod 2) (PL ℝ) ∅).δ 2 g = 0), E (cl hg) = fn g loopChain) ∧ E (w₁ (γ ℝ) γ_rank) = 1) ∧
      ∀ x : HC (ZMod 2) (PL ℝ) ∅ 1, ∃ r : ZMod 2, x = r • w₁ (γ ℝ) γ_rank) ∧
    -- (c) for `ℂP¹`
    (∃ D : C(Δ 3,ℂ), (∀ z, ‖D z‖ ≤ 1) ∧ (∀ z ∈ border, ‖D z‖ = 1) ∧ Turn (D ∘ bord) 1) ∧
    ∀ (D : C(Δ 3,ℂ)) (hD : ∀ z ∈ border, ‖D z‖ = 1), Turn (D ∘ bord) 1 →
      (∀ y : HRed ℤ (PL ℂ) 3, ∃ r : ℤ, y = r • cls (sphere_cycle hD)) ∧
      (∀ r : ℤ, r • cls (sphere_cycle hD) = 0 → r = 0) ∧
      (∃ E : HC ℤ (PL ℂ) ∅ 2 ≃ₗ[ℤ] ℤ,
        (∀ g (hg : (CC ℤ (PL ℂ) ∅).δ 3 g = 0), E (cl hg) = fn g (sphereChain D)) ∧ E (c₁ (γ ℂ) γ_rank) = -1) ∧
      ∀ x : HC ℤ (PL ℂ) ∅ 2, ∃ r : ℤ, x = r • c₁ (γ ℂ) γ_rank := by
  refine ⟨fun Y _ L hL => ⟨fun e he => ⟨fun σ => ?_,fun f hf => ⟨RealClass.cocycle hL he hf,w₁_eq hL he hf⟩⟩,
    fun L' hL' ⟨φ⟩ => w₁_iso hL hL' φ,fun X _ φ h => w₁_pull hL φ h,w₁_trivial hL⟩,
    fun Y _ L hL => ⟨fun e he => exists_choices hL he,fun c => ⟨well_defined hL c,
      fun f hf => ⟨ComplexClass.cocycle hL hf,c₁_eq hL hf⟩⟩,
    fun L' hL' ⟨φ⟩ => c₁_iso hL hL' φ,fun X _ φ h => c₁_pull hL φ h,c₁_trivial hL⟩,?_,
    ⟨Disc.D,Disc.D_le,fun z hz => Disc.D_border hz,Disc.D_turn⟩,fun D hD ht => ?_⟩
  · obtain ⟨c⟩ := chart_simplex hL σ
    exact ⟨_,(isW_iff he c _).mpr rfl,fun x hx => (isW_iff he c x).mp hx⟩
  · obtain ⟨e,he,h1⟩ := loop_value
    obtain ⟨f,hf⟩ := RealClass.exists_cochain γ_rank he
    obtain ⟨c⟩ := chart_simplex γ_rank loop
    have hv : fn f loopChain = 1 := ((isW_iff he c _).mp (hf loop)).trans ((isW_iff he c _).mp h1).symm
    obtain ⟨⟨r⟩,o⟩ := red (ZMod 2) circle
    obtain ⟨a,-,⟨E,hE⟩,b⟩ := Dual.generator (m := 0) r o loop_cycle (RealClass.cocycle γ_rank he hf)
      (hv ▸ isUnit_one)
    rw [← w₁_eq γ_rank he hf]
    exact ⟨a,⟨E,hE,(hE _ _).trans hv⟩,b⟩
  · obtain ⟨c⟩ := ComplexClass.exists_choice (γ_rank (K := ℂ))
    obtain ⟨f,hf⟩ := ComplexClass.exists_cochain γ_rank c
    have hv : fn f (sphereChain D) = -1 := by
      refine (map_sub (fn f) _ _).trans ?_
      have := value hD ht c (hf (τp D)) (hf (τm D))
      exact_mod_cast this
    obtain ⟨⟨r⟩,o⟩ := red ℤ sphere
    obtain ⟨a,a',⟨E,hE⟩,b⟩ := Dual.generator (m := 1) r o (sphere_cycle hD) (ComplexClass.cocycle γ_rank hf)
      (hv ▸ isUnit_one.neg)
    rw [← c₁_eq γ_rank hf]
    exact ⟨a,a',⟨E,hE,(hE _ _).trans hv⟩,b⟩
end Arche.Lessons.CharacteristicClasses.LineClasses
