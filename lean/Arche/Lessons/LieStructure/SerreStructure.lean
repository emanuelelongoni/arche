import Arche.Lessons.LieStructure.SerreWeights
import Arche.Lessons.LieStructure.Base

/-! `ring.lie-structure.serre.proof`, step 7: an algebra with Serre's relations, in which the `h_i`
are linearly independent, is semisimple, their span is a largest toral subalgebra, and its root
system is isomorphic to the given one. -/
namespace Arche.Lessons.LieStructure.SerreStructure
open Module LieAlgebra LieAlgebras.Semisimple Shared Toral RootSpaces Roots Triangular
  Presentation SerreIdeal SerreWeights
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A subspace that is stable under commuting operators contains with a sum of common eigenvectors
for different systems of eigenvalues its terms. -/
lemma terms {V ι κ : Type*} [AddCommGroup V] [Module ℂ V] {T : ι → End ℂ V} {c : κ → ι → ℂ}
    (hc : Function.Injective c) {N : Submodule ℂ V} (hN : ∀ t, ∀ x ∈ N, T t x ∈ N) (s : Finset κ) :
    ∀ u : κ → V, (∀ i t, T t (u i) = c i t • u i) → ∑ i ∈ s, u i ∈ N → ∀ i ∈ s, u i ∈ N := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _ _ i hi; simp at hi
  | insert j s hj ih =>
    intro u hu m
    have rest : ∀ i ∈ s, u i ∈ N := by
      intro i hi
      obtain ⟨t, ht⟩ := Function.ne_iff.mp (hc.ne (fun h : i = j => hj (h ▸ hi)))
      have := ih (fun i => (c i t - c j t) • u i)
        (fun i t' => by rw [map_smul, hu, smul_comm]) (by
          have m' := N.sub_mem (hN t _ m) (N.smul_mem (c j t) m)
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hj, hu, sub_self,
            zero_add] at m'
          simpa only [hu, sub_smul] using m') i hi
      exact (N.smul_mem_iff (sub_ne_zero.mpr ht)).mp this
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Finset.sum_insert hj] at m
      exact (N.add_mem_iff_left (N.sum_mem rest)).mp m
    · exact rest i hi

section RootSystem
open RootSystems.Shared
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : Set E} {v : E}
variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {Φ' : Set E'}

/-- A linear bijection of root systems takes simple roots to simple roots of a suitable system. -/
lemma image_simple [FiniteDimensional ℝ E'] (φ : E ≃ₗ[ℝ] E') (hφ : φ '' Φ = Φ')
    (reg : Regular Φ v) : ∃ v', Regular Φ' v' ∧ pos Φ' v' = φ '' pos Φ v ∧
      simple Φ' v' = φ '' simple Φ v := by
  let F : E' →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((innerₛₗ ℝ v) ∘ₗ (φ.symm : E' →ₗ[ℝ] E))
  let v' := (InnerProductSpace.toDual ℝ E').symm F
  have ip (x : E) : ⟪v', φ x⟫ = ⟪v, x⟫ := by
    rw [InnerProductSpace.toDual_symm_apply]
    change ⟪v, φ.symm (φ x)⟫ = _
    rw [LinearEquiv.symm_apply_apply]
  have p : pos Φ' v' = φ '' pos Φ v := by
    ext y
    constructor
    · rintro ⟨hy, h0⟩
      rw [← hφ] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, ⟨hx, by rwa [ip] at h0⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
      exact ⟨hφ ▸ ⟨x, hx, rfl⟩, by rwa [ip]⟩
  refine ⟨v', ?_, p, ?_⟩
  · intro y hy
    rw [← hφ] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [ip]; exact reg x hx
  · ext y
    simp only [RootSystems.Shared.simple, p]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, n⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rintro ⟨β, hβ, γ, hγ, rfl⟩
      exact n ⟨_, ⟨β, hβ, rfl⟩, _, ⟨γ, hγ, rfl⟩, map_add φ β γ⟩
    · rintro ⟨x, ⟨hx, n⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rintro ⟨_, ⟨β, hβ, rfl⟩, _, ⟨γ, hγ, rfl⟩, e⟩
      exact n ⟨β, hβ, γ, hγ, φ.injective (by rw [e, map_add])⟩
end RootSystem

/-- `h_α` is the element of `[L_α, L_(-α)]` at which `α` has the value 2. -/
lemma cow_unique {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {H : LieSubalgebra ℂ L} (hL : NoSolvable L) (hH : IsMaxToral H) {α : Dual ℂ H} {x y : L}
    (hx : x ∈ rootSpace H α) (hy : y ∈ rootSpace H (-α)) {k : H} (hk : ⁅x, y⁆ = (k : L))
    (two : α k = 2) : k = cow hL hH α := by
  rw [lie_opposite hL hH hx hy] at hk
  have e : k = killingForm ℂ L x y • t hL hH α := Subtype.ext hk.symm
  rw [e, map_smul, smul_eq_mul] at two
  have ne : α (t hL hH α) ≠ 0 := fun z => by rw [z, mul_zero] at two; exact two_ne_zero two.symm
  rw [e, cow, ← two, mul_div_cancel_right₀ _ ne]

/-- The root system of `L` with respect to `H`, in the real span of the roots, is isomorphic
to `Φ`. -/
def HasRoots {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {H : LieSubalgebra ℂ L} (hL : NoSolvable L) (hH : IsMaxToral H)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : Set E) : Prop :=
  letI := (core hL hH).toNormedAddCommGroup
  letI : InnerProductSpace ℝ (Roots.E H) := InnerProductSpace.ofCore (core hL hH).toCore
  RootSystems.Shared.Isomorphic Φ {x : Roots.E H | (x : Dual ℂ H) ∈ roots H}

section Structure
open RootSystems.Shared
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → ι → ℤ} {G : Type*} [LieRing G]
  [LieAlgebra ℂ G] {e f h : ι → G}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : Set E} {v : E}
  (rs : IsRootSystem Φ) (reg : Regular Φ v) (a : ι ≃ simple Φ v)
  (hn : ∀ i j, n (a i : E) (a j : E) = C i j)
  (g : Triangular.Rel C e f h) (g4 : Rel4 C e f) (hi : LinearIndependent ℂ h)
include rs reg hn g g4 hi

/-- Step 7: there is no solvable ideal except 0. -/
theorem noSolvable : NoSolvable G := by
  have hC := isCartan rs reg a hn
  have en (i : ι) : e i ≠ 0 := fun z => hi.ne_zero i (by rw [← g.ef, z, zero_lie])
  intro S hS
  by_contra ne
  let A := derivedAbelianOfIdeal S
  have ab : IsLieAbelian A := abelian_derivedAbelianOfIdeal S
  have nA : A ≠ ⊥ := fun b => ne ((abelian_of_solvable_ideal_eq_bot_iff S).mp b)
  have comm {x y : G} (hx : x ∈ A) (hy : y ∈ A) : ⁅x, y⁆ = 0 :=
    congrArg Subtype.val (ab.trivial (⟨x, hx⟩ : A) (⟨y, hy⟩ : A))
  -- no root space lies in the ideal
  have none' (β : E) (hβ : β ∈ Φ) : A.toSubmodule ⊓ Wt h (χ a β) = ⊥ := by
    by_contra nb
    obtain ⟨w, hw, α, hα, rfl⟩ := RootSystems.WeylGroup.root_orbit rs reg hβ
    obtain ⟨i, hi'⟩ := a.surjective ⟨α, hα⟩
    have := (weyl_ideal rs reg a hn g g4 A hw α).mpr nb
    rw [show α = a i by rw [hi'], χ_simple a hn, Wt_simple hC.rows g] at this
    obtain ⟨y, ⟨yA, hy⟩, ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have eA : e i ∈ A := (A.toSubmodule.smul_mem_iff (fun z => ny (by rw [z, zero_smul]))).mp yA
    have hA : h i ∈ A := by
      rw [← g.ef, ← lie_skew]; exact A.neg_mem (A.lie_mem eA)
    have := comm hA eA
    rw [g.he, hC.two, smul_eq_zero] at this
    exact this.elim (by norm_num) (en i)
  -- so the ideal lies in the span of the h_i
  have sub : ∀ x ∈ A, x ∈ Hs h := by
    intro x hx
    obtain ⟨ind, top⟩ := decomposition rs reg a hn g g4
    have m : x ∈ ⨆ o : Option Φ, Wt h (χ a (o.elim 0 Subtype.val)) := by rw [top]; trivial
    obtain ⟨u, hu, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).mp m
    have inj : Function.Injective fun o : Option Φ => χ a (o.elim 0 Subtype.val) := by
      refine (χ_inj rs reg a).comp ?_
      rintro (_ | β) (_ | γ) h
      · rfl
      · exact absurd h.symm (rs.ne_zero γ.2)
      · exact absurd h (rs.ne_zero β.2)
      · exact congrArg some (Subtype.ext h)
    have tm := terms (T := fun j => ad ℂ G (h j)) inj (N := A.toSubmodule)
      (fun j y hy => A.lie_mem hy) u.support u (fun o j => hu o j)
      (by rw [show ∑ i ∈ u.support, u i = x from hs]; exact hx)
    rw [← hs]
    refine Submodule.sum_mem _ fun o ho => ?_
    cases o with
    | none =>
      have := hu none
      change u none ∈ Wt h (χ a 0) at this
      rwa [χ_zero, Wt_zero hC.rows g] at this
    | some β =>
      have : u (some β) ∈ A.toSubmodule ⊓ Wt h (χ a β) := ⟨tm _ ho, hu (some β)⟩
      rw [none' β β.2] at this
      rw [(Submodule.mem_bot ℂ).mp this]; exact Submodule.zero_mem _
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun z => nA ((LieSubmodule.toSubmodule_eq_bot A).mp z))
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (sub x hx)
  apply nx
  have : c = 0 := hC.columns c fun i => by
    have br : ⁅∑ j, c j • h j, e i⁆ = (∑ j, c j * C i j) • e i := by
      rw [sum_lie, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_lie, g.he, smul_smul]
    have m1 : ⁅∑ j, c j • h j, e i⁆ ∈ A := by
      rw [← lie_skew]; exact A.neg_mem (A.lie_mem hx)
    have m2 : ⁅∑ j, c j • h j, e i⁆ ∈ Hs h := sub _ m1
    rw [← Wt_zero hC.rows g] at m2
    have m3 : ⁅∑ j, c j • h j, e i⁆ ∈ Wt h (r C i) := by
      rw [br]; exact Submodule.smul_mem _ _ (g.e_mem i)
    have m4 := none' (a i) (simple_subset (a i).2)
    rw [χ_simple a hn] at m4
    have m5 : ⁅∑ j, c j • h j, e i⁆ ∈ A.toSubmodule ⊓ Wt h (r C i) := ⟨m1, m3⟩
    rw [m4, Submodule.mem_bot, br, smul_eq_zero] at m5
    exact m5.resolve_right (en i)
  rw [this]; simp

omit rs reg hn g4 hi [Fintype ι] [DecidableEq ι] in
omit g in
/-- The span of the `h_i` as a subalgebra: the space of the weight 0. -/
def torus (h : ι → G) : LieSubalgebra ℂ G :=
  { Wt h 0 with lie_mem' := fun {x y} hx hy => by have := lie_Wt hx hy; rwa [add_zero] at this }

omit hi g4 in
/-- Step 7: it is toral and its own centraliser. -/
theorem maxToral [FiniteDimensional ℂ G] : IsMaxToral (torus h) := by
  have hC := isCartan rs reg a hn
  constructor
  · intro x hx0
    have hx : x ∈ Hs h := by rw [← Wt_zero hC.rows g]; exact hx0
    clear hx0
    have act (ψ : ι → ℂ) : ∃ c : ℂ, ∀ y ∈ Wt h ψ, ⁅x, y⁆ = c • y := by
      induction hx using Submodule.span_induction with
      | mem _ hx => obtain ⟨j, rfl⟩ := hx; exact ⟨ψ j, fun y hy => hy j⟩
      | zero => exact ⟨0, fun y _ => by rw [zero_lie, zero_smul]⟩
      | add u w _ _ hu hw =>
        obtain ⟨c, hc⟩ := hu
        obtain ⟨d, hd⟩ := hw
        exact ⟨c + d, fun y hy => by rw [add_lie, hc y hy, hd y hy, add_smul]⟩
      | smul k u _ hu =>
        obtain ⟨c, hc⟩ := hu
        exact ⟨k * c, fun y hy => by rw [smul_lie, hc y hy, mul_smul]⟩
    change ⨆ c : ℂ, (ad ℂ G x).eigenspace c = ⊤
    rw [eq_top_iff, ← sum_Wt g]
    refine iSup_le fun ψ => ?_
    obtain ⟨c, hc⟩ := act ψ
    exact le_iSup_of_le c fun y hy => End.mem_eigenspace_iff.mpr (hc y hy)
  · intro H' hH' le
    refine le_antisymm (fun x hx => ?_) le
    intro j
    rw [commutative hH' (h j) x (le (g.h_mem j)) hx, Pi.zero_apply, zero_smul]

/-- Step 7: the root system is isomorphic to `Φ`. -/
theorem hasRoots [FiniteDimensional ℂ G] (hG : NoSolvable G) (hT : IsMaxToral (torus h)) :
    HasRoots hG hT Φ := by
  have hC := isCartan rs reg a hn
  have en (i : ι) : e i ≠ 0 := fun z => hi.ne_zero i (by rw [← g.ef, z, zero_lie])
  let T := torus h
  let h' : ι → T := fun i => ⟨h i, g.h_mem i⟩
  have li : LinearIndependent ℂ h' := by
    have : LinearIndependent ℂ (T.toSubmodule.subtype ∘ h') := hi
    exact this.of_comp
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range h') := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ Hs h := by rw [← Wt_zero hC.rows g]; exact hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx'
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c, Subtype.ext ?_⟩
    refine Eq.trans ?_ hc
    change T.toSubmodule.subtype (∑ i, c i • h' i) = _
    rw [map_sum]; rfl
  let b : Basis ι ℂ T := Basis.mk li sp
  have hb (i : ι) : b i = h' i := by simp [b]
  -- root spaces and weight spaces
  have space (θ : Dual ℂ T) : rootSpace T θ = Wt h fun j => θ (h' j) := by
    ext y
    refine ⟨fun hy j => hy (h' j), fun hy k => ?_⟩
    let A : T →ₗ[ℂ] G := ((ad ℂ G : G →ₗ[ℂ] End ℂ G).flip y) ∘ₗ T.toSubmodule.subtype
    have : A = LinearMap.toSpanSingleton ℂ G y ∘ₗ θ := b.ext fun j => by
      rw [hb]; exact hy j
    exact LinearMap.congr_fun this k
  let hat : E →ₗ[ℝ] Dual ℂ T :=
    { toFun := fun x => b.constr ℂ (χ a x)
      map_add' := fun x y => by rw [χ_add, map_add]
      map_smul' := fun c x => by rw [χ_smul, map_smul]; rfl }
  have hat_h (x : E) : (fun j => hat x (h' j)) = χ a x := by
    funext j
    rw [← hb]; exact b.constr_basis ℂ _ j
  have hat_inj : Function.Injective hat := fun x y e => χ_inj rs reg a (by rw [← hat_h, ← hat_h, e])
  have rt : roots T = hat '' Φ := by
    ext θ
    constructor
    · rintro ⟨n0, ne⟩
      rw [space] at ne
      obtain ⟨x, hx⟩ := exists_vec a hn g ne
      have e' : θ = hat x := b.ext fun j => by
        rw [hb]; exact congrFun (hx.trans (hat_h x).symm) j
      refine ⟨x, weight_root rs reg a hn g g4 (fun z => n0 ?_) (hx ▸ ne), e'.symm⟩
      rw [e', z, map_zero]
    · rintro ⟨β, hβ, rfl⟩
      refine ⟨fun z => rs.ne_zero hβ (hat_inj (z.trans (map_zero hat).symm)), fun b' => ?_⟩
      have := root_dim rs reg a hn g g4 en hβ
      rw [space, hat_h] at b'
      rw [b', finrank_bot] at this
      exact zero_ne_one this
  let _ := (core hG hT).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Roots.E T) := InnerProductSpace.ofCore (core hG hT).toCore
  let Φ' : Set (Roots.E T) := {x | (x : Dual ℂ T) ∈ roots T}
  obtain ⟨rs', hn'⟩ := rootSystem hG hT
  have : FiniteDimensional ℝ (Roots.E T) := FiniteDimensional.span_of_finite ℝ (roots_finite hT.1)
  have rg : LinearMap.range hat = Roots.E T := by
    rw [Roots.E, rt, Submodule.span_image, rs.span, Submodule.map_top]
  let φ : E ≃ₗ[ℝ] Roots.E T := (LinearEquiv.ofInjective hat hat_inj).trans (LinearEquiv.ofEq _ _ rg)
  have hφ (x : E) : ((φ x : Roots.E T) : Dual ℂ T) = hat x := rfl
  have im : φ '' Φ = Φ' := by
    ext y
    change _ ↔ (y : Dual ℂ T) ∈ roots T
    rw [rt]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, e'⟩; exact ⟨x, hx, Subtype.ext e'⟩
  obtain ⟨v', reg', -, sm⟩ := image_simple φ im reg
  let a' : ι ≃ simple Φ' v' := a.trans ((Equiv.Set.image φ _ φ.injective).trans
    (Set.equivOfEq sm.symm))
  have ha' (i : ι) : (a' i : Roots.E T) = φ (a i) := rfl
  -- the two Cartan matrices agree, since h_j is the element that belongs to α_j
  have cw (j : ι) : h' j = cow hG hT (hat (a j)) := by
    have hx (i : ι) : hat (a i) (h' i) = 2 := by
      rw [congrFun (hat_h _) i, χ_simple a hn]
      simp only [r, hC.two]; norm_num
    refine cow_unique hG hT (x := e j) (y := f j) ?_ ?_ (g.ef j) (hx j)
    · rw [space, hat_h, χ_simple a hn]; exact g.e_mem j
    · rw [space, show (fun i => (-hat (a j)) (h' i)) = -χ a (a j : E) from by
        rw [← hat_h]; rfl, χ_simple a hn]
      exact g.f_mem j
  have mt (i : ι) : (φ (a i) : Dual ℂ T) ∈ roots T := by
    rw [rt]; exact ⟨a i, simple_subset (a i).2, rfl⟩
  have same : RootSystems.CartanMatrix.cartan a = RootSystems.CartanMatrix.cartan a' := by
    funext i j
    have := hn' (φ (a j)) (φ (a i)) (mt j) (mt i)
    rw [hφ, hφ, ← cw, congrFun (hat_h _) j] at this
    change n (a i : E) (a j : E) = n (φ (a i)) (φ (a j))
    simp only [χ] at this
    exact_mod_cast this.symm
  exact ⟨_, RootSystems.CartanMatrix.phi_isIso rs reg rs' reg' a a' same⟩
end Structure

end Arche.Lessons.LieStructure.SerreStructure
