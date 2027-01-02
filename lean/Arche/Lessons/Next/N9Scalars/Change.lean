import Arche.Lessons.Next.N9Scalars.Shared
import Arche.Lessons.First.W6Modules.Presented
import Arche.Lessons.First.W6Modules.QuotientRing

/-! Extension of scalars `S ⊗_R M` along a ring homomorphism `f : R → S` (mod.scalars.change).
The rings need not commute. A left `S`-module `N` is a left `R`-module by `r n = f(r) n`, and so an
`R`-linear map `M → N` is an additive map `g` with `g(r m) = f(r) g(m)`: in Mathlib `M →ₛₗ[f] N`. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.Change

open MulOpposite
open Arche.Lessons.Modules.TensorHom (Tensor)
open Arche.Lessons.Modules.FreeCoordinates (combination Generates combination_unit
  agree_of_generates map_combination)
open Arche.Lessons.First.W6Modules.Presented (relations presented fromFree fromFree_e
  fromFree_apply fromFree_ker fromFree_surjective)
open Arche.Lessons.First.W6Modules.QuotientRing (product Compatible exists_iff quotient_killed)
open Shared

noncomputable section

universe u v w t

variable {R : Type u} [Ring R] {S : Type v} [Ring S] (f : R →+* S)
  {M : Type w} [AddCommGroup M] [Module R M]

/-- `S` as a right `R`-module by `s · r = s f(r)`. -/
def Along (_ : R →+* S) : Type v := S

instance : AddCommGroup (Along f) := inferInstanceAs (AddCommGroup S)

instance : Module Rᵐᵒᵖ (Along f) := Module.compHom S (RingHom.op f)

/-- The action in `Along f` is `s · r = s f(r)`. -/
theorem along_smul (s : S) (r : R) : (op r • (show Along f from s) : Along f) = s * f r := rfl

variable (M) in
/-- `S ⊗_R M`. -/
abbrev Extended := Tensor R (Along f) M

/-- The pure tensor `s ⊗ m` of `S ⊗_R M`. -/
def el (s : S) (m : M) : Extended f M := tens R (show Along f from s) m

theorem add_el (s t : S) (m : M) : el f (s + t) m = el f s m + el f t m := add_tens _ _ _

theorem el_add (s : S) (m n : M) : el f s (m + n) = el f s m + el f s n := tens_add _ _ _

theorem el_zero (s : S) : el f s (0 : M) = 0 := tens_zero _

/-- `s f(r) ⊗ m = s ⊗ r m`. -/
theorem el_balance (s : S) (r : R) (m : M) : el f (s * f r) m = el f s (r • m) :=
  balance (show Along f from s) r m

variable {f} in
/-- Two additive maps that agree at all `s ⊗ m` are equal. -/
theorem el_ext {A : Type*} [AddCommGroup A] {F G : Extended f M →+ A}
    (h : ∀ (s : S) (m : M), F (el f s m) = G (el f s m)) : F = G := tensor_ext h

variable {f} in
/-- The `s ⊗ m` generate `S ⊗_R M`. -/
theorem el_induction {motive : Extended f M → Prop} (x : Extended f M)
    (pure : ∀ (s : S) (m : M), motive (el f s m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := tens_induction x pure add

/-- A balanced map `β : S × M → A` gives an additive map with `s ⊗ m ↦ β(s, m)`. -/
def fromPairs {A : Type*} [AddCommGroup A] (β : S → M → A)
    (left : ∀ s t m, β (s + t) m = β s m + β t m) (right : ∀ s m n, β s (m + n) = β s m + β s n)
    (balance : ∀ s (r : R) m, β (s * f r) m = β s (r • m)) : Extended f M →+ A :=
  lift (P := Along f) β left right balance

theorem fromPairs_el {A : Type*} [AddCommGroup A] (β : S → M → A) (h₁ h₂)
    (h₃ : ∀ s (r : R) m, β (s * f r) m = β s (r • m)) (s : S) (m : M) :
    fromPairs f β h₁ h₂ h₃ (el f s m) = β s m := lift_tens (P := Along f) β h₁ h₂ h₃ s m

/-! ### Step 1 -/

/-- Step 1. The additive map `λ_s` with `s' ⊗ m ↦ (s s') ⊗ m`. The map on pairs is balanced, since
`s s' f(r) ⊗ m = s s' ⊗ r m`. -/
def lam (s : S) : Extended f M →+ Extended f M :=
  fromPairs f (fun s' m => el f (s * s') m)
    (fun a b m => by rw [mul_add, add_el])
    (fun a m n => el_add f _ m n)
    (fun a r m => by rw [← mul_assoc, el_balance])

theorem lam_el (s s' : S) (m : M) : lam f s (el f s' m) = el f (s * s') m :=
  fromPairs_el f _ _ _ _ s' m

/-- Step 1. The laws of the action hold at the pure tensors. -/
instance extendedModule : Module S (Extended f M) where
  smul s x := lam f s x
  smul_zero s := map_zero (lam f s)
  smul_add s := map_add (lam f s)
  one_smul x := by
    have h : lam f (1 : S) = AddMonoidHom.id (Extended f M) := el_ext fun s m => by
      rw [lam_el, one_mul, AddMonoidHom.id_apply]
    exact DFunLike.congr_fun h x
  mul_smul s s' x := by
    have h : lam f (s * s') = (lam f s).comp (lam f s' : Extended f M →+ _) := el_ext fun a m => by
      rw [AddMonoidHom.comp_apply, lam_el, lam_el, lam_el, mul_assoc]
    exact DFunLike.congr_fun h x
  add_smul s s' x := by
    have h : lam f (s + s') = (lam f s + lam f s' : Extended f M →+ _) := el_ext fun a m => by
      rw [AddMonoidHom.add_apply, lam_el, lam_el, lam_el, add_mul, add_el]
    exact DFunLike.congr_fun h x
  zero_smul x := by
    have h : lam f (0 : S) = (0 : Extended f M →+ _) := el_ext fun a m => by
      rw [lam_el, zero_mul, AddMonoidHom.zero_apply]
      exact zero_tens m
    exact DFunLike.congr_fun h x

theorem smul_el (s s' : S) (m : M) : s • el f s' m = el f (s * s') m := lam_el f s s' m

/-- `s ⊗ m = s (1 ⊗ m)`. -/
theorem el_eq (s : S) (m : M) : el f s m = s • el f 1 m := by rw [smul_el, mul_one]

/-! ### Step 2 -/

section
variable {N : Type*} [AddCommGroup N] [Module S N]

variable {f} in
/-- Step 2. The `S`-linear map `G` with `G(s ⊗ m) = s g(m)`. -/
def extendMap (g : M →ₛₗ[f] N) : Extended f M →ₗ[S] N :=
  let G : Extended f M →+ N := fromPairs f (fun s m => s • g m)
    (fun a b m => add_smul a b (g m))
    (fun a m n => by rw [map_add, smul_add])
    (fun a r m => by rw [mul_smul, ← map_smulₛₗ])
  { G with
    map_smul' := fun s x => by
      change G (s • x) = s • G x
      induction x using el_induction with
      | pure a m => rw [smul_el, fromPairs_el, fromPairs_el, mul_smul]
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }

variable {f} in
theorem extendMap_el (g : M →ₛₗ[f] N) (s : S) (m : M) : extendMap g (el f s m) = s • g m :=
  fromPairs_el f _ _ _ _ s m

variable {f} in
/-- Step 2. There is at most one `G`, since `G(s ⊗ m) = s G(1 ⊗ m)`. -/
theorem linear_ext {G G' : Extended f M →ₗ[S] N} (h : ∀ m, G (el f 1 m) = G' (el f 1 m)) :
    G = G' := by
  have e : G.toAddMonoidHom = G'.toAddMonoidHom := el_ext fun s m => by
    change G (el f s m) = G' (el f s m)
    rw [el_eq, map_smul, map_smul, h]
  exact LinearMap.ext fun x => DFunLike.congr_fun e x

variable {f} in
/-- Step 2. Exactly one extension. -/
theorem extension (g : M →ₛₗ[f] N) : ∃! G : Extended f M →ₗ[S] N, ∀ m, G (el f 1 m) = g m := by
  have h (m : M) : extendMap g (el f 1 m) = g m := by rw [extendMap_el, one_smul]
  exact ⟨extendMap g, h, fun G' h' => linear_ext fun m => (h' m).trans (h m).symm⟩

end

/-! ### Step 3 -/

section
variable {I : Type t}

/-- The family `(f(c_i))`. -/
def mapped (c : I →₀ R) : I →₀ S := c.mapRange f (map_zero f)

/-- `∑ f(c_i) z_i`, computed over the support of `c`. -/
theorem combination_mapped {N : Type*} [AddCommGroup N] [Module S N] (z : I → N) (c : I →₀ R) :
    combination z (mapped f c) = c.sum fun i r => f r • z i :=
  Finsupp.sum_mapRange_index fun _ => zero_smul S _

/-- `1 ⊗ ∑ c_i x_i = ∑ f(c_i) (1 ⊗ x_i)`. -/
theorem el_combination (x : I → M) (c : I →₀ R) :
    el f 1 (combination x c) = combination (fun i => el f 1 (x i)) (mapped f c) := by
  rw [combination_mapped]
  refine (tens_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  change el f 1 (c i • x i) = f (c i) • el f 1 (x i)
  rw [smul_el, ← el_balance, one_mul, mul_one]

/-- Step 3. The `1 ⊗ x_i` generate, because `s ⊗ ∑ r_i x_i = ∑ s f(r_i) (1 ⊗ x_i)`. -/
theorem generate {x : I → M} (hx : Generates R x) : Generates S fun i => el f 1 (x i) := by
  intro z
  suffices z ∈ LinearMap.range (fromFree (R := S) fun i => el f 1 (x i)) by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, (fromFree_apply _ c).symm.trans hc⟩
  induction z using el_induction with
  | pure s m =>
    obtain ⟨c, rfl⟩ := hx m
    refine ⟨s • mapped f c, ?_⟩
    rw [map_smul, fromFree_apply, ← el_combination]
    exact (el_eq f _ _).symm
  | add a b ha hb => exact add_mem ha hb

variable (I) in
/-- Step 3. The submodule of `S^(I)` generated by the families `(f(c_i))`. -/
def imposed (K₀ : Set (I →₀ R)) : Submodule S (I →₀ S) := Submodule.span S (mapped f '' K₀)

/-- Step 3. With `N = S^(I) / imposed` there are inverse isomorphisms between `N` and `S ⊗_R M`
that match the class `y_i` of the `i`-th basis element with `1 ⊗ x_i`. -/
theorem presentation {x : I → M} (hx : Generates R x) (K₀ : Set (I →₀ R))
    (hK : Submodule.span R K₀ = relations R x) :
    ∃ E : ((I →₀ S) ⧸ imposed f I K₀) ≃ₗ[S] Extended f M,
      ∀ d, E (Submodule.Quotient.mk d) = combination (fun i => el f 1 (x i)) d := by
  let y : I → (I →₀ S) ⧸ imposed f I K₀ := fun i => (imposed f I K₀).mkQ (Finsupp.single i 1)
  have mk_eq (d : I →₀ S) : (imposed f I K₀).mkQ d = combination y d := by
    conv_lhs => rw [← Arche.Lessons.First.W6Modules.Presented.combination_e d]
    exact map_combination (b := Arche.Lessons.First.W6Modules.Presented.e S I) _ d
  -- in `N` we have `∑ c_i y_i = ∑ f(c_i) y_i = 0` for `c ∈ K₀`
  let _ : Module R ((I →₀ S) ⧸ imposed f I K₀) := Module.compHom _ f
  have kills : ∀ c ∈ K₀, combination (R := R) y c = 0 := fun c hc => by
    change (c.sum fun i r => f r • y i) = 0
    rw [← combination_mapped, ← mk_eq]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨c, hc, rfl⟩)
  -- mod.first.presented gives `g`, Step 2 gives `G`
  obtain ⟨g, hg⟩ := (((presented R M).1 x hx).2 _ y).2.2 K₀ hK |>.mpr kills
  let g' : M →ₛₗ[f] (I →₀ S) ⧸ imposed f I K₀ :=
    { toFun := g, map_add' := map_add g, map_smul' := fun r m => map_smul g r m }
  let G := extendMap g'
  have hG (i : I) : G (el f 1 (x i)) = y i := by
    refine (extendMap_el g' 1 (x i)).trans ?_
    rw [one_smul]; exact hg i
  -- the other direction
  let H : ((I →₀ S) ⧸ imposed f I K₀) →ₗ[S] Extended f M :=
    (imposed f I K₀).liftQ (fromFree fun i => el f 1 (x i)) <| Submodule.span_le.mpr <| by
      rintro _ ⟨c, hc, rfl⟩
      have h0 : combination x c = 0 :=
        (show c ∈ relations R x from hK ▸ Submodule.subset_span hc)
      change fromFree _ _ = 0
      rw [fromFree_apply, ← el_combination, h0, el_zero]
  have hH (i : I) : H (y i) = el f 1 (x i) := fromFree_e _ i
  have ygen : Generates S y := fun z => by
    obtain ⟨d, rfl⟩ := (imposed f I K₀).mkQ_surjective z
    exact ⟨d, (mk_eq d).symm⟩
  have GH : G ∘ₗ H = LinearMap.id := agree_of_generates ygen _ _ fun i => by
    rw [LinearMap.comp_apply, hH, hG, LinearMap.id_apply]
  have HG : H ∘ₗ G = LinearMap.id := agree_of_generates (generate f hx) _ _ fun i => by
    rw [LinearMap.comp_apply, hG, hH, LinearMap.id_apply]
  exact ⟨LinearEquiv.ofLinearMap H G HG GH, fun d => fromFree_apply _ d⟩

/-- Step 3, part (b). The kernel of `S^(I) → S ⊗_R M` is generated by the families `(f(c_i))`. -/
theorem relations_generated {x : I → M} (hx : Generates R x) (K₀ : Set (I →₀ R))
    (hK : Submodule.span R K₀ = relations R x) :
    Submodule.span S (mapped f '' K₀) = relations S fun i => el f 1 (x i) := by
  obtain ⟨E, hE⟩ := presentation f hx K₀ hK
  ext d
  change d ∈ imposed f I K₀ ↔ combination _ d = 0
  rw [← hE, E.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]

end

/-! ### Step 4 -/

section
variable (J : Ideal R) [J.IsTwoSided]

/-- Step 4. For `S = R/J` the map `(r + J) ⊗ m ↦ r m + J M` is an isomorphism of `R/J`-modules. -/
theorem quotient_case (s : Module (R ⧸ J) (M ⧸ product J M))
    (hs : Compatible J (M ⧸ product J M) inferInstance s) :
    ∃ E : Extended (Ideal.Quotient.mk J) M ≃ₗ[R ⧸ J] M ⧸ product J M,
      ∀ (r : R) (m : M), E (el _ (Ideal.Quotient.mk J r) m) = Submodule.Quotient.mk (r • m) := by
  have act (r : R) (z : M ⧸ product J M) : Ideal.Quotient.mk J r • z = r • z := hs r z
  -- the projection `g`, and `G` from Step 2
  let g : M →ₛₗ[Ideal.Quotient.mk J] M ⧸ product J M :=
    { toFun := (product J M).mkQ, map_add' := map_add _
      map_smul' := fun r m => by rw [act, map_smul] }
  have hG (r : R) (m : M) : extendMap g (el _ (Ideal.Quotient.mk J r) m) =
      Submodule.Quotient.mk (r • m) :=
    (extendMap_el g _ m).trans ((act r _).trans (map_smul (product J M).mkQ r m).symm)
  -- the other direction
  let h : M →+ Extended (Ideal.Quotient.mk J) M := AddMonoidHom.mk' (el _ 1) (el_add _ 1)
  have shift (r : R) (m : M) : el (Ideal.Quotient.mk J) 1 (r • m) =
      el _ (Ideal.Quotient.mk J r) m := by rw [← el_balance, one_mul]
  have dies : (product J M).toAddSubgroup ≤ h.ker := by
    intro z hz
    change el _ 1 z = 0
    have hz' : z ∈ Submodule.span R {x | ∃ a ∈ J, ∃ m : M, x = a • m} := hz
    clear hz
    induction hz' using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, ha, m, rfl⟩ := hw
      rw [shift, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact zero_tens m
    | zero => exact el_zero _ _
    | add a b ha hb iha ihb => rw [el_add, iha, ihb, add_zero]
    | smul r a ha ih => rw [shift, el_eq, ih, smul_zero]
  let H : M ⧸ product J M →+ Extended (Ideal.Quotient.mk J) M :=
    QuotientAddGroup.lift (product J M).toAddSubgroup h dies
  have hH (m : M) : H (Submodule.Quotient.mk m) = el _ 1 m := rfl
  have HG : H.comp (extendMap g).toAddMonoidHom = AddMonoidHom.id _ := el_ext fun s m => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    change H (extendMap g (el _ (Ideal.Quotient.mk J r) m)) = el _ (Ideal.Quotient.mk J r) m
    rw [hG, hH, shift]
  have GH (z) : extendMap g (H z) = z := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [hH, ← map_one (Ideal.Quotient.mk J), hG, one_smul]
  exact ⟨{ extendMap g with
    invFun := H, left_inv := fun x => DFunLike.congr_fun HG x, right_inv := GH }, hG⟩

end

/-- mod.scalars.change.proof, parts (a) to (c), for a homomorphism `f : R → S` of rings with `1`
that need not commute.
(a) `S ⊗_R M` is a left `S`-module (`extendedModule`) with `s (s' ⊗ m) = (s s') ⊗ m`, and each
`R`-linear `g : M → N` into an `S`-module has exactly one `S`-linear extension.
(b) Generators `x_i` of `M` and generators of their relations give those of `S ⊗_R M`.
(c) `(R/J) ⊗_R M ≅ M/JM`, where `M/JM` carries its `R/J`-module structure. -/
theorem change :
    ((∀ (s s' : S) (m : M), s • el f s' m = el f (s * s') m) ∧
      ∀ (N : Type t) [AddCommGroup N] [Module S N] (g : M →ₛₗ[f] N),
        ∃! G : Extended f M →ₗ[S] N, ∀ m, G (el f 1 m) = g m) ∧
    (∀ {I : Type t} (x : I → M) (K₀ : Set (I →₀ R)), Generates R x →
      Submodule.span R K₀ = relations R x →
      Generates S (fun i => el f 1 (x i)) ∧
      Submodule.span S ((fun c : I →₀ R => c.mapRange f (map_zero f)) '' K₀) =
        relations S fun i => el f 1 (x i)) ∧
    (∀ (J : Ideal R) [J.IsTwoSided],
      ∃ s : Module (R ⧸ J) (M ⧸ product J M),
        Compatible J (M ⧸ product J M) inferInstance s ∧
        ∃ E : Extended (Ideal.Quotient.mk J) M ≃ₗ[R ⧸ J] M ⧸ product J M,
          ∀ (r : R) (m : M),
            E (el _ (Ideal.Quotient.mk J r) m) = Submodule.Quotient.mk (r • m)) :=
  ⟨⟨smul_el f, fun _ _ _ g => extension g⟩,
    fun _ K₀ hx hK => ⟨generate f hx, relations_generated f hx K₀ hK⟩,
    fun J _ => by
      obtain ⟨s, hs⟩ := (exists_iff J _).mpr (quotient_killed J M)
      exact ⟨s, hs, quotient_case J s hs⟩⟩

end

end Arche.Lessons.Next.N9Scalars.Change
