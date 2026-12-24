import Arche.Lessons.Depth.Minimal
import Arche.Lessons.Depth.Depth

namespace Arche.Lessons.Depth.AuslanderBuchsbaum
open IsLocalRing CategoryTheory Abelian
open Arche.Lessons.Depth.SharedB Arche.Lessons.Depth.Shared Arche.Lessons.Depth.Depth
open Arche.Lessons.Depth.Minimal
universe u
variable {R : Type u} [CommRing R] [IsLocalRing R]

section Maps
variable {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- The map `Ext^i(k, A) → Ext^i(k, B)` induced by `f`. -/
noncomputable def push (f : A →ₗ[R] B) (i : ℕ) : ExtK R A i →+ ExtK R B i :=
  (Ext.mk₀ (ModuleCat.ofHom f)).postcomp _ (add_zero i)

lemma push_apply (f : A →ₗ[R] B) (i : ℕ) (c : ExtK R A i) :
    push f i c = c.comp (Ext.mk₀ (ModuleCat.ofHom f)) (add_zero i) := rfl

lemma push_comp (f : A →ₗ[R] B) (g : B →ₗ[R] C) (i : ℕ) (c : ExtK R A i) :
    push (g ∘ₗ f) i c = push g i (push f i c) := by
  simp only [push_apply]
  rw [ModuleCat.ofHom_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]

lemma push_id (i : ℕ) (c : ExtK R A i) : push (LinearMap.id : A →ₗ[R] A) i c = c := by
  rw [push_apply]; exact Ext.comp_mk₀_id c

lemma push_add (f g : A →ₗ[R] B) (i : ℕ) (c : ExtK R A i) :
    push (f + g) i c = push f i c + push g i c := by
  simp only [push_apply]
  rw [ModuleCat.ofHom_add, Ext.mk₀_add, Ext.comp_add]

lemma push_sum {ι : Type*} (s : Finset ι) (f : ι → A →ₗ[R] B) (i : ℕ) (c : ExtK R A i) :
    push (∑ j ∈ s, f j) i c = ∑ j ∈ s, push (f j) i c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := push_add (0 : A →ₗ[R] B) 0 i c
    simp only [add_zero, Finset.sum_empty] at this ⊢
    exact left_eq_add.mp this
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, push_add, ih]

/-- The elements of `𝔪` act as zero on `Ext^i(k, A)`. -/
lemma push_smul {a : R} (ha : a ∈ maximalIdeal R) (f : A →ₗ[R] B) (i : ℕ) (c : ExtK R A i) :
    push (a • f) i c = 0 := by
  have e : a • f = f ∘ₗ (a • LinearMap.id) := by ext x; simp
  rw [e, push_comp, push_apply (a • LinearMap.id)]
  have := killsExt ha c
  rw [show ModuleCat.ofHom (a • (LinearMap.id : A →ₗ[R] A)) = a • 𝟙 (ModuleCat.of R A) from rfl,
    this, map_zero]

/-- A map of free modules given by a matrix with entries in `𝔪` induces zero on `Ext(k, ·)`. -/
lemma push_small [Module.Free R A] [Module.Finite R A] [Module.Free R B] [Module.Finite R B]
    (j : A →ₗ[R] B) (h : LinearMap.range j ≤ maximalIdeal R • (⊤ : Submodule R B)) (i : ℕ)
    (c : ExtK R A i) : push j i c = 0 := by
  let v := Module.finBasis R A
  let w := Module.finBasis R B
  let E (s t) : A →ₗ[R] B := (v.coord s).smulRight (w t)
  have entry (s t) : w.repr (j (v s)) t ∈ maximalIdeal R := coord_small w (h ⟨_, rfl⟩) t
  have e : j = ∑ s, ∑ t, w.repr (j (v s)) t • E s t := by
    refine v.ext fun s => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, E, LinearMap.smulRight_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self]
    rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb.symm])
      (by simp)]
    simp
  rw [e, push_sum]
  exact Finset.sum_eq_zero fun s _ => by
    rw [push_sum]; exact Finset.sum_eq_zero fun t _ => push_smul (entry s t) _ _ _

/-- `Ext^i(k, R^b) = Ext^i(k, R)^b`, in the form that is used. -/
lemma free_vanish [Module.Free R A] [Module.Finite R A] [Nontrivial A] (i : ℕ) :
    Subsingleton (ExtK R A i) ↔ Subsingleton (ExtK R R i) := by
  let v := Module.finBasis R A
  constructor
  · intro h
    obtain ⟨s⟩ := v.index_nonempty
    have e : v.coord s ∘ₗ LinearMap.toSpanSingleton R A (v s) = LinearMap.id := by
      refine LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, LinearMap.id_apply]
    refine ⟨fun a b => ?_⟩
    rw [← push_id i a, ← push_id i b, ← e, push_comp, push_comp,
      Subsingleton.elim (push _ i a) (push _ i b)]
  · intro h
    have e : ∑ s, LinearMap.toSpanSingleton R A (v s) ∘ₗ v.coord s = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      simp
    have z (c : ExtK R A i) : c = 0 := by
      rw [← push_id i c, ← e, push_sum]
      exact Finset.sum_eq_zero fun s _ => by
        rw [push_comp, Subsingleton.elim (push (v.coord s) i c) 0, map_zero]
    exact ⟨fun a b => (z a).trans (z b).symm⟩

lemma free_first [Module.Free R A] [Module.Finite R A] [Nontrivial A] (n : ℕ) :
    First R A n ↔ First R R n := by
  simp only [First, free_vanish (A := A), ← not_subsingleton_iff_nontrivial]

variable {f : B →ₗ[R] C} (hf : Function.Surjective f)

/-- `0 → ker f → B → C → 0`. -/
def seq (f : B →ₗ[R] C) : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk
  (ModuleCat.ofHom (LinearMap.ker f).subtype) (ModuleCat.ofHom f) (by ext x; exact x.2)

omit [IsLocalRing R] in
include hf in
lemma seq_exact : (seq f).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      (LinearMap.exact_subtype_ker_map f)
  · exact (ModuleCat.mono_iff_injective _).mpr (LinearMap.ker f).injective_subtype
  · exact (ModuleCat.epi_iff_surjective _).mpr hf

omit [IsLocalRing R] in
/-- The long exact sequence of a short exact sequence `S`: exactness at the three places. -/
lemma long_general {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (K : ModuleCat.{u} R)
    (i : ℕ) :
    Function.Exact ((Ext.mk₀ S.f).postcomp K (add_zero i)) ((Ext.mk₀ S.g).postcomp K (add_zero i)) ∧
    Function.Exact ((Ext.mk₀ S.g).postcomp K (add_zero i))
      (hS.extClass.postcomp K (rfl : i + 1 = i + 1)) ∧
    Function.Exact (hS.extClass.postcomp K (rfl : i + 1 = i + 1))
      ((Ext.mk₀ S.f).postcomp K (add_zero (i + 1))) := by
  refine ⟨fun c => ⟨Ext.covariant_sequence_exact₂ _ hS c, ?_⟩,
    fun c => ⟨Ext.covariant_sequence_exact₃ _ hS c rfl, ?_⟩,
    fun c => ⟨fun h => Ext.covariant_sequence_exact₁ _ hS c h rfl, ?_⟩⟩
  · rintro ⟨b, rfl⟩
    change (b.comp (Ext.mk₀ S.f) (add_zero i)).comp (Ext.mk₀ S.g) (add_zero i) = 0
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.comp_zero]
  · rintro ⟨b, rfl⟩
    change (b.comp (Ext.mk₀ S.g) (add_zero i)).comp hS.extClass (rfl : i + 1 = i + 1) = 0
    rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  · rintro ⟨b, rfl⟩
    change (b.comp hS.extClass (rfl : i + 1 = i + 1)).comp (Ext.mk₀ S.f) (add_zero (i + 1)) = 0
    rw [Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Ext.comp_zero]

include hf in
/-- The long exact sequence of `0 → ker f → B → C → 0`. -/
lemma long (i : ℕ) : ∃ δ : ExtK R C i →+ ExtK R (LinearMap.ker f) (i + 1),
    Function.Exact (push (LinearMap.ker f).subtype i) (push f i) ∧
    Function.Exact (push f i) δ ∧ Function.Exact δ (push (LinearMap.ker f).subtype (i + 1)) :=
  ⟨_, long_general (seq_exact hf) _ i⟩

/-- `Ext⁰(k, N) → Ext⁰(k, F)` is injective for a submodule `N` of `F`. -/
lemma push_injective (N : Submodule R B) (c : ExtK R N 0) (h : push N.subtype 0 c = 0) : c = 0 := by
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 c
  have m : Mono (ModuleCat.ofHom N.subtype) := (ModuleCat.mono_iff_injective _).mpr N.injective_subtype
  rw [push_apply, Ext.mk₀_comp_mk₀] at h
  have : g ≫ ModuleCat.ofHom N.subtype = 0 :=
    (Ext.mk₀_bijective _ _).1 (h.trans (Ext.mk₀_zero _ _).symm)
  rw [(cancel_mono (ModuleCat.ofHom N.subtype)).mp (this.trans Limits.zero_comp.symm), Ext.mk₀_zero]

end Maps

variable [IsNoetherianRing R]

/-- Steps 1 to 3, by induction on `p = pd M`. -/
lemma formula (p : ℕ) : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Nontrivial M], pd R M = p → p + depth R M = depth R R := by
  induction p with
  | zero =>
    -- Step 1. The module is free.
    intro M _ _ _ _ h
    have := pd_zero.mp h.le
    have := freeOfProjective (R := R) (M := M)
    rw [zero_add]
    exact ((free_first _).mp first_depth).unique first_depth
  | succ p ih =>
    intro M _ _ _ _ h
    obtain ⟨F, hF⟩ := existsMinimal (R := R) (M := M)
    have := hF.free 0
    have := hF.finite 0
    have np : ¬ Module.Projective R M := fun pr => by
      have := h ▸ pd_zero.mpr pr
      norm_cast at this
    let N := LinearMap.ker F.ε
    have pdN : pd R N = p := by
      have e := (seq_exact F.surj).projectiveDimension_X₃_eq_succ_of_not_projective
        ((IsProjective.iff_projective (F.X 0)).mp inferInstance)
        (fun k => np ((IsProjective.iff_projective M).mpr k))
      have e' : ((p + 1 : ℕ) : WithBot ℕ∞) = pd R N + 1 := h.symm.trans e
      rw [Nat.cast_succ, ENat.WithBot.add_one_cancel] at e'
      exact e'.symm
    have : Nontrivial N := by
      by_contra k
      rw [not_nontrivial_iff_subsingleton] at k
      have := (projectiveDimension_eq_bot_iff (ModuleCat.of R N)).mpr
        (ModuleCat.isZero_iff_subsingleton.mpr k)
      rw [pd, this] at pdN
      cases pdN
    have : Nontrivial (F.X 0) := (LinearMap.ker F.ε).injective_subtype.nontrivial
    have fF := (free_first (R := R) (A := F.X 0) _).mpr first_depth
    have s := ih N pdN
    have fN := first_depth (R := R) (M := N)
    have zero {i} (h : i < depth R R) (c : ExtK R (F.X 0) i) : c = 0 :=
      have := fF.1 i h; Subsingleton.elim _ _
    cases p with
    | zero =>
      -- Step 2. The kernel is free, and the map to `F₀` induces zero.
      have := pd_zero.mp pdN.le
      have := freeOfProjective (R := R) (M := N)
      have small : LinearMap.range N.subtype ≤ maximalIdeal R • (⊤ : Submodule R (F.X 0)) := by
        rw [Submodule.range_subtype]; exact F.exact₀.linearMap_ker_eq.trans_le (hF.small 0)
      have push0 (i) (c : ExtK R N i) : push N.subtype i c = 0 := push_small _ small i c
      rw [zero_add] at s
      have pos : depth R R ≠ 0 := fun t => by
        rw [s, t] at fN
        have := fN.2
        obtain ⟨c, hc⟩ := exists_ne (0 : ExtK R N 0)
        exact hc (push_injective N c (push0 0 c))
      obtain ⟨t, ht⟩ : ∃ t, depth R R = t + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero pos).symm⟩
      have first : First R M t := by
        constructor
        · intro i hi
          obtain ⟨δ, e₁, e₂, e₃⟩ := long F.surj i
          have := fN.1 (i + 1) (by omega)
          have z (c : ExtK R M i) : c = 0 := by
            obtain ⟨b, rfl⟩ := (e₂ c).mp (Subsingleton.elim (α := ExtK R N (i + 1)) _ _)
            rw [zero (by omega) b, map_zero]
          exact ⟨fun a b => (z a).trans (z b).symm⟩
        · obtain ⟨δ, e₁, e₂, e₃⟩ := long F.surj t
          have n : Nontrivial (ExtK R N (t + 1)) := by rw [← ht, ← s]; exact fN.2
          obtain ⟨c, hc⟩ := exists_ne (0 : ExtK R N (t + 1))
          obtain ⟨b, rfl⟩ := (e₃ c).mp (push0 _ c)
          exact ⟨b, 0, fun e => hc (by rw [e, map_zero])⟩
      have := first.unique first_depth
      omega
    | succ q =>
      -- Step 3. Now `depth N < depth R`, and `Ext^i(k, M) = Ext^(i+1)(k, N)` below `depth N`.
      have pos : depth R N ≠ 0 := fun t => by
        obtain ⟨z, hz, k⟩ := depth_eq_zero_iff.mp t
        have : depth R (F.X 0) = 0 := depth_eq_zero_iff.mpr
          ⟨z, fun e => hz (Subtype.ext e), fun a ha => congrArg Subtype.val (k a ha)⟩
        have := fF.unique first_depth
        omega
      obtain ⟨t, ht⟩ : ∃ t, depth R N = t + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero pos).symm⟩
      have first : First R M t := by
        constructor
        · intro i hi
          obtain ⟨δ, e₁, e₂, e₃⟩ := long F.surj i
          have := fN.1 (i + 1) (by omega)
          have z (c : ExtK R M i) : c = 0 := by
            obtain ⟨b, rfl⟩ := (e₂ c).mp (Subsingleton.elim (α := ExtK R N (i + 1)) _ _)
            rw [zero (by omega) b, map_zero]
          exact ⟨fun a b => (z a).trans (z b).symm⟩
        · obtain ⟨δ, e₁, e₂, e₃⟩ := long F.surj t
          have n : Nontrivial (ExtK R N (t + 1)) := by rw [← ht]; exact fN.2
          obtain ⟨c, hc⟩ := exists_ne (0 : ExtK R N (t + 1))
          obtain ⟨b, rfl⟩ := (e₃ c).mp (zero (by omega) _)
          exact ⟨b, 0, fun e => hc (by rw [e, map_zero])⟩
      have := first.unique first_depth
      omega

/-- ring.depth.auslander-buchsbaum.proof: the formula of Auslander and Buchsbaum, and its two
consequences. -/
theorem auslanderBuchsbaum (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Nontrivial M] (h : pd R M ≠ ⊤) :
    pd R M + depth R M = depth R R ∧ pd R M ≤ depth R R ∧
      (depth R R = 0 → Module.Free R M) := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ, pd R M = p := by
    rcases e : pd R M with _ | _ | p
    · exact (not_subsingleton M (ModuleCat.isZero_iff_subsingleton.mp
        ((projectiveDimension_eq_bot_iff _).mp e))).elim
    · exact (h e).elim
    · exact ⟨p, rfl⟩
  have f := formula p M hp
  rw [hp]
  refine ⟨by exact_mod_cast f, by exact_mod_cast (by omega : p ≤ depth R R), fun z => ?_⟩
  have : p = 0 := by omega
  subst this
  have := pd_zero.mp hp.le
  exact freeOfProjective

end Arche.Lessons.Depth.AuslanderBuchsbaum
