import Arche.Lessons.LieStructure.Roots
import Arche.Lessons.RootSystems.Simple

/-! Simple and positive roots of a semisimple Lie algebra, and the elements `e_i`, `f_i`, `h_i`
(`ring.lie-structure.serre.proof`, step 1, and the choices of `ring.lie-structure.highest-weight`). -/
namespace Arche.Lessons.LieStructure.Base
open Module LieAlgebra LieAlgebras.Semisimple Shared Toral RootSpaces Roots
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
variable {ι : Type} [Fintype ι]

/-- `a` numbers the simple roots and `P` is the set of the positive roots, in the sense of
`grp.root-systems.simple`: they belong to a regular vector `v` of the real span of the roots. -/
def IsSimpleSystem (hL : NoSolvable L) (hH : IsMaxToral H) (a : ι → Dual ℂ H) (P : Set (Dual ℂ H)) :
    Prop :=
  letI := (core hL hH).toNormedAddCommGroup
  letI : InnerProductSpace ℝ (E H) := InnerProductSpace.ofCore (core hL hH).toCore
  let Φ : Set (E H) := {x | (x : Dual ℂ H) ∈ roots H}
  ∃ v : E H, RootSystems.Shared.Regular Φ v ∧ P = Subtype.val '' RootSystems.Shared.pos Φ v ∧
    Function.Injective a ∧ Set.range a = Subtype.val '' RootSystems.Shared.simple Φ v

/-- What is used of the simple and the positive roots. -/
structure IsBase (a : ι → Dual ℂ H) (P : Set (Dual ℂ H)) : Prop where
  mem : ∀ i, a i ∈ P
  sub : P ⊆ roots H
  indep : LinearIndependent ℂ a
  span : Submodule.span ℂ (Set.range a) = ⊤
  coord : ∀ β ∈ P, ∃ k : ι → ℕ, β = ∑ i, k i • a i
  sign : ∀ β ∈ roots H, β ∈ P ∨ -β ∈ P
  step : ∀ β ∈ P, (∃ i, β = a i) ∨ ∃ i, β - a i ∈ P

theorem isBase {hL : NoSolvable L} {hH : IsMaxToral H} {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}
    (h : IsSimpleSystem hL hH a P) : IsBase a P := by
  let _ := (core hL hH).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (E H) := InnerProductSpace.ofCore (core hL hH).toCore
  let Φ : Set (E H) := {x | (x : Dual ℂ H) ∈ roots H}
  have rs : RootSystems.Shared.IsRootSystem Φ := (rootSystem hL hH).1
  obtain ⟨v, reg, rfl, inj, ran⟩ := h
  have val (x : E H) (hx : x ∈ RootSystems.Shared.simple Φ v) : ∃ i, (x : Dual ℂ H) = a i := by
    have : (x : Dual ℂ H) ∈ Set.range a := ran ▸ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi.symm⟩
  have back (i : ι) : ∃ x ∈ RootSystems.Shared.simple Φ v, (x : Dual ℂ H) = a i := by
    have : a i ∈ Subtype.val '' RootSystems.Shared.simple Φ v := ran ▸ ⟨i, rfl⟩
    exact this
  have coord (β : Dual ℂ H) (hβ : β ∈ Subtype.val '' RootSystems.Shared.pos Φ v) :
      ∃ k : ι → ℕ, β = ∑ i, k i • a i := by
    classical
    obtain ⟨b, hb, rfl⟩ := hβ
    obtain ⟨m, hm, rfl⟩ := RootSystems.Simple.sum_of_simple rs hb
    clear hb
    induction m using Multiset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | cons c m ih =>
      obtain ⟨k, hk⟩ := ih fun α hα => hm α (Multiset.mem_cons_of_mem hα)
      obtain ⟨i, hi⟩ := val c (hm c (Multiset.mem_cons_self c m))
      refine ⟨k + Pi.single i 1, ?_⟩
      rw [Multiset.sum_cons, Submodule.coe_add, hk, hi]
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [add_comm (a i)]
      simp [Pi.single_apply, ite_smul]
  have sign (β : Dual ℂ H) (hβ : β ∈ roots H) : β ∈ Subtype.val '' RootSystems.Shared.pos Φ v ∨
      -β ∈ Subtype.val '' RootSystems.Shared.pos Φ v := by
    let b : E H := ⟨β, Submodule.subset_span hβ⟩
    rcases rs.pos_or_neg reg (show b ∈ Φ from hβ) with h | h
    · exact .inl ⟨b, h, rfl⟩
    · exact .inr ⟨-b, h, rfl⟩
  have span : Submodule.span ℂ (Set.range a) = ⊤ := by
    rw [eq_top_iff, ← span_roots hL hH, Submodule.span_le]
    have pos (β : Dual ℂ H) (hβ : β ∈ Subtype.val '' RootSystems.Shared.pos Φ v) :
        β ∈ Submodule.span ℂ (Set.range a) := by
      obtain ⟨k, rfl⟩ := coord β hβ
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩)
    intro β hβ
    rcases sign β hβ with h | h
    · exact pos β h
    · have := Submodule.neg_mem _ (pos _ h)
      rwa [neg_neg] at this
  have card : Fintype.card ι = finrank ℂ (Dual ℂ H) := by
    let e : ι ≃ RootSystems.Shared.simple Φ v := Equiv.ofBijective
      (fun i => ⟨(back i).choose, (back i).choose_spec.1⟩)
      ⟨fun i j h => inj (by
          have := congrArg (fun x : RootSystems.Shared.simple Φ v => ((x : E H) : Dual ℂ H)) h
          simp only at this
          rwa [(back i).choose_spec.2, (back j).choose_spec.2] at this),
        fun x => by
          obtain ⟨i, hi⟩ := val x x.2
          exact ⟨i, Subtype.ext (Subtype.ext ((back i).choose_spec.2.trans hi.symm))⟩⟩
    rw [Subspace.dual_finrank_eq, ← dimension hL hH,
      ← finrank_eq_card_basis ((RootSystems.Simple.basis rs reg).reindex e.symm)]
  refine ⟨fun i => ?_, ?_, linearIndependent_of_top_le_span_of_card_eq_finrank span.ge card, span,
    coord, sign, ?_⟩
  · obtain ⟨x, hx, e⟩ := back i
    exact ⟨x, hx.1, e⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact hb.1
  · rintro _ ⟨b, hb, rfl⟩
    by_cases s : b ∈ RootSystems.Shared.simple Φ v
    · exact .inl (val b s)
    · obtain ⟨c, hc, h⟩ := RootSystems.Simple.exists_sub rs reg hb s
      obtain ⟨i, hi⟩ := val c hc
      exact .inr ⟨i, b - c, h, by rw [← hi]; rfl⟩

/-- There are simple roots. -/
theorem exists_system (hL : NoSolvable L) (hH : IsMaxToral H) :
    ∃ (r : ℕ) (a : Fin r → Dual ℂ H) (P : Set (Dual ℂ H)), IsSimpleSystem hL hH a P := by
  let _ := (core hL hH).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (E H) := InnerProductSpace.ofCore (core hL hH).toCore
  let Φ : Set (E H) := {x | (x : Dual ℂ H) ∈ roots H}
  have rs : RootSystems.Shared.IsRootSystem Φ := (rootSystem hL hH).1
  obtain ⟨v, reg⟩ := rs.exists_regular
  let _ := (RootSystems.Simple.finite_simple (v := v) rs).fintype
  let e := Fintype.equivFin (RootSystems.Shared.simple Φ v)
  refine ⟨_, fun i => ((e.symm i : E H) : Dual ℂ H), _, v, reg, rfl, ?_, ?_⟩
  · exact Subtype.val_injective.comp (Subtype.val_injective.comp e.symm.injective)
  · ext β
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, (e.symm i).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨e ⟨x, hx⟩, by simp⟩

/-- Generators: `e_i ≠ 0` in `L_(α_i)`, `f_i` in `L_(-α_i)` and `[e_i, f_i] = h_i`. -/
structure IsGen (a : ι → Dual ℂ H) (h : ι → H) (e f : ι → L) : Prop where
  he : ∀ i, e i ∈ rootSpace H (a i)
  hf : ∀ i, f i ∈ rootSpace H (-a i)
  ne : ∀ i, e i ≠ 0
  ef : ∀ i, ⁅e i, f i⁆ = (h i : L)

theorem exists_gen (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}
    (hb : IsBase a P) : ∃ e f : ι → L, IsGen a (fun i => cow hL hH (a i)) e f := by
  have (i : ι) : ∃ e f : L, e ∈ rootSpace H (a i) ∧ e ≠ 0 ∧ f ∈ rootSpace H (-a i) ∧
      ⁅e, f⁆ = (cow hL hH (a i) : L) := by
    obtain ⟨e, he, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hb.sub (hb.mem i)).2
    obtain ⟨f, hf, r, -, -⟩ := triple hL hH (hb.sub (hb.mem i)) he ne
    exact ⟨e, f, he, ne, hf, r⟩
  choose e f he ne hf r using this
  exact ⟨e, f, he, hf, ne, r⟩

namespace IsBase
omit [FiniteDimensional ℂ L]
variable {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)} (hb : IsBase a P)
include hb

lemma injective : Function.Injective fun k : ι → ℕ => ∑ i, k i • a i := by
  intro k l h
  have : ∑ i, ((k i : ℂ) - l i) • a i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul]
    exact sub_eq_zero.mpr h
  funext i
  have := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hb.indep _ this i)
  exact_mod_cast this

lemma simple_inj : Function.Injective a := hb.indep.injective

variable [FiniteDimensional ℂ L]
/-- The element `h₀` with `α_i(h₀) = 1` for all `i`. -/
lemma level : ∃ h : H, ∀ i, a i h = 1 := by
  let b : Basis ι ℂ (Dual ℂ H) := Basis.mk hb.indep hb.span.ge
  let f : Dual ℂ H →ₗ[ℂ] ℂ := b.constr ℂ fun _ => 1
  refine ⟨(Module.evalEquiv ℂ H).symm f, fun i => ?_⟩
  rw [Module.apply_evalEquiv_symm_apply]
  have := b.constr_basis ℂ (fun _ => (1 : ℂ)) i
  rwa [show b i = a i by simp [b]] at this

omit [FiniteDimensional ℂ L] in
/-- `α_i - α_j` is not a root. -/
lemma sub_not_root {i j : ι} (hij : i ≠ j) : a i - a j ∉ roots H := by
  classical
  intro h
  have key (i j : ι) (hij : i ≠ j) : a i - a j ∉ P := by
    intro h
    obtain ⟨k, hk⟩ := hb.coord _ h
    have : ∑ l, (k + Pi.single j 1 : ι → ℕ) l • a l = ∑ l, (Pi.single i 1 : ι → ℕ) l • a l := by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← hk]
      simp [Pi.single_apply, ite_smul]
    have := congrFun (hb.injective this) j
    simp [hij] at this
  rcases hb.sign _ h with h | h
  · exact key i j hij h
  · rw [neg_sub] at h; exact key j i hij.symm h

end IsBase

section Gen
variable (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}
  (hb : IsBase a P) {e f : ι → L} (g : IsGen a (fun i => cow hL hH (a i)) e f)

include hb in
lemma cow_simple (i : ι) : a i (cow hL hH (a i)) = 2 :=
  cow_self hL hH (hb.sub (hb.mem i))

include hb in
/-- A linear function on `H` is given by its values at the `h_i`. -/
lemma ext_cow {x y : Dual ℂ H} (h : ∀ i, x (cow hL hH (a i)) = y (cow hL hH (a i))) : x = y := by
  rw [← sub_eq_zero]
  have z (i : ι) : form hL hH (x - y) (a i) = 0 := by
    have := cow_form hL hH (hb.sub (hb.mem i)) (x - y)
    rw [LinearMap.sub_apply, h i, sub_self, zero_mul] at this
    simpa using this.symm
  refine form_nondeg hL hH fun γ hγ => ?_
  clear hγ
  have hs : γ ∈ Submodule.span ℂ (Set.range a) := by rw [hb.span]; trivial
  induction hs using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact z i
  | zero => rw [form_eq, map_zero, map_zero]
  | add u v _ _ hu hv => rw [form_eq, map_add, map_add, ← form_eq, ← form_eq, hu, hv, add_zero]
  | smul c u _ hu => rw [form_eq, map_smul, map_smul, ← form_eq, hu, smul_zero]

include hb g in
/-- Relation 2: `[e_i, f_j] = 0` for `i ≠ j`, since `α_i - α_j` is not a root. -/
lemma cross {i j : ι} (hij : i ≠ j) : ⁅e i, f j⁆ = 0 := by
  have m := lie_mem (g.he i) (g.hf j)
  rw [← sub_eq_add_neg] at m
  by_contra ne
  refine hb.sub_not_root hij ⟨sub_ne_zero.mpr (hb.simple_inj.ne hij), fun b => ne ?_⟩
  rw [b] at m
  exact (Submodule.mem_bot ℂ).mp m

include hb g in
lemma f_ne (i : ι) : f i ≠ 0 := by
  intro z
  have := g.ef i
  rw [z, lie_zero] at this
  have c := cow_simple hL hH hb i
  rw [show cow hL hH (a i) = 0 from Subtype.ext this.symm, map_zero] at c
  exact two_ne_zero c.symm

include hL hH hb g in
/-- Step 1: the root spaces of the positive roots are generated by the `e_i`, those of the
negative roots by the `f_i`. -/
theorem generated (S : LieSubalgebra ℂ L) {β : Dual ℂ H} (hβ : β ∈ P) :
    ((∀ i, e i ∈ S) → rootSpace H β ≤ S.toSubmodule) ∧
    ((∀ i, f i ∈ S) → rootSpace H (-β) ≤ S.toSubmodule) := by
  obtain ⟨k, hk⟩ := hb.coord β hβ
  induction hn : ∑ i, k i using Nat.strong_induction_on generalizing β k with
  | _ n ih =>
    rcases hb.step β hβ with ⟨i, rfl⟩ | ⟨i, hi⟩
    · constructor <;> intro hS x hx
      · obtain ⟨c, rfl⟩ := multiple hL hH (hb.sub hβ) (g.he i) hx (g.ne i)
        exact S.smul_mem _ (hS i)
      · obtain ⟨c, rfl⟩ := multiple hL hH (neg_root hL hH (hb.sub hβ)) (g.hf i) hx
          (f_ne hL hH hb g i)
        exact S.smul_mem _ (hS i)
    · obtain ⟨l, hl⟩ := hb.coord _ hi
      have lt : ∑ j, l j < n := by
        obtain ⟨h0, hh0⟩ := hb.level
        have v (m : ι → ℕ) : (∑ i, m i • a i) h0 = ((∑ i, m i : ℕ) : ℂ) := by
          simp [LinearMap.sum_apply, hh0]
        have e1 := congrArg (fun x : Dual ℂ H => x h0) hl
        simp only [LinearMap.sub_apply, hh0, v] at e1
        rw [hk, v, hn] at e1
        have : ((∑ j, l j + 1 : ℕ) : ℂ) = n := by push_cast at e1 ⊢; linear_combination -e1
        have : ∑ j, l j + 1 = n := by exact_mod_cast this
        omega
      obtain ⟨p1, p2⟩ := ih _ lt hi l hl rfl
      have r1 := hb.sub (hb.mem i)
      have r2 := hb.sub hi
      have r3 := hb.sub hβ
      constructor <;> intro hS
      · have := bracket_eq hL hH r1 r2 (by rwa [add_sub_cancel])
        rw [add_sub_cancel] at this
        rw [← this, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        obtain ⟨c, rfl⟩ := multiple hL hH r1 (g.he i) hx (g.ne i)
        exact S.lie_mem (S.smul_mem _ (hS i)) (p1 hS hy)
      · have q : -a i + -(β - a i) = -β := by abel
        have := bracket_eq hL hH (neg_root hL hH r1) (neg_root hL hH r2)
          (by rw [q]; exact neg_root hL hH r3)
        rw [q] at this
        rw [← this, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        obtain ⟨c, rfl⟩ := multiple hL hH (neg_root hL hH r1) (g.hf i) hx (f_ne hL hH hb g i)
        exact S.lie_mem (S.smul_mem _ (hS i)) (p2 hS hy)

include hL hH hb in
/-- The `h_i` span `H`. -/
lemma span_cow : Submodule.span ℂ (Set.range fun i => cow hL hH (a i)) = ⊤ := by
  by_contra ne
  obtain ⟨x, nx, hx⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr ne)
  exact nx (ext_cow hL hH hb fun i => by
    rw [LinearMap.zero_apply]; exact hx (Submodule.subset_span ⟨i, rfl⟩))

include hL hH hb g in
/-- Step 1: the `e_i` and the `f_i` generate `L`. -/
theorem generate (S : LieSubalgebra ℂ L) (hS : ∀ i, e i ∈ S ∧ f i ∈ S) : S = ⊤ := by
  have top : S.toSubmodule = ⊤ := by
    rw [eq_top_iff, ← sum_top hL hH]
    refine sup_le ?_ (iSup₂_le fun β hβ => ?_)
    · intro x hx
      have m : (⟨x, hx⟩ : H) ∈ Submodule.span ℂ (Set.range fun i => cow hL hH (a i)) := by
        rw [span_cow hL hH hb]; trivial
      have le : Submodule.span ℂ (Set.range fun i => cow hL hH (a i)) ≤
          S.toSubmodule.comap H.toSubmodule.subtype := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change ((cow hL hH (a i) : H) : L) ∈ S
        rw [← g.ef i]
        exact S.lie_mem (hS i).1 (hS i).2
      exact le m
    · rcases hb.sign β hβ with h | h
      · exact (generated hL hH hb g S h).1 fun i => (hS i).1
      · have := (generated hL hH hb g S h).2 fun i => (hS i).2
        rwa [neg_neg] at this
  exact LieSubalgebra.toSubmodule_injective top
end Gen

end Arche.Lessons.LieStructure.Base
