import Arche.Lessons.SimplicialSets.DoldKanSum
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Tactic

/-!
# The equivalence of Dold and Kan

Part (b) of `cat.simplicial.dold-kan`: the functor `N` from simplicial abelian groups to complexes
`⋯ → C_2 → C_1 → C_0` is an equivalence. The functor back is `K(C)_n = ⨁_η C_m` over the surjective
`η : [n] → [m]`. Mathlib's equivalence is not used.
-/

universe u

open CategoryTheory Opposite
open scoped Simplicial DirectSum

namespace Arche.Lessons.SimplicialSets.DoldKan

open DoldKanSum

/-- The sequences `⋯ → C_2 → C_1 → C_0` of abelian groups with `∂∂ = 0`. -/
abbrev Ch := ChainComplex AddCommGrpCat.{u} ℕ

variable {k l m n : ℕ}

/-! ### The functor `N` -/

/-- The complex `N(A)` with `∂ = d_n`. -/
noncomputable def NObj (A : SAb.{u}) : Ch.{u} :=
  ChainComplex.of (fun n => AddCommGrpCat.of (N A n))
    (fun n => AddCommGrpCat.ofHom (boundary A n)) fun n => by
      ext x
      exact congrArg Subtype.val (boundary_boundary n x)

theorem NObj_d (A : SAb.{u}) (n : ℕ) (x : N A (n + 1)) :
    ((NObj A).d (n + 1) n).hom x = boundary A n x :=
  ConcreteCategory.congr_hom (ChainComplex.of_d (fun n => AddCommGrpCat.of (N A n))
    (fun n => AddCommGrpCat.ofHom (boundary A n)) n) x

variable {A B : SAb.{u}}

theorem app_pull (f : A ⟶ B) (α : ⦋m⦌ ⟶ ⦋n⦌) (x : Simp A n) :
    (f.app (op ⦋m⦌)).hom (pull A α x) = pull B α ((f.app (op ⦋n⦌)).hom x) :=
  ConcreteCategory.congr_hom (f.naturality α.op) x

theorem app_mem (f : A ⟶ B) {x : Simp A n} (hx : x ∈ N A n) :
    (f.app (op ⦋n⦌)).hom x ∈ N B n := by
  cases n with
  | zero => trivial
  | succ n =>
    refine (mem_N B).2 fun i => ?_
    rw [← app_pull, (mem_N A).1 hx i, map_zero]

/-- A map of simplicial groups on normalised simplices. -/
def NHom (f : A ⟶ B) (n : ℕ) : N A n →+ N B n :=
  ((f.app (op ⦋n⦌)).hom.comp (N A n).subtype).codRestrict (N B n) fun x => app_mem f x.2

/-- The functor `N`. -/
noncomputable def NFunctor : SAb.{u} ⥤ Ch.{u} where
  obj := NObj
  map {A B} f := ChainComplex.ofHom (fun n => AddCommGrpCat.ofHom (NHom f n)) fun n => by
    ext x
    have h : boundary B n (NHom f (n + 1) x) = NHom f n (boundary A n x) :=
      Subtype.ext (app_pull f _ x.1).symm
    exact (NObj_d B n _).trans (h.trans (congrArg (NHom f n) (NObj_d A n x)).symm)
  map_id A := by ext n x; rfl
  map_comp f g := by ext n x; rfl

/-! ### Step 4: a simplicial group from a complex -/

section Act

variable (C : Ch.{u})

open Classical in
/-- `μ^* : C_m → C_k` for an injective `μ : [k] → [m]`: the identity for `μ = id`, the boundary for
`μ = δ^m`, and `0` otherwise. (If `m > k + 1`, the map `C.d m k` is `0`.) -/
noncomputable def act (μ : ⦋k⦌ ⟶ ⦋m⦌) : C.X m →+ C.X k :=
  if h : m = k then (eqToHom (congrArg C.X h)).hom
  else if ∀ j, μ.toOrderHom j ≠ Fin.last m then (C.d m k).hom else 0

theorem act_id (c : C.X m) : act C (𝟙 ⦋m⦌) c = c := by simp [act]

theorem act_last (c : C.X (m + 1)) :
    act C (SimplexCategory.δ (Fin.last (m + 1))) c = (C.d (m + 1) m).hom c := by
  rw [act, dite_eq_right (by omega), ite_eq_left]
  exact fun j => Fin.succAbove_ne _ j

theorem act_δ {i : Fin (m + 2)} (hi : i ≠ Fin.last (m + 1)) (c : C.X (m + 1)) :
    act C (SimplexCategory.δ i) c = 0 := by
  rw [act, dite_eq_right (by omega), ite_eq_right]
  · rfl
  · push Not
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi.symm
    exact ⟨j, hj⟩

theorem le_of_inj {μ : ⦋k⦌ ⟶ ⦋m⦌} (h : Function.Injective μ.toOrderHom) : k ≤ m := by
  simpa using Fintype.card_le_of_injective _ h

theorem eq_id {μ : ⦋k⦌ ⟶ ⦋k⦌} (h : Function.Injective μ.toOrderHom) : μ = 𝟙 _ :=
  haveI : Mono μ := SimplexCategory.mono_iff_injective.2 h
  SimplexCategory.eq_id_of_mono μ

/-- An injective map that is not the identity sends each `c` to a multiple of its boundary. -/
theorem act_ne {μ : ⦋k⦌ ⟶ ⦋m⦌} (h : m ≠ k) (c : C.X m) :
    act C μ c = (C.d m k).hom c ∨ act C μ c = 0 := by
  rw [act, dite_eq_right h]
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

theorem d_far (h : m ≠ k + 1) (c : C.X m) : (C.d m k).hom c = 0 := by
  rw [C.shape m k (by simpa [eq_comm] using h)]; rfl

/-- `(μμ')^* = μ'^* μ^*` for injective maps. If neither is the identity, both sides are `0`. -/
theorem act_comp {ν : ⦋l⦌ ⟶ ⦋k⦌} {μ : ⦋k⦌ ⟶ ⦋m⦌} (hν : Function.Injective ν.toOrderHom)
    (hμ : Function.Injective μ.toOrderHom) (c : C.X m) :
    act C (ν ≫ μ) c = act C ν (act C μ c) := by
  by_cases h1 : m = k
  · subst h1
    rw [eq_id hμ, act_id, Category.comp_id]
  by_cases h2 : k = l
  · subst h2
    rw [eq_id hν, act_id, Category.id_comp]
  have := le_of_inj hν; have := le_of_inj hμ
  have left : act C (ν ≫ μ) c = 0 := by
    rcases act_ne C (μ := ν ≫ μ) (by omega : m ≠ l) c with h | h
    · rw [h, d_far C (by omega)]
    · exact h
  rw [left]
  rcases act_ne C (μ := μ) h1 c with h | h
  · rcases act_ne C (μ := ν) h2 (act C μ c) with h' | h'
    · rw [h', h]
      exact (ConcreteCategory.congr_hom (C.d_comp_d m k l) c).symm
    · exact h'.symm
  · rw [h, map_zero]

theorem act_natural {C D : Ch.{u}} (f : C ⟶ D) (μ : ⦋k⦌ ⟶ ⦋m⦌) (c : C.X m) :
    (f.f k).hom (act C μ c) = act D μ ((f.f m).hom c) := by
  unfold act
  split_ifs with h h'
  · subst h; rfl
  · exact ConcreteCategory.congr_hom (f.comm m k).symm c
  · exact map_zero _

end Act

/-- Every map in `Δ` is `μθ` with `θ` surjective and `μ` injective. -/
theorem exists_factor (φ : ⦋k⦌ ⟶ ⦋m⦌) :
    ∃ (e : Surj k) (μ : ⦋e.m⦌ ⟶ ⦋m⦌), Function.Injective μ.toOrderHom ∧ φ = e.η ≫ μ :=
  ⟨⟨(Limits.image φ).len, Limits.factorThruImage φ,
      SimplexCategory.epi_iff_surjective.1 inferInstance⟩, Limits.image.ι φ,
    SimplexCategory.mono_iff_injective.1 inferInstance, (Limits.image.fac φ).symm⟩

section KObj

variable (C : Ch.{u})

/-- `K(C)_n = ⨁_η C_m` over the surjective `η : [n] → [m]`. -/
abbrev KSum (n : ℕ) : Type u := ⨁ e : Surj n, C.X e.m

/-- The element `c` at the place `η`. -/
noncomputable abbrev at' (e : Surj n) : C.X e.m →+ KSum C n := DirectSum.of (fun e : Surj n => C.X e.m) e

/-- The factorisation `μθ` is unique. -/
theorem at_unique {e e' : Surj k} {μ : ⦋e.m⦌ ⟶ ⦋m⦌} {μ' : ⦋e'.m⦌ ⟶ ⦋m⦌}
    (hμ : Function.Injective μ.toOrderHom) (hμ' : Function.Injective μ'.toOrderHom)
    (h : e.η ≫ μ = e'.η ≫ μ') (c : C.X m) : at' C e (act C μ c) = at' C e' (act C μ' c) := by
  obtain ⟨a, η, hη⟩ := e
  obtain ⟨b, η', hη'⟩ := e'
  have : Epi η := SimplexCategory.epi_iff_surjective.2 hη
  have : Epi η' := SimplexCategory.epi_iff_surjective.2 hη'
  have : Mono μ := SimplexCategory.mono_iff_injective.2 hμ
  have : Mono μ' := SimplexCategory.mono_iff_injective.2 hμ'
  -- `μ` and `μ'` have the image of the composite, so `[a] = [b]` and `μ = μ'`
  have h1 := SimplexCategory.image_eq (e := η) (i := μ) rfl
  have h2 := SimplexCategory.image_eq (φ := η ≫ μ) (e := η') (i := μ') h.symm
  obtain rfl : a = b := congrArg SimplexCategory.len (h1.symm.trans h2)
  have hr : Set.range μ.toOrderHom = Set.range μ'.toOrderHom := by
    rw [← hη.range_comp, ← hη'.range_comp]
    exact congrArg (fun φ => Set.range φ.toOrderHom) h
  obtain rfl : μ = μ' := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (((μ.toOrderHom.monotone.strictMono_of_injective hμ).range_inj_of_wellFoundedLT
      (μ'.toOrderHom.monotone.strictMono_of_injective hμ')).1 hr))
  obtain rfl : η = η' := (cancel_mono μ).1 h
  rfl

/-- `α^*` on `K(C)`: for `ηα = μθ` it sends `c` at the place `η` to `μ^* c` at the place `θ`. -/
noncomputable def pullK (α : ⦋k⦌ ⟶ ⦋n⦌) : KSum C n →+ KSum C k :=
  DirectSum.toAddMonoid fun e =>
    (at' C (exists_factor (α ≫ e.η)).choose).comp
      (act C (exists_factor (α ≫ e.η)).choose_spec.choose)

theorem pullK_at (α : ⦋k⦌ ⟶ ⦋n⦌) (e : Surj n) (θ : Surj k) (μ : ⦋θ.m⦌ ⟶ ⦋e.m⦌)
    (hμ : Function.Injective μ.toOrderHom) (h : α ≫ e.η = θ.η ≫ μ) (c : C.X e.m) :
    pullK C α (at' C e c) = at' C θ (act C μ c) := by
  have hs := (exists_factor (α ≫ e.η)).choose_spec.choose_spec
  rw [pullK, DirectSum.toAddMonoid_of]
  exact at_unique C hs.1 hμ (hs.2.symm.trans h) c

/-- The simplicial abelian group `K(C)`. -/
noncomputable def KObj : SAb.{u} where
  obj n := AddCommGrpCat.of (KSum C n.unop.len)
  map α := AddCommGrpCat.ofHom (pullK C α.unop)
  map_id n := by
    refine AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun e c => ?_)
    refine (pullK_at C (𝟙 _) e e (𝟙 _) Function.injective_id ?_ c).trans ?_
    · rw [Category.id_comp, Category.comp_id]
    · rw [act_id]; rfl
  map_comp {a b d} α β := by
    refine AddCommGrpCat.hom_ext (DirectSum.addHom_ext fun e c => ?_)
    change pullK C (β.unop ≫ α.unop) (at' C e c) = pullK C β.unop (pullK C α.unop (at' C e c))
    obtain ⟨θ, μ, hμ, h⟩ := exists_factor (α.unop ≫ e.η)
    obtain ⟨ω, ν, hν, h'⟩ := exists_factor (β.unop ≫ θ.η)
    rw [pullK_at C α.unop e θ μ hμ h, pullK_at C β.unop θ ω ν hν h', ← act_comp C hν hμ]
    refine pullK_at C _ e ω (ν ≫ μ) (hμ.comp hν) ?_ c
    rw [Category.assoc, h, ← Category.assoc, h', Category.assoc]

theorem pull_at (α : ⦋k⦌ ⟶ ⦋n⦌) (e : Surj n) (θ : Surj k) (μ : ⦋θ.m⦌ ⟶ ⦋e.m⦌)
    (hμ : Function.Injective μ.toOrderHom) (h : α ≫ e.η = θ.η ≫ μ) (c : C.X e.m) :
    pull (KObj C) α (at' C e c) = at' C θ (act C μ c) := pullK_at C α e θ μ hμ h c

end KObj

/-- A map of complexes on `K(C)_n`, place by place. -/
noncomputable def KHom {C D : Ch.{u}} (f : C ⟶ D) (n : ℕ) : KSum C n →+ KSum D n :=
  DirectSum.map fun e : Surj n => (f.f e.m).hom

theorem KHom_at {C D : Ch.{u}} (f : C ⟶ D) (e : Surj n) (c : C.X e.m) :
    KHom f n (at' C e c) = at' D e ((f.f e.m).hom c) := DirectSum.map_of _ _ _

theorem KHom_pullK {C D : Ch.{u}} (f : C ⟶ D) (α : ⦋k⦌ ⟶ ⦋n⦌) :
    (KHom f k).comp (pullK C α) = (pullK D α).comp (KHom f n) := by
  refine DirectSum.addHom_ext fun e c => ?_
  obtain ⟨θ, μ, hμ, h⟩ := exists_factor (α ≫ e.η)
  change KHom f k (pullK C α (at' C e c)) = pullK D α (KHom f n (at' C e c))
  rw [pullK_at C α e θ μ hμ h, KHom_at, KHom_at, act_natural, pullK_at D α e θ μ hμ h]

theorem KHom_id (C : Ch.{u}) (n : ℕ) : KHom (𝟙 C) n = AddMonoidHom.id _ :=
  DirectSum.addHom_ext fun e c => KHom_at _ e c

theorem KHom_comp {C D E : Ch.{u}} (f : C ⟶ D) (g : D ⟶ E) (n : ℕ) :
    KHom (f ≫ g) n = (KHom g n).comp (KHom f n) := by
  refine DirectSum.addHom_ext fun e c => ?_
  change KHom (f ≫ g) n (at' C e c) = KHom g n (KHom f n (at' C e c))
  rw [KHom_at, KHom_at, KHom_at]
  rfl

/-- The functor `K`. -/
noncomputable def KFunctor : Ch.{u} ⥤ SAb.{u} where
  obj := KObj
  map f :=
    { app := fun n => AddCommGrpCat.ofHom (KHom f n.unop.len)
      naturality := fun _ _ α => AddCommGrpCat.hom_ext (KHom_pullK f α.unop) }
  map_id C := NatTrans.ext (funext fun n => AddCommGrpCat.hom_ext (KHom_id C n.unop.len))
  map_comp f g := NatTrans.ext (funext fun n => AddCommGrpCat.hom_ext (KHom_comp f g n.unop.len))

/-! ### Step 5: `K(N(A)) = A` -/

/-- An element of the complex `N(A)` as a normalised simplex. -/
def toN (x : (NObj A).X k) : N A k := x

/-- Step 1 again: on `N_m(A)` the maps `μ^*` for injective `μ` are those of the complex. -/
theorem pull_eq_act {μ : ⦋k⦌ ⟶ ⦋m⦌} (hμ : Function.Injective μ.toOrderHom) (x : (NObj A).X m) :
    pull A μ (toN x).1 = (toN (act (NObj A) μ x)).1 := by
  have hle := le_of_inj hμ
  rcases hle.eq_or_lt with rfl | hlt
  · obtain rfl := eq_id hμ
    exact (pull_id A _).trans (congrArg (fun y => (toN y).1) (act_id (NObj A) x)).symm
  rcases Nat.lt_or_ge (k + 1) m with hm | hm
  · -- `μ` omits at least two elements, so one that is not the last
    have : ∃ i, i ≠ Fin.last m ∧ ∀ j, μ.toOrderHom j ≠ i := by
      by_contra hcon
      push Not at hcon
      have hs : Function.Surjective
          (fun z : Option (Fin (k + 1)) => z.elim (Fin.last m) μ.toOrderHom) := by
        intro i
        by_cases hi : i = Fin.last m
        · exact ⟨none, hi.symm⟩
        · obtain ⟨j, hj⟩ := hcon i hi
          exact ⟨some j, hj⟩
      have := Fintype.card_le_of_surjective _ hs
      simp at this
      omega
    obtain ⟨i, hi, hj⟩ := this
    have h0 : act (NObj A) μ x = 0 := by
      rcases act_ne (NObj A) (μ := μ) (by omega : m ≠ k) x with h | h
      · exact h.trans (d_far (NObj A) (by omega) x)
      · exact h
    rw [pull_eq_zero (toN x).2 μ i hi hj, h0]
    rfl
  · obtain rfl : m = k + 1 := by omega
    have : Mono μ := SimplexCategory.mono_iff_injective.2 hμ
    obtain ⟨i, rfl⟩ := SimplexCategory.eq_δ_of_mono μ
    by_cases hi : i = Fin.last (k + 1)
    · subst hi
      rw [act_last]
      exact congrArg Subtype.val (NObj_d A k (toN x)).symm
    · rw [act_δ (NObj A) hi, pull_eq_zero (toN x).2 (SimplexCategory.δ i) i hi fun j => Fin.succAbove_ne i j]
      rfl

variable (A) in
/-- The map `K(N(A))_n → A_n` that sends `x` at the place `η` to `η^* x`. -/
noncomputable def sumMap (n : ℕ) : KSum (NObj A) n →+ Simp A n :=
  DirectSum.toAddMonoid (β := fun e : Surj n => (NObj A).X e.m)
    fun e => (pull A e.η).comp (N A e.m).subtype

theorem sumMap_at (e : Surj n) (x : N A e.m) : sumMap A n (at' (NObj A) e x) = pull A e.η x :=
  DirectSum.toAddMonoid_of _ _ _

theorem sumMap_eq (z : KSum (NObj A) n) : sumMap A n z = total (A := A) fun e => z e := by
  conv_lhs => rw [← DirectSum.sum_univ_of z]
  rw [map_sum]
  exact Finset.sum_congr rfl fun e _ => sumMap_at e (z e)

/-- It is bijective by (a). -/
theorem sumMap_bijective (A : SAb.{u}) (n : ℕ) : Function.Bijective (sumMap A n) := by
  constructor
  · intro z w h
    rw [sumMap_eq, sumMap_eq] at h
    exact DFinsupp.ext fun e => congrFun (total_injective h) e
  · intro x
    obtain ⟨y, hy⟩ := exists_sum x
    refine ⟨∑ e, at' (NObj A) e (y e), ?_⟩
    rw [map_sum, hy]
    exact Finset.sum_congr rfl fun e _ => sumMap_at e (y e)

/-- It respects `α^*`, as `α^* η^* x = θ^* μ^* x`. -/
theorem sumMap_pull (α : ⦋k⦌ ⟶ ⦋n⦌) (z : KSum (NObj A) n) :
    sumMap A k (pullK (NObj A) α z) = pull A α (sumMap A n z) := by
  refine DFunLike.congr_fun (f := (sumMap A k).comp (pullK (NObj A) α))
    (g := (pull A α).comp (sumMap A n)) (DirectSum.addHom_ext fun e x => ?_) z
  obtain ⟨θ, μ, hμ, h⟩ := exists_factor (α ≫ e.η)
  change sumMap A k (pullK _ α (at' _ e x)) = pull A α (sumMap A n (at' _ e x))
  rw [pullK_at _ α e θ μ hμ h]
  refine (sumMap_at θ _).trans (Eq.trans ?_ (congrArg (pull A α) (sumMap_at e x)).symm)
  rw [pull_pull, h, ← pull_pull]
  exact congrArg (pull A θ.η) (pull_eq_act hμ x).symm

/-- It is natural in `A`. -/
theorem sumMap_natural (f : A ⟶ B) (n : ℕ) :
    (sumMap B n).comp (KHom (NFunctor.map f) n) = (f.app (op ⦋n⦌)).hom.comp (sumMap A n) := by
  refine DirectSum.addHom_ext (β := fun e : Surj n => (NObj A).X e.m) fun e x => ?_
  have h1 : sumMap B n (KHom (NFunctor.map f) n (at' (NObj A) e x)) =
      pull B e.η (NHom f e.m (toN x)).1 :=
    (congrArg (sumMap B n) (KHom_at (NFunctor.map f) e x)).trans (sumMap_at (A := B) e _)
  have h2 : (f.app (op ⦋n⦌)).hom (sumMap A n (at' (NObj A) e x)) =
      (f.app (op ⦋n⦌)).hom (pull A e.η (toN x).1) := congrArg _ (sumMap_at e x)
  exact h1.trans ((app_pull f e.η (toN x).1).symm.trans h2.symm)

/-- The isomorphism of simplicial groups `K(N(A)) ≅ A`. -/
noncomputable def KNApp (A : SAb.{u}) : KObj (NObj A) ≅ A :=
  NatIso.ofComponents
    (fun n => (AddEquiv.ofBijective (sumMap A n.unop.len)
      (sumMap_bijective A _)).toAddCommGrpIso)
    fun {a b} α => by
      exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => sumMap_pull α.unop z)

/-- The natural isomorphism `K(N(A)) ≅ A`. -/
noncomputable def KN : NFunctor.{u} ⋙ KFunctor.{u} ≅ 𝟭 SAb.{u} :=
  NatIso.ofComponents KNApp fun f => by
    exact NatTrans.ext (funext fun n => AddCommGrpCat.hom_ext (sumMap_natural f n.unop.len))

/-! ### Step 5: `N(K(C)) = C` -/

section NK

variable (C : Ch.{u})

/-- The summand `C_n` at the place `id`. -/
noncomputable def main (n : ℕ) : C.X n →+ KSum C n := at' C (Surj.id n)

/-- The faces of the summand at the place `id`. -/
theorem d_main (i : Fin (n + 2)) (c : C.X (n + 1)) :
    d (KObj C) i (main C (n + 1) c) = main C n (act C (SimplexCategory.δ i) c) :=
  pull_at C (SimplexCategory.δ i) (Surj.id (n + 1)) (Surj.id n) (SimplexCategory.δ i)
    (Fin.succAbove_right_injective (p := i))
    ((Category.comp_id _).trans (Category.id_comp _).symm) c

/-- The summand `C_n` at the place `id` lies in `N_n(K(C))`. -/
theorem main_mem (c : C.X n) : (main C n c : Simp (KObj C) n) ∈ N (KObj C) n := by
  cases n with
  | zero => trivial
  | succ n =>
    refine (mem_N _).2 fun i => ?_
    rw [d_main, act_δ C (Fin.castSucc_lt_last i).ne, map_zero]
    rfl

/-- The other summands consist of degenerate elements: `c` at the place `η` is `η^*` of `c` at the
place `id`. -/
theorem at_eq_pull (e : Surj n) (c : C.X e.m) :
    (at' C e c : Simp (KObj C) n) = pull (KObj C) e.η (main C e.m c) := by
  have h := pull_at C e.η (Surj.id e.m) e (𝟙 _) Function.injective_id rfl c
  exact (h.trans (congrArg (at' C e) (act_id C c))).symm

/-- The map `C_n → N_n(K(C))`. -/
noncomputable def mainN (n : ℕ) : C.X n →+ N (KObj C) n :=
  AddMonoidHom.codRestrict (M := C.X n) (N := Simp (KObj C) n) (main C n) (N (KObj C) n)
    fun c => main_mem C c

/-- `N_n(K(C)) = C_n`. -/
theorem mainN_bijective (n : ℕ) : Function.Bijective (mainN C n) := by
  constructor
  · intro c c' h
    exact DirectSum.of_injective (β := fun e : Surj n => C.X e.m) (Surj.id n)
      (congrArg Subtype.val h)
  · intro z
    -- two representations of `z` as in (a): by its summands, and as one normalised element
    let w : KSum C n := z.1
    have h1 : total (A := KObj C) (fun e : Surj n => mainN C e.m (w e)) = z.1 := by
      refine Eq.trans ?_ (DirectSum.sum_univ_of w)
      exact Finset.sum_congr rfl fun e _ => (at_eq_pull C e (w e)).symm
    have h2 : total (A := KObj C) (Pi.single (Surj.id n) z) = z.1 :=
      (total_single (A := KObj C) (Surj.id n) z).trans (pull_id _ _)
    have h := congrFun (total_injective (h1.trans h2.symm)) (Surj.id n)
    exact ⟨w (Surj.id n), h.trans (Pi.single_eq_same (M := fun e : Surj n => N (KObj C) e.m) (Surj.id n) z)⟩

/-- `d_n` is `∂` on `N_n(K(C)) = C_n`. -/
theorem mainN_d (c : C.X (n + 1)) :
    boundary (KObj C) n (mainN C (n + 1) c) = mainN C n ((C.d (n + 1) n).hom c) := by
  refine Subtype.ext ?_
  exact (d_main C (Fin.last (n + 1)) c).trans (congrArg (main C n) (act_last C c))

end NK

/-- The natural isomorphism `C ≅ N(K(C))`. -/
noncomputable def NK : 𝟭 Ch.{u} ≅ KFunctor.{u} ⋙ NFunctor.{u} :=
  NatIso.ofComponents
    (fun C => HomologicalComplex.Hom.isoOfComponents
      (fun n => (AddEquiv.ofBijective (mainN C n) (mainN_bijective C n)).toAddCommGrpIso)
      fun i j hij => by
        obtain rfl : j + 1 = i := hij
        ext c
        exact (NObj_d (KObj C) j (mainN C (j + 1) c)).trans (mainN_d C c))
    fun {C D} f => by
      ext n c
      refine Subtype.ext ?_
      exact (KHom_at f (Surj.id n) c).symm

/-- `cat.simplicial.dold-kan.proof`. (a) For a simplicial abelian group `A` the boundary `∂ = d_n`
maps `N_n(A)` to `N_{n-1}(A)`, `∂∂ = 0`, and each `x ∈ A_n` can be written in exactly one way as
`∑_η η^* x_η`, where `η` runs over the surjective maps `[n] → [m]` in `Δ` for all `m ≤ n`, and
`x_η ∈ N_m(A)`. (b) The functor `N` is an equivalence between the category of the simplicial abelian
groups and the category of the complexes `⋯ → C_2 → C_1 → C_0`. -/
theorem doldKan :
    (∀ (A : SAb.{u}) (n : ℕ),
      (∀ x : N A (n + 2), boundary A n (boundary A (n + 1) x) = 0) ∧
        ∀ x : Simp A n, ∃! y : ∀ e : Surj n, N A e.m, x = ∑ e, pull A e.η (y e)) ∧
      NFunctor.{u}.IsEquivalence :=
  ⟨partA, (CategoryTheory.Equivalence.mk NFunctor KFunctor KN.symm NK.symm).isEquivalence_functor⟩

end Arche.Lessons.SimplicialSets.DoldKan
