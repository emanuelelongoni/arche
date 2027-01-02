import Arche.Lessons.GroupProofs.FreePresentations2.Shared
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# A finitely presented group needs only finitely many of any relators
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations2.FinitelyManyRelators

open Shared

variable {X Y : Type*}

/-- A consequence of `R` is a product of finitely many conjugates of relators and their inverses, so
it is a consequence of finitely many of the relators. -/
lemma finitely_many_used {R : Set (Word X)} {t : Word X} (h : bar R t = 1) :
    ∃ R₀ ⊆ R, R₀.Finite ∧ bar R₀ t = 1 := by
  rw [bar_eq_one] at h
  suffices ∀ a ∈ Subgroup.normalClosure (FreeGroup.mk '' R), ∃ R₀ ⊆ R, R₀.Finite ∧
      a ∈ Subgroup.normalClosure (FreeGroup.mk '' R₀) by
    obtain ⟨R₀, h1, h2, h3⟩ := this _ h
    exact ⟨R₀, h1, h2, bar_eq_one.2 h3⟩
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨_, ⟨r, hr, rfl⟩, c⟩ := Group.mem_conjugatesOfSet_iff.1 ha
    refine ⟨{r}, by simpa using hr, Set.finite_singleton r, ?_⟩
    exact Subgroup.subset_closure (Group.mem_conjugatesOfSet_iff.2 ⟨_, ⟨r, rfl, rfl⟩, c⟩)
  | one => exact ⟨∅, by simp, Set.finite_empty, one_mem _⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨A, a1, a2, a3⟩ := iha
    obtain ⟨B, b1, b2, b3⟩ := ihb
    exact ⟨A ∪ B, Set.union_subset a1 b1, a2.union b2, mul_mem
      (Subgroup.normalClosure_mono (Set.image_mono Set.subset_union_left) a3)
      (Subgroup.normalClosure_mono (Set.image_mono Set.subset_union_right) b3)⟩
  | inv a _ iha =>
    obtain ⟨A, a1, a2, a3⟩ := iha
    exact ⟨A, a1, a2, inv_mem a3⟩

lemma bar_mono {R₀ R : Set (Word X)} (h : R₀ ⊆ R) {t : Word X} (ht : bar R₀ t = 1) :
    bar R t = 1 :=
  bar_eq_one.2 (Subgroup.normalClosure_mono (Set.image_mono h) (bar_eq_one.1 ht))

/-- The word `t[u]`: each letter `y` is replaced by the word `u_y`, and `y⁻¹` by its formal
inverse. -/
def subst (u : Y → Word X) (t : Word Y) : Word X :=
  t.flatMap fun y => cond y.2 (u y.1) (FreeGroup.invRev (u y.1))

/-- The value of `t[u]` is the value of `t` under `y ↦ u_y`. -/
lemma val_subst {G : Type*} [Group G] (φ : X → G) (u : Y → Word X) (t : Word Y) :
    val φ (subst u t) = val (fun y => val φ (u y)) t := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    rw [subst, List.flatMap_cons, val_append, val_cons, ← ih]
    rcases y with ⟨y, b⟩
    cases b <;> simp [val_invRev, subst]

/-- grp.free.finitely-presented-on-any-generators.proof-finitely-many-relators-used-in-the-translation.
If `X` is finite and `⟨X | R⟩` is isomorphic to `⟨Y | S⟩` with `Y` and `S` finite, then every word of
`R` is a consequence of some finite `R₀ ⊆ R`, and `R₀` and `R` have the same normal closure. -/
theorem finitely_many_relators [Finite X] [Finite Y] (R : Set (Word X)) (S : Set (Word Y))
    (hS : S.Finite) (θ : Pres S ≃* Pres R) :
    ∃ R₀ ⊆ R, R₀.Finite ∧ (∀ r ∈ R, bar R₀ r = 1) ∧
      Subgroup.normalClosure (FreeGroup.mk '' R₀) = Subgroup.normalClosure (FreeGroup.mk '' R) := by
  -- the translations `u_y` and `v_x`
  choose u hu using fun y => bar_surjective R (θ (gen S y))
  choose v hv using fun x => (θ.surjective.comp (bar_surjective S)) (gen R x)
  -- the equation (2)
  have two (t : Word Y) : bar R (subst u t) = θ (bar S t) := by
    rw [bar, val_subst, bar, ← MulEquiv.coe_toMonoidHom, map_val]
    exact congrArg (fun φ => val φ t) (funext hu)
  -- the finite set `T₀`
  let back (x : X) : Word X := (x, false) :: subst u (v x)
  let T₀ : Set (Word X) := subst u '' S ∪ Set.range back
  have finT : T₀.Finite := (hS.image _).union (Set.finite_range _)
  have consT : ∀ t ∈ T₀, bar R t = 1 := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨x, rfl⟩)
    · rw [two, bar_relator hs, map_one]
    · change val (gen R) ((x, false) :: subst u (v x)) = 1
      rw [val_cons]
      change (gen R x)⁻¹ * bar R (subst u (v x)) = 1
      rw [two]
      exact inv_mul_eq_one.2 (hv x).symm
  -- the relators used
  choose A A1 A2 A3 using fun t : T₀ => finitely_many_used (consT t.1 t.2)
  have := finT.to_subtype
  let R₀ : Set (Word X) := ⋃ t, A t
  have sub : R₀ ⊆ R := Set.iUnion_subset A1
  have T1 : ∀ t ∈ T₀, bar R₀ t = 1 := fun t ht =>
    bar_mono (Set.subset_iUnion A ⟨t, ht⟩) (A3 ⟨t, ht⟩)
  -- the maps `q` and `φ`
  let q : Pres R₀ →* Pres R := dyck (gen R) fun r hr => bar_relator (sub hr)
  have qbar (t : Word X) : q (bar R₀ t) = bar R t := dyck_bar _ _ t
  let φ : Pres S →* Pres R₀ := dyck (fun y => bar R₀ (u y)) fun s hs => by
    have := T1 _ (Or.inl ⟨s, hs, rfl⟩)
    rwa [bar, val_subst] at this
  have φbar (t : Word Y) : φ (bar S t) = bar R₀ (subst u t) := by
    refine (dyck_bar _ _ t).trans ?_
    rw [bar, val_subst]; rfl
  have comp : q.comp φ = θ.toMonoidHom := hom_ext fun y => by
    change q (φ (gen S y)) = θ (gen S y)
    rw [← hu y, ← qbar]
    exact congrArg q (dyck_gen _ _ y)
  have onto : Function.Surjective φ := by
    have gens (x : X) : φ (bar S (v x)) = gen R₀ x := by
      have := T1 _ (Or.inr ⟨x, rfl⟩)
      rw [bar, val_cons] at this
      rw [φbar]
      exact (inv_mul_eq_one.1 this).symm
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
      Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, gens x⟩
  have inj : ∀ g, q g = 1 → g = 1 := by
    intro g hg
    obtain ⟨h, rfl⟩ := onto g
    have : θ h = 1 := (DFunLike.congr_fun comp h).symm.trans hg
    rw [(map_eq_one_iff θ θ.injective).1 this, map_one]
  have fin : ∀ r ∈ R, bar R₀ r = 1 := fun r hr => inj _ ((qbar r).trans (bar_relator hr))
  refine ⟨R₀, sub, Set.finite_iUnion A2, fin,
    le_antisymm (Subgroup.normalClosure_mono (Set.image_mono sub))
      (Subgroup.normalClosure_le_normal ?_)⟩
  rintro _ ⟨r, hr, rfl⟩
  exact bar_eq_one.1 (fin r hr)

/-- The remark in the statement: `X` must be finite. The group `⟨x₀, x₁, … | x₀, x₁, …⟩` is trivial,
and no finite set of these relators has all the others as consequences. -/
theorem infinite_alphabet :
    let R : Set (Word ℕ) := Set.range fun n => [(n, true)]
    Subsingleton (Pres R) ∧ ∀ R₀ ⊆ R, R₀.Finite → ∃ r ∈ R, bar R₀ r ≠ 1 := by
  intro R
  constructor
  · have : MonoidHom.id (Pres R) = 1 := hom_ext fun n => by
      have h : bar R [(n, true)] = 1 := bar_relator ⟨n, rfl⟩
      simpa [bar, val] using h
    exact ⟨fun a b => (DFunLike.congr_fun this a).trans (DFunLike.congr_fun this b).symm⟩
  · intro R₀ sub fin
    have inj : Function.Injective fun n : ℕ => [(n, true)] := fun a b h => by simpa using h
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finite fin
    refine ⟨_, ⟨m, rfl⟩, fun h => ?_⟩
    let φ : ℕ → Multiplicative ℤ := fun n => if n = m then Multiplicative.ofAdd 1 else 1
    have hφ : ∀ r ∈ R₀, val φ r = 1 := by
      intro r hr
      obtain ⟨n, rfl⟩ := sub hr
      have : n ≠ m := by rintro rfl; exact hm hr
      simp [val, φ, this]
    have := dyck_bar φ hφ [(m, true)]
    rw [h, map_one] at this
    simp only [val, φ, List.map_cons, List.map_nil, List.prod_singleton, cond, ite_true] at this
    exact absurd this (by decide)

end Arche.Lessons.GroupProofs.FreePresentations2.FinitelyManyRelators
