import Mathlib

namespace Arche.Lessons.Ramsey.Infinite

open Set Filter
variable {X C : Type*} [Finite C]

lemma pigeon {S : Set X} (h : S.Infinite) (f : X → C) :
    ∃ c, (S ∩ {x | f x = c}).Infinite := by
  let := h.to_subtype
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber (fun x : S => f x)
  refine ⟨c, ?_⟩
  exact ((Set.infinite_coe_iff.mp hc).image Subtype.val_injective.injOn).mono
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x.property, hx⟩)

omit [Finite C] in
/-- Iterate a choice of point, colour and infinite remainder. -/
lemma thin {S : Set X} (h : S.Infinite) (P : X → C → Set X → Prop)
    (step : ∀ T : Set X, T.Infinite → ∃ x ∈ T, ∃ c U,
      Set.Infinite U ∧ U ⊆ T ∧ x ∉ U ∧ P x c U) :
    ∃ (x : ℕ → X) (c : ℕ → C) (U : ℕ → Set X),
      Function.Injective x ∧ (∀ i, x i ∈ S) ∧ (∀ i, P (x i) (c i) (U i)) ∧
      ∀ i j, i < j → x j ∈ U i := by
  let A := {T : Set X // T.Infinite}
  have next (T : A) : ∃ (x : X) (c : C) (U : A),
      x ∈ T.val ∧ U.val ⊆ T.val ∧ x ∉ U.val ∧ P x c U.val := by
    obtain ⟨x,hx,c,U,hu,h₁,h₂,h₃⟩ := step T.val T.property
    exact ⟨x,c,⟨U,hu⟩,hx,h₁,h₂,h₃⟩
  choose x c u H using next
  let t (i : ℕ) := u^[i] (⟨S,h⟩ : A)
  have succ (i : ℕ) : t (i+1) = u (t i) := Function.iterate_succ_apply' ..
  have dec : Antitone (fun i => (t i).val) :=
    antitone_nat_of_succ_le fun i => by simp only [succ]; exact (H (t i)).2.1
  have later (i j : ℕ) (hij : i < j) : x (t j) ∈ (u (t i)).val := by
    rw [← succ]
    exact dec hij (H (t j)).1
  refine ⟨x ∘ t, c ∘ t, fun i => (u (t i)).val, ?_,
    fun i => dec (Nat.zero_le i) (H (t i)).1, fun i => (H (t i)).2.2.2, later⟩
  have ne (i j : ℕ) (lt : i < j) : x (t i) ≠ x (t j) :=
    fun e => (H (t i)).2.2.1 (e.symm ▸ later i j lt)
  intro i j e
  exact le_antisymm (le_of_not_gt fun l => ne j i l e.symm) (le_of_not_gt fun l => ne i j l e)

def MonoPairs (f : X → X → C) :=
  ∃ Y : Set X, Y.Infinite ∧ ∃ c, ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → f a b = c

omit [Finite C] in
private lemma finish {f : X → X → C} (sym : ∀ a b, f a b = f b a)
    (x : ℕ → X) (I : Set ℕ) (hi : I.Infinite) (c : C)
    (h : ∀ i ∈ I, ∀ j ∈ I, i < j → x i ≠ x j ∧ f (x i) (x j) = c) : MonoPairs f := by
  refine ⟨x '' I, hi.image ?_, c, ?_⟩
  · intro i a j b e
    exact le_antisymm (le_of_not_gt fun l => (h j b i a l).1 e.symm)
      (le_of_not_gt fun l => (h i a j b l).1 e)
  rintro _ ⟨i,a,rfl⟩ _ ⟨j,b,rfl⟩ ne
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg x e)) with l|l
  · exact (h i a j b l).2
  exact (sym ..).trans (h j b i a l).2

variable [Infinite X] (f : X → X → C) (sym : ∀ a b, f a b = f b a)
include sym

/-- comb.ramsey.infinite.proof-by-successive-choices -/
theorem successive : MonoPairs f := by
  obtain ⟨x,c,U,inj,_,hc,hl⟩ := thin (Set.infinite_univ (α := X))
    (fun x c U => ∀ y ∈ U, f x y = c) (by
      intro T ht
      obtain ⟨x,hx⟩ := ht.nonempty
      obtain ⟨c,H⟩ := pigeon (ht.sdiff (finite_singleton x)) (f x)
      exact ⟨x,hx,c,_,H,fun _ h => h.1.1,fun h => h.1.2 rfl,fun _ h => h.2⟩)
  obtain ⟨d,hd⟩ := pigeon infinite_univ c
  exact finish sym x _ hd d fun i a j _ l =>
    ⟨inj.ne l.ne, (hc i _ (hl i j l)).trans a.2⟩

/-- comb.ramsey.infinite.proof-by-an-ultrafilter -/
theorem ultra : MonoPairs f := by
  let F : Filter X := hyperfilter X
  have cell (x : X) : ∃! c, ∀ᶠ y in F, x ≠ y ∧ f x y = c := by
    have ne : ∀ᶠ y in F, x ≠ y := hyperfilter_le_cofinite
      (show {y | x ≠ y}ᶜ.Finite by exact (finite_singleton x).subset fun y hy => (not_not.mp hy).symm)
    obtain ⟨c,hc⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter X)
      (P := fun c y => x ≠ y ∧ f x y = c)).mp (ne.mono fun y hy => ⟨_,hy,rfl⟩)
    refine ⟨c,hc,fun d hd => ?_⟩
    obtain ⟨y,a,b⟩ := (hd.and hc).exists
    exact a.2.symm.trans b.2
  choose g hg using fun x => (cell x).exists
  obtain ⟨c,hc⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter X)
    (P := fun c x => g x = c)).mp (Eventually.of_forall fun x => ⟨_,rfl⟩)
  obtain ⟨x,_,h⟩ := exists_seq_of_forall_finset_exists (fun x => g x = c)
    (fun x y => x ≠ y ∧ f x y = c) (by
      intro s hs
      have all : ∀ᶠ y in F, ∀ x ∈ (s : Set X), x ≠ y ∧ f x y = c :=
        (eventually_all_finite s.finite_toSet).mpr fun x hx => hs x hx ▸ hg x
      exact (hc.and all).exists)
  exact finish sym x univ infinite_univ c fun i _ j _ => h i j

end Arche.Lessons.Ramsey.Infinite
