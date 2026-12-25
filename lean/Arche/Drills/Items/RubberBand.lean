import Arche.Developments.RubberBand.Claim2
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.RubberBand
open Arche.Developments.RubberBand (IsSmallestAround IsClosure)

/-!
Certificates for the drills of `library/drills/dev.grp.order.closure-operator.rubber-band.yaml`.

`IsSmallestAround F A M` says that `M` is a member of the family `F` that contains `A` and lies in every
member that contains `A`. `IsClosure c` lists the three properties of a closure operator.
-/

/-! ### Is there a smallest one? -/

/-- Around every subset there is a smallest member. -/
def HasSmallest {X : Type*} (F : Set (Set X)) : Prop := ∀ A, ∃ M, IsSmallestAround F A M

/-- The whole set is a member, and intersections of members are members. -/
def InterClosed {X : Type*} (F : Set (Set X)) : Prop :=
  Set.univ ∈ F ∧ ∀ S : Set (Set X), S ⊆ F → S.Nonempty → ⋂₀ S ∈ F

/-- The straight lines of the plane: the solutions of `ax + by = c`, where `a` and `b` are not both
`0`. -/
def IsLine (L : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ L = {p | a * p.1 + b * p.2 = c}

/-- The empty set, the single points, the straight lines and the whole plane. -/
def flats : Set (Set (ℝ × ℝ)) := {M | M = ∅ ∨ (∃ p, M = {p}) ∨ IsLine M ∨ M = Set.univ}

/-- The sets with at most two points, and the whole plane. -/
def small : Set (Set (ℝ × ℝ)) := {M | M.encard ≤ 2 ∨ M = Set.univ}

/-- A line that contains two points of another line contains all of it. -/
theorem line_subset {L M : Set (ℝ × ℝ)} (hL : IsLine L) (hM : IsLine M) {p q : ℝ × ℝ}
    (hpq : p ≠ q) (pL : p ∈ L) (qL : q ∈ L) (pM : p ∈ M) (qM : q ∈ M) : L ⊆ M := by
  obtain ⟨a, b, c, hab, rfl⟩ := hL
  obtain ⟨a', b', c', -, rfl⟩ := hM
  intro x hx
  simp only [Set.mem_ofPred_eq] at *
  have det : (x.1 - p.1) * (q.2 - p.2) - (x.2 - p.2) * (q.1 - p.1) = 0 := by
    rcases hab with h | h <;> refine (mul_eq_zero.1 ?_).resolve_left h
    · linear_combination (q.2 - p.2) * (hx - pL) - (x.2 - p.2) * (qL - pL)
    · linear_combination (x.1 - p.1) * (qL - pL) - (q.1 - p.1) * (hx - pL)
  have hd : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hpq (Prod.ext (by linarith [h.1]) (by linarith [h.2]))
  have : a' * (x.1 - p.1) + b' * (x.2 - p.2) = 0 := by
    rcases hd with h | h <;> refine (mul_eq_zero.1 ?_).resolve_left h
    · linear_combination (x.1 - p.1) * (qM - pM) - b' * det
    · linear_combination (x.2 - p.2) * (qM - pM) + a' * det
  linear_combination this + pM

/-- Through two different points there is a line. -/
theorem exists_line (p q : ℝ × ℝ) (hpq : p ≠ q) : ∃ L, IsLine L ∧ p ∈ L ∧ q ∈ L := by
  refine ⟨_, ⟨q.2 - p.2, -(q.1 - p.1), (q.2 - p.2) * p.1 - (q.1 - p.1) * p.2, ?_, rfl⟩, ?_, ?_⟩
  · by_contra h
    push Not at h
    exact hpq (Prod.ext (by linarith [h.2]) (by linarith [h.1]))
  · simp only [Set.mem_ofPred_eq]; ring
  · simp only [Set.mem_ofPred_eq]; ring

/-- Two different lines have at most one point in common. -/
theorem lines_meet {L M : Set (ℝ × ℝ)} (hL : IsLine L) (hM : IsLine M) (h : L ≠ M) :
    (L ∩ M).Subsingleton := by
  intro p hp q hq
  by_contra hpq
  exact h (Set.Subset.antisymm (line_subset hL hM hpq hp.1 hq.1 hp.2 hq.2)
    (line_subset hM hL hpq hp.2 hq.2 hp.1 hq.1))

/-- The first family: around a set there is `∅`, or the point, or the line, or the plane. -/
theorem flats_smallest : HasSmallest flats := by
  intro A
  by_cases hs : A.Subsingleton
  · refine ⟨A, ?_, subset_rfl, fun _ _ h => h⟩
    rcases hs.eq_empty_or_singleton with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · obtain ⟨p, hp, q, hq, hpq⟩ := Set.not_subsingleton_iff.1 hs
    -- a member with two different points is a line or the plane
    have big : ∀ N ∈ flats, A ⊆ N → IsLine N ∨ N = Set.univ := by
      rintro N (rfl | ⟨x, rfl⟩ | h) hN
      · exact (hN hp).elim
      · exact absurd ((hN hp : p = x).trans (hN hq : q = x).symm) hpq
      · exact h
    obtain ⟨L, hL, pL, qL⟩ := exists_line p q hpq
    by_cases hA : A ⊆ L
    · refine ⟨L, .inr (.inr (.inl hL)), hA, fun N hN h => ?_⟩
      rcases big N hN h with h' | rfl
      · exact line_subset hL h' hpq pL qL (h hp) (h hq)
      · exact Set.subset_univ _
    · refine ⟨Set.univ, .inr (.inr (.inr rfl)), Set.subset_univ _, fun N hN h => ?_⟩
      rcases big N hN h with h' | rfl
      · exact absurd (h.trans (line_subset h' hL hpq (h hp) (h hq) pL qL)) hA
      · exact subset_rfl

/-- Drill `dev.grp.order.closure-operator.rubber-band/smallest-member-around`, for the plane `ℝ × ℝ`.
Options 0, 1 and 3 have a smallest member around every subset; the infinite sets (option 2) and the sets
without the origin (option 4) do not. Then the explanation: the condition is that the whole plane is a
member and intersections of members are; two different lines have at most one point in common; a set with
at most two points meets any set in at most two; intersections of sets with the origin contain it; for each
point `p` two infinite sets have only `p` in common, and there is no smallest infinite set around `{p}`; no
member of the last family contains a set with the origin. -/
theorem smallest_member_around :
    (HasSmallest flats ∧ HasSmallest small ∧ ¬ HasSmallest {M : Set (ℝ × ℝ) | M.Infinite} ∧
      HasSmallest {M : Set (ℝ × ℝ) | (0, 0) ∈ M} ∧ ¬ HasSmallest {M : Set (ℝ × ℝ) | (0, 0) ∉ M}) ∧
    (∀ F : Set (Set (ℝ × ℝ)), HasSmallest F ↔ InterClosed F) ∧
    (∀ L M, IsLine L → IsLine M → L ≠ M → (L ∩ M).Subsingleton) ∧
    (∀ M N : Set (ℝ × ℝ), M.encard ≤ 2 → (M ∩ N).encard ≤ 2) ∧
    (∀ S : Set (Set (ℝ × ℝ)), (∀ M ∈ S, (0, 0) ∈ M) → (0, 0) ∈ ⋂₀ S) ∧
    (∀ p : ℝ × ℝ, (∃ M N : Set (ℝ × ℝ), M.Infinite ∧ N.Infinite ∧ M ∩ N = {p}) ∧
      ¬ ∃ M, IsSmallestAround {M : Set (ℝ × ℝ) | M.Infinite} {p} M) ∧
    (∀ A M : Set (ℝ × ℝ), (0, 0) ∈ A → A ⊆ M → ¬ (0, 0) ∉ M) := by
  have crit : ∀ F : Set (Set (ℝ × ℝ)), HasSmallest F ↔ InterClosed F :=
    fun F => Arche.Developments.RubberBand.Claim2.certificate F
  have two : ∀ M N : Set (ℝ × ℝ), M.encard ≤ 2 → (M ∩ N).encard ≤ 2 :=
    fun M N h => (Set.encard_le_encard Set.inter_subset_left).trans h
  have org : ∀ S : Set (Set (ℝ × ℝ)), (∀ M ∈ S, (0, 0) ∈ M) → (0, 0) ∈ ⋂₀ S := fun _ h => h
  have infin : ∀ p : ℝ × ℝ, ¬ ∃ M, IsSmallestAround {M : Set (ℝ × ℝ) | M.Infinite} {p} M := by
    rintro p ⟨M, hM, hp, h⟩
    -- take another point of `M` away
    obtain ⟨q, hq, hne⟩ := hM.exists_notMem_finset {p}
    have hM' : (M \ {q}).Infinite := hM.sdiff (Set.finite_singleton q)
    have := h (M \ {q}) hM' (Set.singleton_subset_iff.2
      ⟨hp rfl, fun e => hne (Finset.mem_singleton.2 (Set.mem_singleton_iff.1 e).symm)⟩) hq
    exact this.2 rfl
  have none : ∀ A M : Set (ℝ × ℝ), (0, 0) ∈ A → A ⊆ M → ¬ (0, 0) ∉ M := fun _ _ h h' k => k (h' h)
  refine ⟨⟨flats_smallest, ?_, fun h => infin 0 (h _), ?_, fun h => ?_⟩, crit,
    fun L M => lines_meet, two, org, fun p => ⟨?_, infin p⟩, none⟩
  · refine (crit _).2 ⟨.inr rfl, fun S hS _ => ?_⟩
    by_cases h : ∃ M ∈ S, M.encard ≤ 2
    · obtain ⟨M, hM, h2⟩ := h
      exact .inl ((Set.encard_le_encard (Set.sInter_subset_of_mem hM)).trans h2)
    · push Not at h
      exact .inr (Set.sInter_eq_univ.2 fun M hM => (hS hM).resolve_left (not_le.2 (h M hM)))
  · exact (crit _).2 ⟨trivial, fun S hS _ => org S hS⟩
  · obtain ⟨M, hM, hA, -⟩ := h {(0, 0)}
    exact none _ M rfl hA hM
  · refine ⟨Set.range fun t : ℝ => (t, p.2), Set.range fun t : ℝ => (p.1, t),
      Set.infinite_range_of_injective fun s t h => (Prod.ext_iff.1 h).1,
      Set.infinite_range_of_injective fun s t h => (Prod.ext_iff.1 h).2, ?_⟩
    ext x
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨t, h⟩⟩
      exact Prod.ext (Prod.ext_iff.1 h).1.symm rfl
    · rintro rfl
      exact ⟨⟨x.1, rfl⟩, ⟨x.2, rfl⟩⟩

/-- The families of the drill: they contain `X`, and with any two members their intersection. -/
def families (X : Type*) : Set (Set (Set X)) :=
  {F | Set.univ ∈ F ∧ ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F}

/-- A set with the elements `a` and `b` and no others has the subsets `∅`, `{a}`, `{b}` and itself. -/
theorem subsets_of_pair {X : Type*} {a b : X} (h : ∀ x, x = a ∨ x = b) (A : Set X) :
    A = ∅ ∨ A = {a} ∨ A = {b} ∨ A = Set.univ := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · refine .inr (.inr (.inr (Set.eq_univ_of_forall fun x => ?_)))
    rcases h x with rfl | rfl <;> assumption
  · refine .inr (.inl (Set.Subset.antisymm (fun x hx => ?_) (Set.singleton_subset_iff.2 ha)))
    rcases h x with rfl | rfl
    · rfl
    · exact absurd hx hb
  · refine .inr (.inr (.inl (Set.Subset.antisymm (fun x hx => ?_) (Set.singleton_subset_iff.2 hb))))
    rcases h x with rfl | rfl
    · exact absurd hx ha
    · rfl
  · refine .inl (Set.eq_empty_of_forall_notMem fun x hx => ?_)
    rcases h x with rfl | rfl <;> contradiction

/-- The families on a set with one element. -/
theorem families_one {X : Type*} (a : X) (h : ∀ x, x = a) :
    families X = {{Set.univ}, {Set.univ, ∅}} := by
  have sub : ∀ A : Set X, A = ∅ ∨ A = Set.univ := by
    intro A
    rcases A.eq_empty_or_nonempty with e | ⟨x, hx⟩
    · exact .inl e
    · exact .inr (Set.eq_univ_of_forall fun y => by rwa [h y, ← h x])
  ext F
  constructor
  · rintro ⟨hu, -⟩
    by_cases he : ∅ ∈ F
    · refine .inr (Set.Subset.antisymm (fun A _ => ?_) ?_)
      · exact (sub A).symm
      · rintro _ (rfl | rfl) <;> assumption
    · refine .inl (Set.Subset.antisymm (fun A hA => ?_) (Set.singleton_subset_iff.2 hu))
      exact (sub A).resolve_left fun e => he (e ▸ hA)
  · rintro (rfl | rfl)
    · refine ⟨rfl, ?_⟩
      rintro _ rfl _ rfl
      exact Set.inter_self _
    · refine ⟨.inl rfl, ?_⟩
      rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp

/-- The only choice that is forbidden if `X` has two elements. -/
theorem forbidden {X : Type*} {a b : X} (hab : a ≠ b) (h : ∀ x, x = a ∨ x = b) (F : Set (Set X))
    (hu : Set.univ ∈ F) : F ∉ families X ↔ {a} ∈ F ∧ {b} ∈ F ∧ ∅ ∉ F := by
  have dis : ({a} : Set X) ∩ {b} = ∅ := Set.singleton_inter_eq_empty.2 hab
  have dis' : ({b} : Set X) ∩ {a} = ∅ := Set.singleton_inter_eq_empty.2 hab.symm
  constructor
  · intro hF
    by_contra k
    refine hF ⟨hu, fun A hA B hB => ?_⟩
    have k' : {a} ∈ F → {b} ∈ F → ∅ ∈ F := fun h1 h2 => by_contra fun h3 => k ⟨h1, h2, h3⟩
    rcases subsets_of_pair h A with rfl | rfl | rfl | rfl <;>
      rcases subsets_of_pair h B with rfl | rfl | rfl | rfl <;>
      simp only [Set.empty_inter, Set.inter_empty, Set.univ_inter, Set.inter_univ, Set.inter_self,
        dis, dis'] <;> first | assumption | exact k' ‹_› ‹_›
  · rintro ⟨h1, h2, h3⟩ ⟨-, hF⟩
    exact h3 (dis ▸ hF _ h1 _ h2)

/-- If `X` has two elements, `8` families contain `X`: one chooses some of `∅`, `{a}`, `{b}`. -/
theorem eight {X : Type*} {a b : X} (hab : a ≠ b) (h : ∀ x, x = a ∨ x = b) :
    {F : Set (Set X) | Set.univ ∈ F}.ncard = 8 := by
  have na : Set.univ ≠ ({a} : Set X) := fun e => hab (e.subset (Set.mem_univ b)).symm
  have nb : Set.univ ≠ ({b} : Set X) := fun e => hab (e.subset (Set.mem_univ a))
  have ne : (Set.univ : Set X) ≠ ∅ := fun e => (e.subset (Set.mem_univ a)).elim
  have hu : Set.univ ∉ ({∅, {a}, {b}} : Set (Set X)) := by
    rintro (e | e | e)
    · exact ne e
    · exact na e
    · exact nb e
  have im : {F : Set (Set X) | Set.univ ∈ F} = insert Set.univ '' 𝒫 {∅, {a}, {b}} := by
    ext F
    constructor
    · intro hF
      refine ⟨F \ {Set.univ}, fun A hA => ?_, Set.insert_sdiff_self_of_mem hF⟩
      rcases subsets_of_pair h A with e | e | e | e
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      · exact absurd e hA.2
    · rintro ⟨G, -, rfl⟩
      exact Set.mem_insert _ _
  rw [im, Set.InjOn.ncard_image, Set.ncard_powerset _ (Set.toFinite _)]
  · have three : ({∅, {a}, {b}} : Set (Set X)).ncard = 3 :=
      Set.ncard_eq_three.2 ⟨∅, {a}, {b}, (Set.singleton_nonempty a).ne_empty.symm,
        (Set.singleton_nonempty b).ne_empty.symm, fun e => hab (Set.singleton_injective e), rfl⟩
    rw [three]
    rfl
  · intro G hG H hH e
    rw [← Set.insert_sdiff_self_of_notMem (fun k => hu (hG k)),
      ← Set.insert_sdiff_self_of_notMem (fun k => hu (hH k)), e]

/-- Drill `dev.grp.order.closure-operator.rubber-band/how-many-families`. For every set with one element
there are `2` such families, and for every set with two elements `7`. If `X` has only the element `a`, they
are `{X}` and `{X, ∅}`. If `X` consists of the different elements `a` and `b`, a family that contains `X` is
one of them exactly if it does not contain `{a}` and `{b}` without `∅`; there are `8` families that contain
`X`. -/
theorem how_many_families :
    ((∀ X : Type*, Nat.card X = 1 → (families X).ncard = 2) ∧
      (∀ X : Type*, Nat.card X = 2 → (families X).ncard = 7)) ∧
    (∀ (X : Type*) (a : X), (∀ x, x = a) → families X = {{Set.univ}, {Set.univ, ∅}}) ∧
    (∀ (X : Type*) (a b : X), a ≠ b → (∀ x, x = a ∨ x = b) →
      {F : Set (Set X) | Set.univ ∈ F}.ncard = 8 ∧
      ∀ F : Set (Set X), Set.univ ∈ F → (F ∉ families X ↔ {a} ∈ F ∧ {b} ∈ F ∧ ∅ ∉ F)) := by
  refine ⟨⟨fun X hX => ?_, fun X hX => ?_⟩, fun X a h => families_one a h,
    fun X a b hab h => ⟨eight hab h, forbidden hab h⟩⟩
  · obtain ⟨hs, ⟨a⟩⟩ := Nat.card_eq_one_iff_unique.1 hX
    rw [families_one a fun x => Subsingleton.elim x a, Set.ncard_pair]
    intro e
    have : (∅ : Set X) = Set.univ := e.symm.subset (.inr rfl)
    exact (this.symm.subset (Set.mem_univ a)).elim
  · obtain ⟨a, b, hab, h⟩ := Nat.card_eq_two_iff.1 hX
    have h : ∀ x, x = a ∨ x = b := fun x => h.symm.subset (Set.mem_univ x)
    have e : families X = {F : Set (Set X) | Set.univ ∈ F} \ {{Set.univ, {a}, {b}}} := by
      ext F
      constructor
      · refine fun hF => ⟨hF.1, ?_⟩
        rintro rfl
        refine (forbidden hab h _ hF.1).2 ⟨by simp, by simp, ?_⟩ hF
        rintro (e | e | e)
        · exact (e.symm.subset (Set.mem_univ a)).elim
        · exact (Set.singleton_nonempty a).ne_empty e.symm
        · exact (Set.singleton_nonempty b).ne_empty e.symm
      · rintro ⟨hu, hne⟩
        by_contra hF
        obtain ⟨h1, h2, h3⟩ := (forbidden hab h F hu).1 hF
        refine hne (Set.Subset.antisymm (fun A hA => ?_) ?_)
        · rcases subsets_of_pair h A with rfl | e | e | e
          · exact absurd hA h3
          · exact .inr (.inl e)
          · exact .inr (.inr e)
          · exact .inl e
        · rintro _ (rfl | rfl | rfl) <;> assumption
    have hm : ({Set.univ, {a}, {b}} : Set (Set X)) ∈ {F : Set (Set X) | Set.univ ∈ F} :=
      Set.mem_insert _ _
    rw [e, Set.ncard_sdiff_singleton_of_mem hm, eight hab h]

/-! ### Is it a closure? -/

/-- The six maps of the drill, in the order of the options. -/
def maps : Fin 6 → Set ℤ → Set ℤ := ![
  fun A => A ∪ {0},
  fun A => {x | ∃ a ∈ A, x = a ∨ x = -a},
  fun A => {x | ∃ a ∈ A, x = a ∨ x = a + 1},
  fun A => Aᶜ,
  fun A => {x | A.Finite → x ∈ A},
  fun A => {x | x ∈ A ∧ Even x}]

/-- Drill `dev.grp.order.closure-operator.rubber-band/which-maps-close`. Options 0, 1 and 4 are closure
operators on the subsets of `ℤ`; options 2, 3 and 5 are not. The fifth map gives `A` for a finite `A` and
`ℤ` for every other `A`. The third gives `{0, 1}` for `{0}` and `{0, 1, 2}` the second time. The fourth never
contains a nonempty `A`, and the last one contains no odd number of `A`. -/
theorem which_maps_close :
    (IsClosure (maps 0) ∧ IsClosure (maps 1) ∧ ¬ IsClosure (maps 2) ∧ ¬ IsClosure (maps 3) ∧
      IsClosure (maps 4) ∧ ¬ IsClosure (maps 5)) ∧
    (∀ A : Set ℤ, (A.Finite → maps 4 A = A) ∧ (A.Infinite → maps 4 A = Set.univ)) ∧
    (maps 2 {0} = {0, 1} ∧ maps 2 (maps 2 {0}) = {0, 1, 2}) ∧
    (∀ A : Set ℤ, A.Nonempty → ¬ A ⊆ maps 3 A) ∧
    (∀ (A : Set ℤ) (x : ℤ), x ∈ A → Odd x → x ∉ maps 5 A) := by
  have h4 : ∀ A : Set ℤ, (A.Finite → maps 4 A = A) ∧ (A.Infinite → maps 4 A = Set.univ) :=
    fun A => ⟨fun h => Set.ext fun _ => ⟨fun k => k h, fun k _ => k⟩,
      fun h => Set.eq_univ_of_forall fun _ k => absurd k h⟩
  have h2 : maps 2 {0} = {0, 1} ∧ maps 2 (maps 2 {0}) = {0, 1, 2} := by
    have e : maps 2 {0} = {0, 1} := by ext x; simp [maps]
    refine ⟨e, ?_⟩
    rw [e]
    ext x
    simp only [maps, Matrix.cons_val, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    omega
  have h3 : ∀ A : Set ℤ, A.Nonempty → ¬ A ⊆ maps 3 A := fun A ⟨x, hx⟩ h => h hx hx
  have h5 : ∀ (A : Set ℤ) (x : ℤ), x ∈ A → Odd x → x ∉ maps 5 A :=
    fun A x _ ho h => Int.not_even_iff_odd.2 ho h.2
  refine ⟨⟨⟨fun A => Set.subset_union_left, fun A B h => Set.union_subset_union_left _ h, fun A => ?_⟩,
    ⟨fun A x hx => ⟨x, hx, .inl rfl⟩, fun A B h x ⟨a, ha, hx⟩ => ⟨a, h ha, hx⟩, fun A => ?_⟩,
    fun h => ?_, fun h => h3 {0} ⟨0, rfl⟩ (h.subset _), ⟨fun A x hx _ => hx, ?_, fun A => ?_⟩,
    fun h => h5 {1} 1 rfl odd_one (h.subset _ rfl)⟩, h4, h2, h3, h5⟩
  · change (A ∪ {0}) ∪ {0} = A ∪ {0}
    rw [Set.union_assoc, Set.union_self]
  · ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl | rfl⟩, rfl | rfl⟩
      · exact ⟨_, ha, .inl rfl⟩
      · exact ⟨_, ha, .inr rfl⟩
      · exact ⟨_, ha, .inr rfl⟩
      · exact ⟨a, ha, .inl (neg_neg a)⟩
    · exact fun hx => ⟨x, hx, .inl rfl⟩
  · have := h.idem {0}
    rw [h2.2, h2.1] at this
    have h' : (2 : ℤ) ∈ ({0, 1} : Set ℤ) := this ▸ (by simp)
    simp at h'
  · exact fun A B h x hx hB => h (hx (hB.subset h))
  · by_cases h : A.Finite
    · rw [(h4 A).1 h, (h4 A).1 h]
    · rw [(h4 A).2 h, (h4 _).2 Set.infinite_univ]

/-- The linear span in `ℝ`. -/
def spanR (A : Set ℝ) : Set ℝ := (Submodule.span ℝ A : Submodule ℝ ℝ)

/-- A span is a closure operator. -/
theorem span_closure (V : Type*) [AddCommGroup V] [Module ℝ V] :
    IsClosure fun A : Set V => ((Submodule.span ℝ A : Submodule ℝ V) : Set V) :=
  ⟨fun _ => Submodule.subset_span, fun _ _ h => Submodule.span_mono h,
    fun A => by rw [Submodule.span_eq]⟩

/-- Drill `dev.grp.order.closure-operator.rubber-band/two-sets-with-one-closure`. For every closure
operator on the subsets of any set, and all `A` and `B` with `c(A) = c(B)`, options 0 and 2 hold. Options 1 and
3 fail for the linear span in `ℝ`, with `A = {1}` and `B = {2}`: the spans are equal, the intersection is
empty, its span is `{0}`, and neither set contains the other. -/
theorem two_sets_with_one_closure :
    (∀ (X : Type*) (c : Set X → Set X), IsClosure c → ∀ A B, c A = c B →
      c (A ∪ B) = c A ∧ A ⊆ c B) ∧
    (IsClosure spanR ∧ spanR {1} = spanR {2} ∧ ({1} : Set ℝ) ∩ {2} = ∅ ∧ spanR ∅ = {0} ∧
      spanR ({1} ∩ {2}) ≠ spanR {1} ∧ ¬ (({1} : Set ℝ) ⊆ {2} ∨ ({2} : Set ℝ) ⊆ {1})) := by
  have disj : ({1} : Set ℝ) ∩ {2} = ∅ := by
    rw [Set.singleton_inter_eq_empty]; norm_num
  have e0 : spanR ∅ = {0} := by simp [spanR]
  refine ⟨fun X c hc A B h => ⟨Set.Subset.antisymm ?_ (hc.mono _ _ Set.subset_union_left),
    h ▸ hc.subset A⟩, span_closure ℝ, ?_, disj, e0, ?_, ?_⟩
  · have := hc.mono _ _ (Set.union_subset (hc.subset A) (h ▸ hc.subset B))
    rwa [hc.idem] at this
  · have : ({2} : Set ℝ) = {(2 : ℝ) • (1 : ℝ)} := by norm_num
    rw [spanR, spanR, this, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ two_ne_zero)]
  · rw [disj, e0]
    intro h
    have : (1 : ℝ) ∈ ({0} : Set ℝ) := h ▸ (span_closure ℝ).subset {1} rfl
    exact one_ne_zero this
  · norm_num

/-! ### Together and apart -/

/-- Drill `dev.grp.order.closure-operator.rubber-band/two-subgroups-of-twelve`. In the remainders modulo
`12` let `A` be the multiples of `4` and `B` those of `6`. Then `A ∩ B` has `1` element, `A ∪ B` has `4`, and the
smallest subgroup that contains both has `6`. Also: `A = {0, 4, 8}`, `B = {0, 6}`, `A ∩ B = {0}`,
`A ∪ B = {0, 4, 6, 8}`, every subgroup that contains `4` and `6` contains `6 - 4 = 2`, and the smallest one
consists of the six even remainders. -/
theorem two_subgroups_of_twelve :
    let A : Set (ZMod 12) := {x | ∃ k, x = 4 * k}
    let B : Set (ZMod 12) := {x | ∃ k, x = 6 * k}
    ((A ∩ B).ncard = 1 ∧ (A ∪ B).ncard = 4 ∧
      (AddSubgroup.closure (A ∪ B) : Set (ZMod 12)).ncard = 6) ∧
    (A = {0, 4, 8} ∧ B = {0, 6} ∧ A ∩ B = {0} ∧ A ∪ B = {0, 4, 6, 8}) ∧
    ((6 : ZMod 12) - 4 = 2 ∧ ∀ H : AddSubgroup (ZMod 12), 4 ∈ H → 6 ∈ H → 2 ∈ H) ∧
    ((AddSubgroup.closure (A ∪ B) : Set (ZMod 12)) = {x | ∃ k, x = 2 * k} ∧
      {x : ZMod 12 | ∃ k, x = 2 * k} = {0, 2, 4, 6, 8, 10}) := by
  intro A B
  have eA : A = {0, 4, 8} := by
    ext x
    change (∃ k, x = 4 * k) ↔ x = 0 ∨ x = 4 ∨ x = 8
    revert x; decide
  have eB : B = {0, 6} := by
    ext x
    change (∃ k, x = 6 * k) ↔ x = 0 ∨ x = 6
    revert x; decide
  have eI : A ∩ B = {0} := by
    rw [eA, eB]; ext x
    change ((x = 0 ∨ x = 4 ∨ x = 8) ∧ (x = 0 ∨ x = 6)) ↔ x = 0
    revert x; decide
  have eU : A ∪ B = {0, 4, 6, 8} := by
    rw [eA, eB]; ext x
    change ((x = 0 ∨ x = 4 ∨ x = 8) ∨ (x = 0 ∨ x = 6)) ↔ x = 0 ∨ x = 4 ∨ x = 6 ∨ x = 8
    revert x; decide
  have eE : {x : ZMod 12 | ∃ k, x = 2 * k} = {0, 2, 4, 6, 8, 10} := by
    ext x
    change (∃ k, x = 2 * k) ↔ x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 10
    revert x; decide
  have s : (6 : ZMod 12) - 4 = 2 := by decide
  have h2 : ∀ H : AddSubgroup (ZMod 12), 4 ∈ H → 6 ∈ H → 2 ∈ H :=
    fun H h4 h6 => s ▸ H.sub_mem h6 h4
  have eC : (AddSubgroup.closure (A ∪ B) : Set (ZMod 12)) = {x | ∃ k, x = 2 * k} := by
    refine Set.Subset.antisymm ?_ ?_
    · let E : AddSubgroup (ZMod 12) := (AddMonoidHom.mulLeft 2).range
      have : AddSubgroup.closure (A ∪ B) ≤ E := by
        rw [AddSubgroup.closure_le]
        rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · exact ⟨2 * k, by simp only [AddMonoidHom.coe_mulLeft]; ring⟩
        · exact ⟨3 * k, by simp only [AddMonoidHom.coe_mulLeft]; ring⟩
      rintro x hx
      obtain ⟨k, hk⟩ := this hx
      exact ⟨k, hk.symm⟩
    · rintro _ ⟨k, rfl⟩
      have m : (2 : ZMod 12) ∈ AddSubgroup.closure (A ∪ B) :=
        h2 _ (AddSubgroup.subset_closure (.inl ⟨1, by decide⟩))
          (AddSubgroup.subset_closure (.inr ⟨1, by decide⟩))
      have := (AddSubgroup.closure (A ∪ B)).nsmul_mem m k.val
      rwa [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at this
  refine ⟨⟨by rw [eI, Set.ncard_singleton], ?_, ?_⟩, ⟨eA, eB, eI, eU⟩, ⟨s, h2⟩, eC, eE⟩
  · rw [eU, show ({0, 4, 6, 8} : Set (ZMod 12)) = (({0, 4, 6, 8} : Finset (ZMod 12)) : Set _) by simp,
      Set.ncard_coe_finset]
    decide
  · rw [eC, eE, show ({0, 2, 4, 6, 8, 10} : Set (ZMod 12))
      = (({0, 2, 4, 6, 8, 10} : Finset (ZMod 12)) : Set _) by simp, Set.ncard_coe_finset]
    decide

/-- `c(A ∪ B) = c(A) ∪ c(B)` for all `A` and `B`. -/
def Additive {X : Type*} (c : Set X → Set X) : Prop := ∀ A B, c (A ∪ B) = c A ∪ c B

/-- `A ∪ {0}` in `ℕ`. -/
def addZero (A : Set ℕ) : Set ℕ := A ∪ {0}

/-- The numbers that lie between two elements of `A`, these included. -/
def between (A : Set ℝ) : Set ℝ := {x | ∃ a ∈ A, ∃ b ∈ A, a ≤ x ∧ x ≤ b}

/-- The natural numbers that are at least as large as some element of `A`. -/
def above (A : Set ℕ) : Set ℕ := {x | ∃ a ∈ A, a ≤ x}

/-- All `a, f(a), f(f(a)), …` with `a` in `A`. -/
def orbits {X : Type*} (f : X → X) (A : Set X) : Set X := {x | ∃ a ∈ A, ∃ n : ℕ, x = f^[n] a}

/-- The subspace of the plane that is spanned by `A`. -/
def spanPlane (A : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := (Submodule.span ℝ A : Submodule ℝ (ℝ × ℝ))

/-- If each new element is there because of a single old one, or for no reason from `A`, then closing a
union brings nothing extra. -/
theorem additive_of_single {X : Type*} (r : X → X → Prop) (Z : Set X) :
    Additive fun A : Set X => {x | x ∈ Z ∨ ∃ a ∈ A, r a x} := by
  intro A B
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, or_and_right, exists_or]
  exact or_or_distrib_left

/-- Drill `dev.grp.order.closure-operator.rubber-band/when-one-is-enough`. All five are closure
operators. Options 0, 2 and 3 respect unions, the last of these for every set `X` and every map `f`; options 1
and 4 do not. The reason of the explanation is proved in general: if `c(A)` consists of the elements of a fixed
set and of all `x` that stand in a fixed relation to one element of `A`, then `c` respects unions; and the three
are of this form. `1/2` lies in the closure of `{0} ∪ {1}` for option 1 and in neither closure, and `(1, 1)` in
that of `{(1, 0)} ∪ {(0, 1)}` for option 4 and in neither closure. -/
theorem when_one_is_enough.{u, v} :
    (IsClosure addZero ∧ IsClosure between ∧ IsClosure above ∧
      (∀ (X : Type u) (f : X → X), IsClosure (orbits f)) ∧ IsClosure spanPlane) ∧
    (Additive addZero ∧ ¬ Additive between ∧ Additive above ∧
      (∀ (X : Type u) (f : X → X), Additive (orbits f)) ∧ ¬ Additive spanPlane) ∧
    ((∀ (X : Type v) (r : X → X → Prop) (Z : Set X),
        Additive fun A : Set X => {x | x ∈ Z ∨ ∃ a ∈ A, r a x}) ∧
      (∀ A, addZero A = {x | x ∈ ({0} : Set ℕ) ∨ ∃ a ∈ A, a = x}) ∧
      (∀ A, above A = {x | x ∈ (∅ : Set ℕ) ∨ ∃ a ∈ A, a ≤ x}) ∧
      (∀ (X : Type u) (f : X → X) (A : Set X),
        orbits f A = {x | x ∈ (∅ : Set X) ∨ ∃ a ∈ A, ∃ n : ℕ, x = f^[n] a})) ∧
    ((1 / 2 : ℝ) ∈ between ({0} ∪ {1}) ∧ (1 / 2 : ℝ) ∉ between {0} ∧ (1 / 2 : ℝ) ∉ between {1}) ∧
    ((1, 1) ∈ spanPlane ({(1, 0)} ∪ {(0, 1)}) ∧ (1, 1) ∉ spanPlane {(1, 0)} ∧
      (1, 1) ∉ spanPlane {(0, 1)}) := by
  have f0 : ∀ A, addZero A = {x | x ∈ ({0} : Set ℕ) ∨ ∃ a ∈ A, a = x} := by
    intro A; ext x; simp [addZero, or_comm]
  have f2 : ∀ A, above A = {x | x ∈ (∅ : Set ℕ) ∨ ∃ a ∈ A, a ≤ x} := by
    intro A; ext x; simp [above]
  have f3 : ∀ (X : Type u) (f : X → X) (A : Set X),
      orbits f A = {x | x ∈ (∅ : Set X) ∨ ∃ a ∈ A, ∃ n : ℕ, x = f^[n] a} := by
    intro X f A; ext x; simp [orbits]
  have b : (1 / 2 : ℝ) ∈ between ({0} ∪ {1}) ∧ (1 / 2 : ℝ) ∉ between {0} ∧
      (1 / 2 : ℝ) ∉ between {1} := by
    refine ⟨⟨0, .inl rfl, 1, .inr rfl, by norm_num, by norm_num⟩, ?_, ?_⟩
    · rintro ⟨_, rfl, _, rfl, -, h⟩; norm_num at h
    · rintro ⟨_, rfl, _, rfl, h, -⟩; norm_num at h
  have p : (1, 1) ∈ spanPlane ({(1, 0)} ∪ {(0, 1)}) ∧ (1, 1) ∉ spanPlane {(1, 0)} ∧
      (1, 1) ∉ spanPlane {(0, 1)} := by
    refine ⟨?_, ?_, ?_⟩
    · have := Submodule.add_mem _ ((span_closure (ℝ × ℝ)).subset ({(1, 0)} ∪ {(0, 1)}) (.inl rfl))
        ((span_closure (ℝ × ℝ)).subset ({(1, 0)} ∪ {(0, 1)}) (.inr rfl))
      simpa [spanPlane] using this
    · intro h
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h
      simp at ht
    · intro h
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h
      simp at ht
  refine ⟨⟨⟨fun A => Set.subset_union_left, fun A B h => Set.union_subset_union_left _ h,
      fun A => by rw [addZero, addZero, Set.union_assoc, Set.union_self]⟩,
    ⟨fun A x hx => ⟨x, hx, x, hx, le_rfl, le_rfl⟩,
      fun A B h x ⟨a, ha, b, hb, hx⟩ => ⟨a, h ha, b, h hb, hx⟩, fun A => ?_⟩,
    ⟨fun A x hx => ⟨x, hx, le_rfl⟩, fun A B h x ⟨a, ha, hx⟩ => ⟨a, h ha, hx⟩, fun A => ?_⟩,
    fun X f => ⟨fun A x hx => ⟨x, hx, 0, rfl⟩, fun A B h x ⟨a, ha, hx⟩ => ⟨a, h ha, hx⟩,
      fun A => ?_⟩, span_closure _⟩, ⟨?_, fun h => ?_, ?_, fun X f => ?_, fun h => ?_⟩,
    ⟨fun X => additive_of_single, f0, f2, f3⟩, b, p⟩
  · ext x
    exact ⟨fun ⟨_, ⟨a, ha, _, _, h, _⟩, _, ⟨_, _, b, hb, _, k⟩, h', k'⟩ =>
      ⟨a, ha, b, hb, h.trans h', k'.trans k⟩, fun hx => ⟨x, hx, x, hx, le_rfl, le_rfl⟩⟩
  · ext x
    exact ⟨fun ⟨_, ⟨a, ha, h⟩, h'⟩ => ⟨a, ha, h.trans h'⟩, fun hx => ⟨x, hx, le_rfl⟩⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨a, ha, n, rfl⟩, m, rfl⟩
      exact ⟨a, ha, m + n, (Function.iterate_add_apply f m n a).symm⟩
    · exact fun hx => ⟨x, hx, 0, rfl⟩
  · rw [funext f0]; exact additive_of_single _ _
  · have := h {0} {1} ▸ b.1
    exact this.elim b.2.1 b.2.2
  · rw [funext f2]; exact additive_of_single _ _
  · rw [funext (f3 X f)]; exact additive_of_single _ _
  · have := h {(1, 0)} {(0, 1)} ▸ p.1
    exact this.elim p.2.1 p.2.2

end Arche.Drills.Items.RubberBand
