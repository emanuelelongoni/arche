import Arche.Lessons.PermutationGroups.Defs

/-! D. G. Higman's criterion: the orbital graphs of a primitive action are connected. -/

namespace Arche.Lessons.PermutationGroups.Primitive

open MulAction Pointwise Relation Arche.Lessons.PermutationGroups.Defs

variable {G X : Type*} [Group G] [MulAction G X]

/-- Group elements carry connected components to connected components. -/
lemma component_smul {O : Set (X × X)} (hO : IsOrbital G O) (g : G) {x y : X}
    (h : EqvGen (Arrow O) x y) : EqvGen (Arrow O) (g • x) (g • y) := by
  induction h with
  | rel a b h => exact EqvGen.rel _ _ (hO.smul_mem g h)
  | refl a => exact EqvGen.refl _
  | symm a b _ ih => exact EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

/-- Step 1. The components form an invariant partition with a part that has two points. -/
lemma connected_of_primitive [IsPreprimitive G X] {O : Set (X × X)} (hO : IsOrbital G O)
    (hne : O ≠ trivialOrbital X) : Connected O := by
  obtain ⟨⟨x, y⟩, hxy⟩ := hO.nonempty
  exact rel_all (G := G) (EqvGen.setoid (Arrow O)) (fun g _ _ h => component_smul hO g h)
    (hO.ne hne hxy) (EqvGen.rel x y hxy)

/-- Step 2. The orbital of two points of a block `B ≠ X` has a graph that is not connected,
because every arrow stays inside one translate of `B`. -/
lemma not_connected_of_imprimitive [IsPretransitive G X] (h : ¬ IsPreprimitive G X) :
    ∃ O : Set (X × X), IsOrbital G O ∧ O ≠ trivialOrbital X ∧ ¬ Connected O := by
  obtain ⟨B, x, y, z, hB, hx, hy, hxy, hz⟩ := exists_block h
  refine ⟨orbit G (x, y), isOrbital_orbit _, fun h => hxy ?_, fun hc => hz ?_⟩
  · exact (h ▸ mem_orbit_self (x, y) : (x, y) ∈ trivialOrbital X)
  · have arrow : ∀ a b, Arrow (orbit G (x, y)) a b → (a ∈ B ↔ b ∈ B) := by
      rintro a b ⟨g, hg⟩
      have ha : a ∈ g • B := by
        rw [show a = g • x from (congrArg Prod.fst hg).symm]; exact Set.smul_mem_smul_set hx
      have hb : b ∈ g • B := by
        rw [show b = g • y from (congrArg Prod.snd hg).symm]; exact Set.smul_mem_smul_set hy
      constructor <;> intro hm
      · rwa [hB.smul_eq_of_nonempty ⟨a, ha, hm⟩] at hb
      · rwa [hB.smul_eq_of_nonempty ⟨b, hb, hm⟩] at ha
    have path : ∀ a b, EqvGen (Arrow (orbit G (x, y))) a b → (a ∈ B ↔ b ∈ B) := by
      intro a b hab
      induction hab with
      | rel a b h => exact arrow a b h
      | refl a => exact Iff.rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    exact (path x z (hc x z)).1 hx

/-- The set of points that can be reached from `x` along the arrows. -/
def reach (O : Set (X × X)) (x : X) : Set X := {y | ReflTransGen (Arrow O) x y}

lemma reach_smul {O : Set (X × X)} (hO : IsOrbital G O) (g : G) (x : X) :
    reach O (g • x) = g • reach O x := by
  have key : ∀ (g : G) {a b : X}, ReflTransGen (Arrow O) a b →
      ReflTransGen (Arrow O) (g • a) (g • b) := fun g a b h =>
    ReflTransGen.lift (fun c => g • c) (fun _ _ h => hO.smul_mem g h) _ _ h
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun h => by simpa [reach] using key g⁻¹ h, fun h => by simpa [reach] using key g h⟩

/-- Step 3. On a finite set the sets of reachable points have one size, so they are constant
along arrows, and hence on a connected graph. -/
lemma strongly_of_connected [IsPretransitive G X] [Finite X] {O : Set (X × X)}
    (hO : IsOrbital G O) (hc : Connected O) : StronglyConnected O := by
  have size : ∀ x y, (reach O x).ncard = (reach O y).ncard := by
    intro x y
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    rw [reach_smul hO, Set.ncard_smul_set]
  have arrow : ∀ x y, Arrow O x y → reach O x = reach O y := by
    intro x y h
    have sub : reach O y ⊆ reach O x := fun z hz => ReflTransGen.head h hz
    exact (Set.eq_of_subset_of_ncard_le sub (size x y).le (Set.toFinite _)).symm
  have const : ∀ x y, EqvGen (Arrow O) x y → reach O x = reach O y := by
    intro x y h
    induction h with
    | rel a b h => exact arrow a b h
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  intro x y
  have : y ∈ reach O y := ReflTransGen.refl
  rwa [← const x y (hc x y)] at this

/-- The statement on infinite sets: the integers act on themselves by addition, and the orbital
of `(0, 1)` is nontrivial and has the arrows from `x` to `x + 1`. Its graph is connected, but no
path leads from `1` to `0` along the arrows. -/
theorem integers :
    let O : Set (ℤ × ℤ) := orbit (Multiplicative ℤ) ((0, 1) : ℤ × ℤ)
    (∀ x y : ℤ, (x, y) ∈ O ↔ y = x + 1) ∧ O ≠ trivialOrbital ℤ ∧ Connected O ∧
      ¬ Relation.ReflTransGen (Arrow O) 1 0 := by
  intro O
  have arrows : ∀ x y : ℤ, (x, y) ∈ O ↔ y = x + 1 := by
    intro x y
    constructor
    · rintro ⟨g, hg⟩
      have h1 : g.toAdd + 0 = x := congrArg Prod.fst hg
      have h2 : g.toAdd + 1 = y := congrArg Prod.snd hg
      omega
    · rintro rfl
      refine ⟨Multiplicative.ofAdd x, Prod.ext ?_ rfl⟩
      change x + 0 = x
      omega
  have up : ∀ (n : ℕ) (x : ℤ), EqvGen (Arrow O) x (x + n) := by
    intro n x
    induction n with
    | zero => simpa using EqvGen.refl x
    | succ n ih =>
      exact ih.trans _ _ _ (EqvGen.rel _ _ ((arrows _ _).2 (by push_cast; ring)))
  refine ⟨arrows, fun h => ?_, fun x y => ?_, fun h => ?_⟩
  · have h01 : ((0 : ℤ), (1 : ℤ)) ∈ trivialOrbital ℤ := h ▸ (arrows 0 1).2 (by norm_num)
    exact absurd (show (0 : ℤ) = 1 from h01) (by norm_num)
  · rcases le_total x y with h | h
    · have := up (y - x).toNat x
      rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
    · have := up (x - y).toNat y
      rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
      exact this.symm
  · have mono : ∀ a b : ℤ, ReflTransGen (Arrow O) a b → a ≤ b := by
      intro a b h
      induction h with
      | refl => exact le_rfl
      | tail _ h ih => have := (arrows _ _).1 h; omega
    exact absurd (mono 1 0 h) (by norm_num)

/-- grp.permutation-groups.primitive.proof. (a) A transitive action on a set with at least two
points is primitive exactly if the graph of every nontrivial orbital is connected. (b) On a
finite set a connected graph of a nontrivial orbital is strongly connected, so in a finite
primitive action every nontrivial orbital has a strongly connected graph. -/
theorem primitive [IsPretransitive G X] [Nontrivial X] :
    (IsPreprimitive G X ↔
      ∀ O : Set (X × X), IsOrbital G O → O ≠ trivialOrbital X → Connected O) ∧
    (Finite X → ∀ O : Set (X × X), IsOrbital G O → O ≠ trivialOrbital X →
      Connected O → StronglyConnected O) ∧
    (Finite X → IsPreprimitive G X → ∀ O : Set (X × X), IsOrbital G O →
      O ≠ trivialOrbital X → StronglyConnected O) := by
  refine ⟨⟨fun h O hO hne => connected_of_primitive hO hne, fun h => ?_⟩,
    fun _ O hO _ hc => strongly_of_connected hO hc,
    fun _ _ O hO hne => strongly_of_connected hO (connected_of_primitive hO hne)⟩
  by_contra hn
  obtain ⟨O, hO, hne, hc⟩ := not_connected_of_imprimitive hn
  exact hc (h O hO hne)

end Arche.Lessons.PermutationGroups.Primitive
