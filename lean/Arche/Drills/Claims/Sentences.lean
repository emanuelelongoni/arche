import Arche.Lessons.First.W1Sentences.Rules
import Arche.Lessons.First.W1Sentences.Symmetry
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/sentences.yaml` assert.

Formulas, structures, truth, automorphisms (`IsIso S S h`) and definable sets are those of the
certificates of the atoms, in `Arche.Lessons.First.W1Sentences`. To give names to the elements of a set
`A` is to allow them as parameters: `DefinableFrom S A D`. -/

namespace Arche.Drills.Claims.Sentences

open Function Arche.Lessons.First.W1Sentences Syntax Semantics Symmetry Rules

universe u v w u' v'

/-! ### Finite structures: what can be defined is what no symmetry moves -/

section Finite

variable {L : Language.{u, v}} {M : Type w}

/-- The property `p` of assignments is said by a formula with free variables in `F`. -/
def Said (S : Str L M) (F : Set ℕ) (p : (ℕ → M) → Prop) : Prop :=
  ∃ φ : Formula L, φ.free ⊆ F ∧ ∀ a, φ.Holds S a ↔ p a

variable {S : Str L M} {F : Set ℕ}

theorem Said.not {p : (ℕ → M) → Prop} (h : Said S F p) : Said S F fun a => ¬ p a := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨φ.not, Set.union_subset h1 (Set.empty_subset _), fun a => not_congr (h2 a)⟩

theorem Said.and {p q : (ℕ → M) → Prop} (h : Said S F p) (k : Said S F q) :
    Said S F fun a => p a ∧ q a := by
  obtain ⟨φ, h1, h2⟩ := h
  obtain ⟨ψ, k1, k2⟩ := k
  exact ⟨φ.and ψ, Set.union_subset h1 k1, fun a => and_congr (h2 a) (k2 a)⟩

theorem Said.eq {x y : ℕ} (hx : x ∈ F) (hy : y ∈ F) : Said S F fun a => a x = a y :=
  ⟨.eq (.var x) (.var y), Set.union_subset (Set.singleton_subset_iff.2 hx)
    (Set.singleton_subset_iff.2 hy), fun _ => Iff.rfl⟩

theorem Said.congr {p q : (ℕ → M) → Prop} (h : Said S F p) (e : ∀ a, p a ↔ q a) : Said S F q := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨φ, h1, fun a => (h2 a).trans (e a)⟩

theorem Said.forall {ι : Type*} [Finite ι] {p : ι → (ℕ → M) → Prop} (h : ∀ i, Said S F (p i)) :
    Said S F fun a => ∀ i, p i a := by
  classical
  cases nonempty_fintype ι
  suffices k : ∀ s : Finset ι, Said S F fun a => ∀ i ∈ s, p i a from
    (k Finset.univ).congr fun a => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨.imp .bot .bot, by simp [Formula.free], fun a => by simp [Formula.Holds]⟩
  | insert i s _ ih => exact ((h i).and ih).congr fun a => by simp

theorem Said.exists {ι : Type*} [Finite ι] {p : ι → (ℕ → M) → Prop} (h : ∀ i, Said S F (p i)) :
    Said S F fun a => ∃ i, p i a :=
  (Said.forall fun i => (h i).not).not.congr fun a => by simp

/-- One "there is", for the variable `x`. -/
theorem Said.ex {p : (ℕ → M) → Prop} (x : ℕ) (h : Said S F p) :
    Said S (F \ {x}) fun a => ∃ m, p (update a x m) := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨.ex x φ, Set.sdiff_subset_sdiff_left h1, fun a => exists_congr fun m => h2 _⟩

/-- The assignment `v` for the variables below `n`, and `a` for the others. -/
def mix (n : ℕ) (v a : ℕ → M) (i : ℕ) : M := if i < n then v i else a i

/-- "There are" values for all variables below `n`. -/
theorem Said.exBelow (n : ℕ) : ∀ {F : Set ℕ} {p : (ℕ → M) → Prop}, Said S F p →
    Said S (F \ {i | i < n}) fun a => ∃ v, p (mix n v a) := by
  induction n with
  | zero =>
    intro F p h
    obtain ⟨φ, h1, h2⟩ := h
    refine ⟨φ, fun y hy => ⟨h1 hy, Nat.not_lt_zero y⟩, fun a => (h2 a).trans ?_⟩
    have e : ∀ v, mix 0 v a = a := fun v => funext fun i => by simp [mix]
    exact ⟨fun h => ⟨a, by rwa [e]⟩, fun ⟨v, h⟩ => by rwa [e] at h⟩
  | succ n ih =>
    intro F p h
    obtain ⟨φ, h1, h2⟩ := ih (h.ex n)
    refine ⟨φ, fun y hy => ?_, fun a => (h2 a).trans ⟨?_, ?_⟩⟩
    · obtain ⟨⟨h3, h4⟩, h5⟩ := h1 hy
      refine ⟨h3, fun h6 => ?_⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at h4 h5 h6
      omega
    · rintro ⟨v, m, h⟩
      refine ⟨update v n m, ?_⟩
      convert h using 1
      funext i
      simp only [mix, update_apply]
      split_ifs <;> first | rfl | omega
    · rintro ⟨v, h⟩
      refine ⟨v, v n, ?_⟩
      convert h using 1
      funext i
      simp only [mix, update_apply]
      split_ifs <;> first | rfl | omega | (subst_vars; rfl)

/-- A map from a finite structure to itself that is not an automorphism breaks one of the conditions,
and this can be said by a formula about its values. -/
theorem separate [Finite M] {n : ℕ} (e : M → ℕ) (he : ∀ m, e m < n) {g : M → M}
    (hg : ¬ IsIso S S g) : ∃ q : (M → M) → Prop, Said S {i | i < n} (fun a => q fun m => a (e m)) ∧
      (∀ h, IsIso S S h → q h) ∧ ¬ q g := by
  by_cases h1 : Injective g
  · have h2 : Bijective g := Finite.injective_iff_bijective.1 h1
    by_cases h3 : ∀ {k : ℕ} (f : L.Fn k) (m : Fin k → M), g (S.fn f m) = S.fn f fun i => g (m i)
    · have h4 : ¬ ∀ {k : ℕ} (R : L.Rel k) (m : Fin k → M),
          m ∈ S.rel R ↔ (fun i => g (m i)) ∈ S.rel R := fun h => hg ⟨h2, h3, h⟩
      push Not at h4
      obtain ⟨k, R, m, h4⟩ := h4
      refine ⟨fun h => m ∈ S.rel R ↔ (fun i => h (m i)) ∈ S.rel R, ?_, fun h hh => hh.map_rel R m,
        fun h => by tauto⟩
      have s : Said S {i | i < n} fun a => (fun i => a (e (m i))) ∈ S.rel R :=
        ⟨.rel R fun i => .var (e (m i)), by
          rintro y ⟨i, hi⟩
          rw [show y = e (m i) from hi]
          exact he _, fun _ => Iff.rfl⟩
      by_cases h5 : m ∈ S.rel R
      · exact s.congr fun a => by simp [h5]
      · exact s.not.congr fun a => by simp [h5]
    · push Not at h3
      obtain ⟨k, f, m, h3⟩ := h3
      refine ⟨fun h => h (S.fn f m) = S.fn f fun i => h (m i), ?_, fun h hh => hh.map_fn f m, h3⟩
      refine ⟨.eq (.var (e (S.fn f m))) (.app f fun i => .var (e (m i))), ?_, fun _ => Iff.rfl⟩
      rintro y (hy | ⟨i, hi⟩)
      · rw [show y = _ from hy]
        exact he _
      · rw [show y = e (m i) from hi]
        exact he _
  · obtain ⟨x, y, h2, h3⟩ : ∃ x y, g x = g y ∧ x ≠ y := by
      simpa [Injective] using h1
    exact ⟨fun h => h x ≠ h y, (Said.eq (he x) (he y)).not, fun h hh => hh.bij.injective.ne h3,
      fun h => h h2⟩

theorem isIso_id : IsIso S S id := ⟨bijective_id, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- Assignment `by-telephone`, part 4: the conjecture is true. In a finite structure, for any language,
the sets that can be defined when the elements of `A` have names are exactly the sets that are carried
into themselves by each automorphism that fixes every element of `A`. This holds for subsets of
`M` (`k = 1`) and of `M ^ k`. The formula says: "there is a copy of the whole structure, with the named
elements in their places, in which `m` lies as an element of `D` does". -/
theorem definable_iff_invariant [Finite M] [Nonempty M] (S : Str L M) (A : Set M) {k : ℕ}
    (D : Set (Fin k → M)) : DefinableFrom S A D ↔
      ∀ h, IsIso S S h → (∀ b ∈ A, h b = b) → ∀ m ∈ D, (fun i => h (m i)) ∈ D := by
  classical
  refine ⟨fun hD h hh hA m hm => (invariant hD hh hA m).1 hm, fun hD => ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin M
  obtain ⟨l, ⟨c⟩⟩ := Finite.exists_equiv_fin A
  let E : M → ℕ := fun m => e m
  let b : Fin l → M := fun j => c.symm j
  let x : Fin (k + l) → ℕ := fun i => n + i
  let G : Set ℕ := {i | i < n + (k + l)}
  have hE : ∀ m, E m < n := fun m => (e m).2
  have hG : ∀ m, E m ∈ G := fun m => (hE m).trans_le (Nat.le_add_right _ _)
  have hx : ∀ i, x i ∈ G := fun i => Nat.add_lt_add_left i.2 n
  have wide : ∀ {p : (ℕ → M) → Prop}, Said S {i | i < n} p → Said S G p := fun ⟨φ, h1, h2⟩ =>
    ⟨φ, h1.trans fun i (hi : i < n) => hi.trans_le (Nat.le_add_right _ _), h2⟩
  have iso : Said S G fun a => IsIso S S fun m => a (E m) := by
    have h : ∀ g : {g : M → M // ¬ IsIso S S g}, ∃ q : (M → M) → Prop,
        Said S {i | i < n} (fun a => q fun m => a (E m)) ∧ (∀ h, IsIso S S h → q h) ∧ ¬ q g :=
      fun g => separate E hE g.2
    choose q h1 h2 h3 using h
    refine (Said.forall fun g => wide (h1 g)).congr fun a => ⟨fun h => ?_, fun h g => h2 g _ h⟩
    by_contra hn
    exact h3 ⟨_, hn⟩ (h ⟨_, hn⟩)
  have all : Said S G fun a => (IsIso S S fun m => a (E m)) ∧
      (∀ j, a (E (b j)) = a (x (Fin.natAdd k j))) ∧
      ∃ d : D, ∀ i, a (E (d.1 i)) = a (x (Fin.castAdd l i)) :=
    iso.and ((Said.forall fun j => Said.eq (hG _) (hx _)).and
      (Said.exists fun d => Said.forall fun i => Said.eq (hG _) (hx _)))
  obtain ⟨φ, h1, h2⟩ := all.exBelow n
  have hφ : φ.free ⊆ Set.range x := fun y hy => by
    obtain ⟨h3, h4⟩ := h1 hy
    have h3 : y < n + (k + l) := h3
    have h4 : ¬ y < n := h4
    exact ⟨⟨y - n, by omega⟩, by simp only [x]; omega⟩
  have hi : Injective x := fun i j h => Fin.ext (Nat.add_left_cancel h)
  refine ⟨l, φ, x, b, hi, hφ, fun j => (c.symm j).2, fun m => ?_⟩
  obtain ⟨a, ha⟩ := exists_assignment hi (Fin.append m b)
  have low : ∀ v y, mix n v a (E y) = v (E y) := fun v y => ite_eq_left (hE y)
  have high : ∀ v i, mix n v a (x i) = Fin.append m b i := fun v i =>
    (ite_eq_right (by simp [x])).trans (ha i)
  rw [holdsAt_iff S hφ ha, h2]
  simp only [low, high, Fin.append_left, Fin.append_right]
  constructor
  · intro hm
    have hv : ∀ y, (fun i => if h : i < n then e.symm ⟨i, h⟩ else a i) (E y) = y := fun y => by
      simp [E]
    refine ⟨fun i => if h : i < n then e.symm ⟨i, h⟩ else a i, ?_, fun j => hv _,
      ⟨m, hm⟩, fun i => hv _⟩
    rw [show (fun y => (fun i => if h : i < n then e.symm ⟨i, h⟩ else a i) (E y)) = id from
      funext hv]
    exact isIso_id
  · rintro ⟨v, h3, h4, d, h5⟩
    have h6 := hD _ h3 (fun y hy => by simpa [b] using h4 (c ⟨y, hy⟩)) d.1 d.2
    rwa [funext h5] at h6

/-- The subset `D` of `M` can be defined when the elements of `A` have names. -/
def Def (S : Str L M) (A D : Set M) : Prop := DefinableFrom S A {m : Fin 1 → M | m 0 ∈ D}

/-- With names for the elements of `A` every element can be pointed at. -/
def Enough (S : Str L M) (A : Set M) : Prop := ∀ y, Def S A {y}

/-- Without names this is definability by a formula with one free variable. -/
theorem def_empty [Nonempty M] (S : Str L M) (D : Set M) : Def S ∅ D ↔ DefinableSet S D := by
  refine ⟨fun ⟨l, φ, x, b, h1, h2, h3, h4⟩ => ?_, fun h => Definable.from h ∅⟩
  cases l with
  | zero =>
    refine ⟨φ, x, h1, h2, fun m => (h4 m).trans ?_⟩
    rw [Fin.append_right_nil m _ rfl]
    rfl
  | succ l => exact (h3 0).elim

theorem def_iff [Finite M] [Nonempty M] (S : Str L M) (A D : Set M) : Def S A D ↔
    ∀ h, IsIso S S h → (∀ b ∈ A, h b = b) → ∀ y ∈ D, h y ∈ D :=
  (definable_iff_invariant S A _).trans <| forall₃_congr fun _ _ _ =>
    ⟨fun H y hy => H (fun _ => y) hy, fun H m hm => H (m 0) hm⟩

/-- Assignment `by-telephone`, `why`: in a finite structure the names of the elements of `A` are enough
to point at everything exactly if only the identity fixes them all, that is, if `A` is a base of the
group of automorphisms. -/
theorem enough_iff_base [Finite M] [Nonempty M] (S : Str L M) (A : Set M) : Enough S A ↔
    ∀ h, IsIso S S h → (∀ b ∈ A, h b = b) → h = id :=
  ⟨fun H h hh hA => funext fun y => (def_iff S A {y}).1 (H y) h hh hA y rfl,
    fun H y => (def_iff S A {y}).2 fun h hh hA z hz => by rw [H h hh hA]; exact hz⟩

/-- `c` sorts the elements into `k` non-empty pieces, which are the orbits of the automorphisms that fix
every element of `A`: none leads out of a piece, and in a piece each element is carried to each. -/
structure Orbits (S : Str L M) (A : Set M) {k : ℕ} (c : M → Fin k) : Prop where
  surj : Surjective c
  keep : ∀ h, IsIso S S h → (∀ b ∈ A, h b = b) → ∀ y, c (h y) = c y
  move : ∀ y z, c y = c z → ∃ h, IsIso S S h ∧ (∀ b ∈ A, h b = b) ∧ h y = z

/-- With `k` orbits the definable sets are the unions of orbits, and there are `2 ^ k`. -/
theorem Orbits.count [Finite M] [Nonempty M] {A : Set M} {k : ℕ} {c : M → Fin k}
    (H : Orbits S A c) : (∀ i, Def S A {y | c y = i}) ∧
      (∀ D, Def S A D ↔ ∃ T : Set (Fin k), D = {y | c y ∈ T}) ∧ {D | Def S A D}.ncard = 2 ^ k := by
  have h1 : ∀ D, Def S A D ↔ ∃ T : Set (Fin k), D = {y | c y ∈ T} := fun D => by
    rw [def_iff]
    constructor
    · refine fun hD => ⟨c '' D, Set.ext fun y => ⟨fun hy => ⟨y, hy, rfl⟩, ?_⟩⟩
      rintro ⟨z, hz, e⟩
      obtain ⟨h, hh, hA, rfl⟩ := H.move z y e
      exact hD h hh hA z hz
    · rintro ⟨T, rfl⟩ h hh hA y hy
      simpa [H.keep h hh hA y] using hy
  refine ⟨fun i => (h1 _).2 ⟨{i}, rfl⟩, h1, ?_⟩
  have h2 : {D | Def S A D} = Set.range fun T : Set (Fin k) => c ⁻¹' T :=
    Set.ext fun D => (h1 D).trans (exists_congr fun T => eq_comm)
  rw [h2, ← Set.image_univ, Set.ncard_image_of_injective _ H.surj.preimage_injective,
    Set.ncard_univ]
  simp

end Finite

/-! ### How many names are needed? -/

section Telephone

/-- The points of `V`, with one relation: `x` and `y` are joined. -/
def figure {V : Type} (r : V → V → Prop) : Str rLanguage V where
  fn f := f.elim
  rel R := {m | r (m (Fin.cast R.down.symm 0)) (m (Fin.cast R.down.symm 1))}

theorem figure_iso {V : Type} {r : V → V → Prop} {h : V → V} : IsIso (figure r) (figure r) h ↔
    Bijective h ∧ ∀ x y, r x y ↔ r (h x) (h y) := by
  constructor
  · exact fun hh => ⟨hh.bij, fun x y => hh.map_rel (k := 2) ⟨rfl⟩ ![x, y]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f => f.elim, fun {k} R m => ?_⟩
    obtain ⟨rfl⟩ := R
    exact h2 _ _

/-- `d` is the distance from `c`: the smallest number of steps between joined points. -/
structure IsDist {V : Type} (r : V → V → Prop) (c : V) (d : V → ℕ) : Prop where
  zero : ∀ x, d x = 0 ↔ x = c
  step : ∀ x y, r y x → d x ≤ d y + 1
  back : ∀ x, d x ≠ 0 → ∃ y, r y x ∧ d y + 1 = d x

/-- An automorphism that fixes `c` keeps the distance from `c`. -/
theorem IsDist.keep {V : Type} {r : V → V → Prop} {c : V} {d : V → ℕ} (H : IsDist r c d)
    {h : V → V} (hh : IsIso (figure r) (figure r) h) (hc : h c = c) (x : V) : d (h x) = d x := by
  obtain ⟨h1, h2⟩ := figure_iso.1 hh
  have le : ∀ n x, d x = n → d (h x) ≤ n := by
    intro n
    induction n with
    | zero => intro x hx; rw [(H.zero x).1 hx, hc, (H.zero c).2 rfl]
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, e⟩ := H.back x (by omega)
      have := H.step _ _ ((h2 y x).1 hy)
      have := ih y (by omega)
      omega
  have ge : ∀ n x, d (h x) = n → d x ≤ n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [(H.zero x).2 (h1.injective (((H.zero _).1 hx).trans hc.symm))]
    | succ n ih =>
      intro x hx
      obtain ⟨z, hz, e⟩ := H.back (h x) (by omega)
      obtain ⟨y, rfl⟩ := h1.surjective z
      have := H.step _ _ ((h2 y x).2 hz)
      have := ih y (by omega)
      omega
  exact le_antisymm (le _ x rfl) (ge _ x rfl)

/-- The corners of a cube: three coordinates, each with two values. -/
abbrev Cube : Type := Bool × Bool × Bool

/-- The number of coordinates in which two corners differ. -/
def cubeDist (x y : Cube) : ℕ :=
  (xor x.1 y.1).toNat + (xor x.2.1 y.2.1).toNat + (xor x.2.2 y.2.2).toNat

/-- Two corners are joined by an edge if they differ in exactly one coordinate. -/
def edge (x y : Cube) : Prop := cubeDist x y = 1

instance : DecidableRel edge := fun _ _ => inferInstanceAs (Decidable (_ = _))

/-- The cube with the one relation "joined by an edge". -/
def cube : Str rLanguage Cube := figure edge

/-- The six ways to exchange the coordinates. -/
def exchange : Fin 6 → Cube → Cube
  | 0, (a, b, c) => (a, b, c)
  | 1, (a, b, c) => (a, c, b)
  | 2, (a, b, c) => (b, a, c)
  | 3, (a, b, c) => (b, c, a)
  | 4, (a, b, c) => (c, a, b)
  | 5, (a, b, c) => (c, b, a)

/-- Turn round the coordinates that are `true` in `t`. -/
def turn (t x : Cube) : Cube := (xor t.1 x.1, xor t.2.1 x.2.1, xor t.2.2 x.2.2)

theorem turn_iso (t : Cube) : IsIso cube cube (turn t) := by
  refine figure_iso.2 ⟨Finite.injective_iff_bijective.1 ?_, ?_⟩ <;> revert t <;> decide

theorem exchange_iso (i : Fin 6) : IsIso cube cube (exchange i) := by
  refine figure_iso.2 ⟨Finite.injective_iff_bijective.1 ?_, ?_⟩ <;> revert i <;> decide

theorem figure_comp {V : Type} {r : V → V → Prop} {g h : V → V}
    (hg : IsIso (figure r) (figure r) g) (hh : IsIso (figure r) (figure r) h) :
    IsIso (figure r) (figure r) (g ∘ h) := by
  obtain ⟨g1, g2⟩ := figure_iso.1 hg
  obtain ⟨h1, h2⟩ := figure_iso.1 hh
  exact figure_iso.2 ⟨g1.comp h1, fun x y => (h2 x y).trans (g2 _ _)⟩

/-- Exchange coordinates, seen from the corner `c`: this fixes `c`. -/
def around (c : Cube) (i : Fin 6) : Cube → Cube := turn c ∘ exchange i ∘ turn c

theorem around_iso (c : Cube) (i : Fin 6) : IsIso cube cube (around c i) :=
  figure_comp (turn_iso c) (figure_comp (exchange_iso i) (turn_iso c))

theorem cube_dist (c : Cube) : IsDist edge c (cubeDist c) := by
  refine ⟨?_, ?_, ?_⟩ <;> revert c <;> decide

/-- The piece of a corner when `c` has a name: its distance from `c`. -/
def layer (c x : Cube) : Fin 4 := ⟨cubeDist c x, by revert c x; decide⟩

theorem cube_orbits (c : Cube) : Orbits cube {c} (layer c) := by
  refine ⟨?_, fun h hh hA y => Fin.ext ((cube_dist c).keep hh (hA c rfl) y), fun y z e => ?_⟩
  · revert c
    decide
  · have h : ∀ c y z : Cube, cubeDist c y = cubeDist c z → ∃ i, around c i y = z := by decide
    have fix : ∀ (c : Cube) i, around c i c = c := by decide
    obtain ⟨i, hi⟩ := h c y z (congrArg Fin.val e)
    refine ⟨_, around_iso c i, fun b hb => ?_, hi⟩
    rw [Set.mem_singleton_iff.1 hb]
    exact fix c i

theorem cube_none : Orbits cube ∅ fun _ : Cube => (0 : Fin 1) :=
  ⟨fun i => ⟨default, (Subsingleton.elim _ _)⟩, fun _ _ _ _ => rfl, fun y z _ =>
    ⟨turn (turn y z), turn_iso _, fun _ hb => hb.elim, by revert y z; decide⟩⟩

/-- A set with at most two elements lies in a pair. -/
theorem subset_pair {V : Type} [Finite V] [Nonempty V] {A : Set V} (h : A.ncard ≤ 2) :
    ∃ a b, A ⊆ {a, b} := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rcases (by omega : A.ncard = 0 ∨ A.ncard = 1 ∨ A.ncard = 2) with h | h | h
  · exact ⟨v, v, by rw [(Set.ncard_eq_zero A.toFinite).1 h]; exact Set.empty_subset _⟩
  · obtain ⟨a, rfl⟩ := Set.ncard_eq_one.1 h
    exact ⟨a, a, by simp⟩
  · obtain ⟨a, b, -, rfl⟩ := Set.ncard_eq_two.1 h
    exact ⟨a, b, subset_rfl⟩

/-- Assignment `by-telephone`, part 1, and the note.

* Each corner is carried to each other by an automorphism, and so no corner can be told from another:
  without a name only the empty set and the set of all corners are definable.
* With a name for one corner `c`, whichever it is, the pieces are the corners at distance `0`, `1`, `2`
  and `3` from `c`. They are the orbits of the automorphisms that fix `c`, each is defined by a formula,
  the definable sets are the unions of pieces, and there are `16`.
* The smallest number of names with which every corner can be pointed at is `3`, and it is the smallest
  number of corners such that only the identity fixes them all. -/
theorem telephone_cube :
    ((∀ x y : Cube, ∃ h, IsIso cube cube h ∧ h x = y) ∧
      ∀ D : Set Cube, DefinableSet cube D ↔ D = ∅ ∨ D = Set.univ) ∧
    (∀ c : Cube, Orbits cube {c} (layer c) ∧ (∀ i, Def cube {c} {x | layer c x = i}) ∧
      (∀ D, Def cube {c} D ↔ ∃ T : Set (Fin 4), D = {x | layer c x ∈ T}) ∧
      {D | Def cube {c} D}.ncard = 16) ∧
    IsLeast {n | ∃ A : Set Cube, A.ncard = n ∧ Enough cube A} 3 ∧
    IsLeast {n | ∃ A : Set Cube, A.ncard = n ∧
      ∀ h, IsIso cube cube h → (∀ b ∈ A, h b = b) → h = id} 3 := by
  have least : IsLeast {n | ∃ A : Set Cube, A.ncard = n ∧
      ∀ h, IsIso cube cube h → (∀ b ∈ A, h b = b) → h = id} 3 := by
    constructor
    · refine ⟨{(false, false, false), (true, false, false), (false, true, false)}, ?_,
        fun h hh hA => funext fun x => ?_⟩
      · rw [Set.ncard_eq_toFinset_card']
        decide
      · have key : ∀ x y : Cube,
            cubeDist (false, false, false) y = cubeDist (false, false, false) x →
            cubeDist (true, false, false) y = cubeDist (true, false, false) x →
            cubeDist (false, true, false) y = cubeDist (false, true, false) x → y = x := by decide
        exact key x (h x) ((cube_dist _).keep hh (hA _ (by simp)) x)
          ((cube_dist _).keep hh (hA _ (by simp)) x) ((cube_dist _).keep hh (hA _ (by simp)) x)
    · rintro n ⟨A, rfl, hA⟩
      by_contra hn
      obtain ⟨a, b, hab⟩ := subset_pair (A := A) (by omega)
      have h : ∀ a b : Cube, ∃ i, around a i a = a ∧ around a i b = b ∧ ∃ x, around a i x ≠ x := by
        decide
      obtain ⟨i, h1, h2, x, h3⟩ := h a b
      refine h3 (congrFun (hA _ (around_iso a i) fun y hy => ?_) x)
      rcases hab hy with rfl | hy
      · exact h1
      · rw [Set.mem_singleton_iff.1 hy]
        exact h2
  refine ⟨⟨fun x y => ?_, fun D => ?_⟩, fun c => ⟨cube_orbits c, ?_⟩, ?_, least⟩
  · obtain ⟨h, h1, -, h2⟩ := cube_none.move x y rfl
    exact ⟨h, h1, h2⟩
  · rw [← def_empty, cube_none.count.2.1]
    constructor
    · rintro ⟨T, rfl⟩
      by_cases h : (0 : Fin 1) ∈ T <;> simp [h]
    · rintro (rfl | rfl)
      · exact ⟨∅, by simp⟩
      · exact ⟨Set.univ, by simp⟩
  · exact (cube_orbits c).count
  · simpa only [enough_iff_base] using least

/-- The nine squares of the board, by row and column. -/
abbrev Board : Type := Fin 3 × Fin 3

/-- Steps from one square to the other: the differences of the rows and of the columns. -/
def boardDist (x y : Board) : ℕ :=
  ((x.1 : ℕ) - y.1 + (y.1 - x.1)) + ((x.2 : ℕ) - y.2 + (y.2 - x.2))

/-- Two squares are side by side if they have an edge in common. -/
def beside (x y : Board) : Prop := boardDist x y = 1

instance : DecidableRel beside := fun _ _ => inferInstanceAs (Decidable (_ = _))

/-- The board with the one relation "side by side". -/
def board : Str rLanguage Board := figure beside

/-- The eight symmetries of a square: turn the rows round, turn the columns round, exchange rows and
columns. -/
def boardSym (s : Bool × Bool × Bool) (x : Board) : Board :=
  let y : Board := (if s.1 then x.1.rev else x.1, if s.2.1 then x.2.rev else x.2)
  if s.2.2 then y.swap else y

theorem boardSym_iso (s : Bool × Bool × Bool) : IsIso board board (boardSym s) := by
  refine figure_iso.2 ⟨Finite.injective_iff_bijective.1 ?_, ?_⟩ <;> revert s <;> decide

theorem board_dist (c : Board) : IsDist beside c (boardDist c) := by
  refine ⟨?_, ?_, ?_⟩ <;> revert c <;> decide

/-- The number of squares beside `x`. -/
def besides (x : Board) : ℕ := (Finset.univ.filter (beside x)).card

/-- The three kinds of squares: `0` for the corners, `1` for the middles of the sides, `2` for the
centre. -/
def kind (x : Board) : Fin 3 := Fin.ofNat 3 (besides x - 2)

theorem board_orbits : Orbits board ∅ kind := by
  refine ⟨by decide, fun h hh _ y => ?_, fun y z e => ?_⟩
  · obtain ⟨h1, h2⟩ := figure_iso.1 hh
    have h3 : besides (h y) = besides y := by
      refine (Finset.card_bij (fun x _ => h x) ?_ (fun _ _ _ _ e => h1.injective e) ?_).symm
      · intro x hx
        simpa [← h2] using hx
      · intro z hz
        obtain ⟨x, rfl⟩ := h1.surjective z
        exact ⟨x, by simpa [← h2] using hz, rfl⟩
    simp only [kind, h3]
  · have h : ∀ y z, kind y = kind z → ∃ s, boardSym s y = z := by decide
    obtain ⟨s, hs⟩ := h y z e
    exact ⟨_, boardSym_iso s, fun _ hb => hb.elim, hs⟩

/-- Assignment `by-telephone`, part 2, and the note. On the board with three times three squares and the
relation "side by side" the pieces without any name are the corners, with `2` neighbours, the middles
of the sides, with `3`, and the centre, with `4`. They are the orbits of the automorphisms, each is
defined by a formula, the definable sets are the unions of pieces, and there are `8`. The smallest
number of names with which every square can be pointed at is `2`, and it is the smallest number of squares
such that only the identity fixes them all. -/
theorem telephone_board :
    (Orbits board ∅ kind ∧
      (∀ x, (kind x = 0 ↔ besides x = 2) ∧ (kind x = 1 ↔ besides x = 3) ∧
        (kind x = 2 ↔ besides x = 4) ∧ (kind x = 2 ↔ x = (1, 1))) ∧
      (∀ i, DefinableSet board {x | kind x = i}) ∧
      (∀ D, DefinableSet board D ↔ ∃ T : Set (Fin 3), D = {x | kind x ∈ T}) ∧
      {D | DefinableSet board D}.ncard = 8) ∧
    IsLeast {n | ∃ A : Set Board, A.ncard = n ∧ Enough board A} 2 ∧
    IsLeast {n | ∃ A : Set Board, A.ncard = n ∧
      ∀ h, IsIso board board h → (∀ b ∈ A, h b = b) → h = id} 2 := by
  have least : IsLeast {n | ∃ A : Set Board, A.ncard = n ∧
      ∀ h, IsIso board board h → (∀ b ∈ A, h b = b) → h = id} 2 := by
    constructor
    · refine ⟨{(0, 0), (0, 2)}, Set.ncard_pair (by decide), fun h hh hA => funext fun x => ?_⟩
      have key : ∀ x y : Board, boardDist (0, 0) y = boardDist (0, 0) x →
          boardDist (0, 2) y = boardDist (0, 2) x → y = x := by decide
      exact key x (h x) ((board_dist _).keep hh (hA _ (by simp)) x)
        ((board_dist _).keep hh (hA _ (by simp)) x)
    · rintro n ⟨A, rfl, hA⟩
      by_contra hn
      obtain ⟨a, ha⟩ := (Set.ncard_le_one_iff_subset_singleton (s := A)).1 (by omega)
      have h : ∀ a : Board, ∃ s, boardSym s a = a ∧ ∃ x, boardSym s x ≠ x := by decide
      obtain ⟨s, h1, x, h2⟩ := h a
      refine h2 (congrFun (hA _ (boardSym_iso s) fun y hy => ?_) x)
      rw [Set.mem_singleton_iff.1 (ha hy)]
      exact h1
  refine ⟨⟨board_orbits, by decide, ?_⟩, ?_, least⟩
  · have h := board_orbits.count
    simp only [def_empty] at h
    exact h
  · simpa only [enough_iff_base] using least

end Telephone

/-! ### Which sizes can a sentence have? -/

section Sizes

/-- `S(φ)`: the numbers `n ≥ 1` for which `φ` has a model with exactly `n` elements. -/
def Sizes {L : Language.{u, v}} (φ : Formula L) : Set ℕ :=
  {n | 1 ≤ n ∧ ∃ (M : Type) (S : Str L M), Nat.card M = n ∧ ∀ a, φ.Holds S a}

theorem finite_of_size {M : Type} {n : ℕ} (h : Nat.card M = n) (hn : 1 ≤ n) :
    Finite M ∧ Nonempty M := by
  have h1 : 0 < Nat.card M := by omega
  exact ⟨(Nat.card_pos_iff.1 h1).2, (Nat.card_pos_iff.1 h1).1⟩

/-- Some structure on a non-empty set. -/
noncomputable def anyStr (L : Language.{u, v}) (M : Type w) [Nonempty M] : Str L M :=
  ⟨fun _ _ => Classical.arbitrary M, fun _ => ∅⟩

/-- The language with no signs except `=`. -/
def Bare : Language.{0, 0} := ⟨fun _ => Empty, fun _ => Empty⟩

/-- The one structure on `M` for this language. -/
def bare (M : Type) : Str Bare M := ⟨fun f => f.elim, fun R => R.elim⟩

/-- `x ≠ y`. -/
def ne {L : Language.{u, v}} (x y : ℕ) : Formula L := (Formula.eq (.var x) (.var y)).not

/-- "There are `x₀, …, x₄`, different from each other, and each `x₅` is one of them." -/
def five : Formula Bare :=
  .ex 0 <| .ex 1 <| .ex 2 <| .ex 3 <| .ex 4 <|
    (((ne 0 1).and ((ne 0 2).and ((ne 0 3).and (ne 0 4)))).and
      (((ne 1 2).and ((ne 1 3).and (ne 1 4))).and (((ne 2 3).and (ne 2 4)).and (ne 3 4)))).and
    (.all 5 ((Formula.eq (.var 5) (.var 0)).or ((Formula.eq (.var 5) (.var 1)).or
      ((Formula.eq (.var 5) (.var 2)).or
        ((Formula.eq (.var 5) (.var 3)).or (.eq (.var 5) (.var 4)))))))

theorem holds_five {M : Type} (S : Str Bare M) (a : ℕ → M) :
    five.Holds S a ↔ Nat.card M = 5 := by
  classical
  have h : five.Holds S a ↔ ∃ p q r s t : M, ((p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ p ≠ t) ∧
      (q ≠ r ∧ q ≠ s ∧ q ≠ t) ∧ (r ≠ s ∧ r ≠ t) ∧ s ≠ t) ∧
      ∀ x, x = p ∨ x = q ∨ x = r ∨ x = s ∨ x = t := by
    simp [five, ne, Formula.not, Formula.Holds, Term.value]
  rw [h]
  constructor
  · rintro ⟨p, q, r, s, t, ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩, hx⟩
    have e : (Set.univ : Set M) = (({p, q, r, s, t} : Finset M) : Set M) := by
      ext x
      simpa using hx x
    rw [← Set.ncard_univ, e, Set.ncard_coe_finset]
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  · intro h
    have : Finite M := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨e⟩ : Nonempty (Fin 5 ≃ M) := ⟨(Finite.equivFinOfCardEq h).symm⟩
    refine ⟨e 0, e 1, e 2, e 3, e 4, by simp [e.injective.eq_iff], fun x => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective x
    fin_cases i <;> simp

/-- The language with one sign for a map. -/
inductive OneMap : ℕ → Type
  | f : OneMap 1

def Turn : Language.{0, 0} := ⟨OneMap, fun _ => Empty⟩

/-- `f(t)`. -/
def fT (t : Term Turn) : Term Turn := .app OneMap.f ![t]

/-- The structure with the map `f`. -/
def turnStr {M : Type} (f : M → M) : Str Turn M where
  fn | .f => fun m => f (m 0)
  rel R := R.elim

/-- The map of a structure for this language. -/
def theMap {M : Type} (S : Str Turn M) (x : M) : M := S.fn OneMap.f fun _ => x

theorem value_fT {M : Type} (S : Str Turn M) (t : Term Turn) (a : ℕ → M) :
    (fT t).value S a = theMap S (t.value S a) :=
  congrArg (S.fn OneMap.f) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

/-- "`f(f(x)) = x` and `f(x) ≠ x` for all `x`." -/
def pairs : Formula Turn := .all 0
  ((Formula.eq (fT (fT (.var 0))) (.var 0)).and (Formula.eq (fT (.var 0)) (.var 0)).not)

/-- "`f(f(f(f(x)))) = x` and `f(f(x)) ≠ x` for all `x`." -/
def fours : Formula Turn := .all 0
  ((Formula.eq (fT (fT (fT (fT (.var 0))))) (.var 0)).and
    (Formula.eq (fT (fT (.var 0))) (.var 0)).not)

theorem holds_pairs {M : Type} (S : Str Turn M) (a : ℕ → M) : pairs.Holds S a ↔
    ∀ x, theMap S (theMap S x) = x ∧ theMap S x ≠ x := by
  simp [pairs, Formula.not, Formula.Holds, value_fT, Term.value]

theorem holds_fours {M : Type} (S : Str Turn M) (a : ℕ → M) : fours.Holds S a ↔
    ∀ x, theMap S (theMap S (theMap S (theMap S x))) = x ∧ theMap S (theMap S x) ≠ x := by
  simp [fours, Formula.not, Formula.Holds, value_fT, Term.value]

/-- If `f` comes back to `x` after `n` steps and never earlier, for every `x`, then `n` divides the
number of elements: they lie on circles with `n` places. -/
theorem dvd_of_circles {M : Type} [Finite M] [Nonempty M] {n : ℕ} (hn : 0 < n) (f : M → M)
    (h1 : ∀ x, f^[n] x = x) (h2 : ∀ k, 0 < k → k < n → ∀ x, f^[k] x ≠ x) : n ∣ Nat.card M := by
  have hf : Bijective f := by
    refine Finite.injective_iff_bijective.1 fun x y h => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [← h1 x, ← h1 y, iterate_succ_apply, iterate_succ_apply, h]
  let g : Equiv.Perm M := Equiv.ofBijective f hf
  have hg : ∀ k x, (g ^ k) x = f^[k] x := fun k x => by
    rw [← Equiv.Perm.iterate_eq_pow]; rfl
  have ho : orderOf g = n := (orderOf_eq_iff hn).2 ⟨Equiv.ext fun x => (hg n x).trans (h1 x),
    fun k hk hk0 e => by
      obtain ⟨x⟩ := ‹Nonempty M›
      exact h2 k hk0 hk x ((hg k x).symm.trans (by rw [e]; rfl))⟩
  have free : ∀ x : M, MulAction.stabilizer (Subgroup.zpowers g) x = ⊥ := by
    refine fun x => (Subgroup.eq_bot_iff_forall _).2 ?_
    rintro ⟨p, hp⟩ hx
    obtain ⟨k, hk, rfl⟩ : ∃ k < n, g ^ k = p := by
      classical
      have := (mem_zpowers_iff_mem_range_orderOf (x := g) (y := p)).1 hp
      simpa [ho] using this
    have h3 : f^[k] x = x := (hg k x).symm.trans hx
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rfl
    · exact absurd h3 (h2 k h0 hk x)
  have e := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd free)
  rw [Nat.card_prod, Nat.card_zpowers, ho] at e
  exact ⟨_, e.trans (mul_comm _ _)⟩

/-- The introduction to assignment `sizes`: the finite models of the sentence `pairs` have an even
number of elements, and each even number from `2` on is the size of a model. -/
theorem sizes_even : pairs.free = ∅ ∧ Sizes pairs = {n | 1 ≤ n ∧ 2 ∣ n} := by
  refine ⟨?_, Set.ext fun n => and_congr_right fun hn => ⟨?_, ?_⟩⟩
  · simp [pairs, Formula.free, Formula.not, fT, Term.vars]
  · rintro ⟨M, S, hM, hS⟩
    obtain ⟨_, ⟨m⟩⟩ := finite_of_size hM hn
    have h := (holds_pairs S fun _ => m).1 (hS _)
    have : Nonempty M := ⟨m⟩
    rw [← hM]
    refine dvd_of_circles two_pos (theMap S) (fun x => (h x).1) fun k h1 h2 x => ?_
    obtain rfl : k = 1 := by omega
    exact (h x).2
  · rintro ⟨k, rfl⟩
    refine ⟨ZMod 2 × Fin k, turnStr fun x => (x.1 + 1, x.2), by simp, fun a => ?_⟩
    refine (holds_pairs _ a).2 fun x => ?_
    obtain ⟨x, y⟩ := x
    change (x + 1 + 1, y) = (x, y) ∧ (x + 1, y) ≠ (x, y)
    simp only [Prod.mk.injEq, and_true, ne_eq]
    revert x
    decide

/-- Assignment `sizes`, part 1: a sentence with only the size `5`; one with all sizes except `5`, in
this case the denial of the first; and one whose sizes are the multiples of `4`. -/
theorem sizes_one :
    (five.free = ∅ ∧ Sizes five = {5}) ∧
    (five.not.free = ∅ ∧ Sizes five.not = {n | 1 ≤ n ∧ n ≠ 5}) ∧
    (fours.free = ∅ ∧ Sizes fours = {n | 1 ≤ n ∧ 4 ∣ n}) := by
  have f5 : five.free = ∅ := by
    ext z
    simp only [five, ne, Formula.free, Formula.not, Term.vars, Set.mem_sdiff, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    grind
  refine ⟨⟨f5, Set.ext fun n => ⟨?_, ?_⟩⟩, ⟨by simp [Formula.not, Formula.free, f5],
    Set.ext fun n => and_congr_right fun hn => ⟨?_, fun h => ?_⟩⟩, ?_,
    Set.ext fun n => and_congr_right fun hn => ⟨?_, ?_⟩⟩
  · rintro ⟨hn, M, S, hM, hS⟩
    obtain ⟨_, ⟨m⟩⟩ := finite_of_size hM hn
    exact hM.symm.trans ((holds_five S fun _ => m).1 (hS _))
  · rintro rfl
    exact ⟨by norm_num, Fin 5, bare _, by simp, fun a => (holds_five _ a).2 (by simp)⟩
  · rintro ⟨M, S, hM, hS⟩ rfl
    obtain ⟨_, ⟨m⟩⟩ := finite_of_size hM hn
    exact hS (fun _ => m) ((holds_five S _).2 hM)
  · exact ⟨Fin n, bare _, by simp, fun a k => h (by simpa using (holds_five _ a).1 k)⟩
  · simp [fours, Formula.free, Formula.not, fT, Term.vars]
  · rintro ⟨M, S, hM, hS⟩
    obtain ⟨_, ⟨m⟩⟩ := finite_of_size hM hn
    have h := (holds_fours S fun _ => m).1 (hS _)
    have : Nonempty M := ⟨m⟩
    rw [← hM]
    refine dvd_of_circles four_pos (theMap S) (fun x => (h x).1) fun k h1 h2 x hx => ?_
    have h3 := (h x).2
    have h4 := (h x).1
    obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · have hx : theMap S x = x := hx
      exact h3 (by rw [hx, hx])
    · exact h3 hx
    · have hx : theMap S (theMap S (theMap S x)) = x := hx
      rw [hx] at h4
      exact h3 (by rw [h4, h4])
  · rintro ⟨k, rfl⟩
    refine ⟨ZMod 4 × Fin k, turnStr fun x => (x.1 + 1, x.2), by simp, fun a => ?_⟩
    refine (holds_fours _ a).2 fun x => ?_
    obtain ⟨x, y⟩ := x
    change (x + 1 + 1 + 1 + 1, y) = (x, y) ∧ (x + 1 + 1, y) ≠ (x, y)
    simp only [Prod.mk.injEq, and_true, ne_eq]
    revert x
    decide

/-- The signs `p` and `q` for two maps, the shadows. -/
inductive Shadow : ℕ → Type
  | p : Shadow 1
  | q : Shadow 1

/-- The sign `P` for the places on the edge. -/
inductive Place : ℕ → Type
  | P : Place 1

def Sq : Language.{0, 0} := ⟨Shadow, Place⟩

def pT (t : Term Sq) : Term Sq := .app Shadow.p ![t]
def qT (t : Term Sq) : Term Sq := .app Shadow.q ![t]
def PF (t : Term Sq) : Formula Sq := .rel Place.P ![t]

/-- "Both shadows of each point are places. For any two places `x₀, x₁` there is a point `x₂` with these
shadows. Two points with the same shadows are equal." -/
def square : Formula Sq :=
  (Formula.all 0 ((PF (pT (.var 0))).and (PF (qT (.var 0))))).and
    ((Formula.all 0 (.all 1 ((PF (.var 0)).imp ((PF (.var 1)).imp
        (.ex 2 ((Formula.eq (pT (.var 2)) (.var 0)).and (.eq (qT (.var 2)) (.var 1)))))))).and
      (.all 0 (.all 1 ((Formula.eq (pT (.var 0)) (pT (.var 1))).imp
        ((Formula.eq (qT (.var 0)) (qT (.var 1))).imp (.eq (.var 0) (.var 1)))))))

/-- The set `P` and the maps `p` and `q` of a structure. -/
def places {M : Type} (S : Str Sq M) : Set M := {x | (fun _ => x) ∈ S.rel Place.P}
def shadowP {M : Type} (S : Str Sq M) (x : M) : M := S.fn Shadow.p fun _ => x
def shadowQ {M : Type} (S : Str Sq M) (x : M) : M := S.fn Shadow.q fun _ => x

/-- The structure with a given set and two given maps. -/
def sqStr {M : Type} (P : Set M) (p q : M → M) : Str Sq M where
  fn
    | .p => fun m => p (m 0)
    | .q => fun m => q (m 0)
  rel | .P => {m | m 0 ∈ P}

theorem value_shadow {M : Type} (S : Str Sq M) (t : Term Sq) (a : ℕ → M) :
    (pT t).value S a = shadowP S (t.value S a) ∧ (qT t).value S a = shadowQ S (t.value S a) ∧
      ((PF t).Holds S a ↔ t.value S a ∈ places S) := by
  have e : (fun i => ((![t] : Fin 1 → Term Sq) i).value S a) = fun _ => t.value S a :=
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  refine ⟨congrArg (S.fn Shadow.p) e, congrArg (S.fn Shadow.q) e, ?_⟩
  change (fun i => ((![t] : Fin 1 → Term Sq) i).value S a) ∈ S.rel Place.P ↔ _
  rw [e]
  rfl

theorem holds_square {M : Type} (S : Str Sq M) (a : ℕ → M) : square.Holds S a ↔
    (∀ x, shadowP S x ∈ places S ∧ shadowQ S x ∈ places S) ∧
    (∀ x y, x ∈ places S → y ∈ places S → ∃ z, shadowP S z = x ∧ shadowQ S z = y) ∧
    ∀ x y, shadowP S x = shadowP S y → shadowQ S x = shadowQ S y → x = y := by
  simp [square, Formula.Holds, value_shadow, Term.value]

/-- Assignment `sizes`, part 2, and the note. The sizes of the sentence `square` are the squares. In a
model with `k` places in `P` the pair of its shadows is a bijection from the points to the pairs of
places, so that there are `k ^ 2` points, and each `k ≥ 1` occurs. -/
theorem sizes_two :
    square.free = ∅ ∧ Sizes square = {n | ∃ k, 1 ≤ k ∧ n = k ^ 2} ∧
    ∀ (M : Type) (S : Str Sq M) (a : ℕ → M), square.Holds S a →
      ∃ e : M ≃ places S × places S, ∀ x, ((e x).1 : M) = shadowP S x ∧ ((e x).2 : M) = shadowQ S x := by
  have shadows : ∀ (M : Type) (S : Str Sq M) (a : ℕ → M), square.Holds S a →
      ∃ e : M ≃ places S × places S,
        ∀ x, ((e x).1 : M) = shadowP S x ∧ ((e x).2 : M) = shadowQ S x := by
    intro M S a h
    obtain ⟨h1, h2, h3⟩ := (holds_square S a).1 h
    refine ⟨Equiv.ofBijective (fun x => (⟨_, (h1 x).1⟩, ⟨_, (h1 x).2⟩)) ⟨fun x y e => ?_, ?_⟩,
      fun x => ⟨rfl, rfl⟩⟩
    · simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
      exact h3 x y e.1 e.2
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      obtain ⟨z, rfl, rfl⟩ := h2 x y hx hy
      exact ⟨z, rfl⟩
  refine ⟨?_, Set.ext fun n => ⟨?_, ?_⟩, shadows⟩
  · ext z
    simp only [square, PF, pT, qT, Formula.free, Term.vars, Fin.exists_fin_one,
      Matrix.cons_val_fin_one, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  · rintro ⟨hn, M, S, hM, hS⟩
    obtain ⟨_, ⟨m⟩⟩ := finite_of_size hM hn
    obtain ⟨e, -⟩ := shadows M S (fun _ => m) (hS _)
    have h := Nat.card_congr e
    rw [Nat.card_prod, hM] at h
    refine ⟨Nat.card (places S), Nat.one_le_iff_ne_zero.2 fun h0 => ?_, h.trans (_root_.sq _).symm⟩
    rw [h0] at h
    omega
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Nat.one_le_pow _ _ hk, Fin k × Fin k,
      sqStr {x | x.1 = x.2} (fun x => (x.1, x.1)) (fun x => (x.2, x.2)), by simp [_root_.sq], fun a => ?_⟩
    refine (holds_square _ a).2 ⟨fun x => ⟨rfl, rfl⟩, ?_, ?_⟩
    · rintro ⟨x, x'⟩ ⟨y, y'⟩ hx hy
      obtain rfl : x = x' := hx
      obtain rfl : y = y' := hy
      exact ⟨(x, y), rfl, rfl⟩
    · rintro ⟨x, x'⟩ ⟨y, y'⟩ h1 h2
      have k1 : (x, x) = (y, y) := h1
      have k2 : (x', x') = (y', y') := h2
      exact Prod.ext (Prod.mk.inj k1).1 (Prod.mk.inj k2).1

/-- Assignment `sizes`, the last sentence of the note. The denial of `square` has every number `n ≥ 1` as
a size, the squares too: one takes no places at all. So its sizes are not the numbers that remain. For
the sentence `five` they are, and in general at least the numbers that remain are sizes of the denial. -/
theorem sizes_denial :
    Sizes square.not = {n | 1 ≤ n} ∧ Sizes square.not ≠ {n | 1 ≤ n ∧ n ∉ Sizes square} ∧
    Sizes five.not = {n | 1 ≤ n ∧ n ∉ Sizes five} ∧
    ∀ (L : Language.{u, v}) (φ : Formula L), φ.free = ∅ →
      {n | 1 ≤ n ∧ n ∉ Sizes φ} ⊆ Sizes φ.not := by
  have h1 : Sizes square.not = {n | 1 ≤ n} := by
    refine Set.ext fun n => ⟨fun h => h.1, fun hn => ⟨hn, Fin n, sqStr ∅ id id, by simp, ?_⟩⟩
    exact fun a h => (((holds_square _ a).1 h).1 (a 0)).1
  refine ⟨h1, fun h => ?_, ?_, fun L φ h0 n hn => ?_⟩
  · have h2 : 1 ∈ Sizes square.not := by rw [h1]; exact le_refl 1
    rw [h] at h2
    exact h2.2 (by rw [sizes_two.2.1]; exact ⟨1, le_refl 1, rfl⟩)
  · rw [sizes_one.2.1.2, sizes_one.1.2]
    rfl
  · obtain ⟨hn, h⟩ := hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨hn, Fin n, anyStr L (Fin n), by simp, ((free_variables_full _ φ).2.1 h0).resolve_left
      fun k => h ⟨hn, Fin n, _, by simp, k⟩⟩

/-! ### Two sentences whose signs are kept apart -/

/-- The signs of both languages, each with a mark that says from which language it comes. A sign that
occurs in both now occurs twice. -/
def Both (L : Language.{u, v}) (L' : Language.{u', v'}) : Language :=
  ⟨fun k => L.Fn k ⊕ L'.Fn k, fun k => L.Rel k ⊕ L'.Rel k⟩

section Rename

variable {L : Language.{u, v}} {K : Language.{u', v'}} (f : ∀ {k}, L.Fn k → K.Fn k)
  (r : ∀ {k}, L.Rel k → K.Rel k)

/-- Write each sign of a term, or of a formula, as `f` and `r` say. -/
def renameT : Term L → Term K
  | .var x => .var x
  | .app g t => .app (f g) fun i => renameT (t i)

def rename : Formula L → Formula K
  | .bot => .bot
  | .eq s t => .eq (renameT f s) (renameT f t)
  | .rel R t => .rel (r R) fun i => renameT f (t i)
  | .and φ ψ => .and (rename φ) (rename ψ)
  | .or φ ψ => .or (rename φ) (rename ψ)
  | .imp φ ψ => .imp (rename φ) (rename ψ)
  | .all x φ => .all x (rename φ)
  | .ex x φ => .ex x (rename φ)

/-- A structure for the new signs, read with the old ones. -/
def read {M : Type w} (S : Str K M) : Str L M := ⟨fun g => S.fn (f g), fun R => S.rel (r R)⟩

theorem value_rename {M : Type w} (S : Str K M) (t : Term L) (a : ℕ → M) :
    (renameT f t).value S a = t.value (read f r S) a := by
  induction t with
  | var x => rfl
  | app g t ih => exact congrArg (S.fn (f g)) (funext ih)

theorem holds_rename {M : Type w} (S : Str K M) (φ : Formula L) (a : ℕ → M) :
    (rename f r φ).Holds S a ↔ φ.Holds (read f r S) a := by
  induction φ generalizing a with
  | bot => exact Iff.rfl
  | eq s t => simp only [rename, Formula.Holds, value_rename f r]
  | rel R t =>
    simp only [rename, Formula.Holds, value_rename f r]
    rfl
  | and _ _ h k => exact and_congr (h a) (k a)
  | or _ _ h k => exact or_congr (h a) (k a)
  | imp _ _ h k => exact imp_congr (h a) (k a)
  | all x _ h => exact forall_congr' fun _ => h _
  | ex x _ h => exact exists_congr fun _ => h _

theorem vars_rename (t : Term L) : (renameT f t).vars = t.vars := by
  induction t with
  | var x => rfl
  | app g t ih => simp only [renameT, Term.vars, ih]

theorem free_rename (φ : Formula L) : (rename f r φ).free = φ.free := by
  induction φ <;> simp_all [rename, Formula.free, vars_rename]

end Rename

section Two

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

/-- `φ` with the signs of the first language, `ψ` with those of the second. -/
def left (L' : Language.{u', v'}) (φ : Formula L) : Formula (Both L L') :=
  rename (K := Both L L') Sum.inl Sum.inl φ
def right (L : Language.{u, v}) (ψ : Formula L') : Formula (Both L L') :=
  rename (K := Both L L') Sum.inr Sum.inr ψ

/-- One structure for the signs of both languages. -/
def join {M : Type w} (S : Str L M) (T : Str L' M) : Str (Both L L') M where
  fn | .inl g => S.fn g | .inr g => T.fn g
  rel | .inl R => S.rel R | .inr R => T.rel R

theorem holds_join {M : Type w} (S : Str L M) (T : Str L' M) (φ : Formula L) (ψ : Formula L')
    (a : ℕ → M) : ((left L' φ).Holds (join S T) a ↔ φ.Holds S a) ∧
      ((right L ψ).Holds (join S T) a ↔ ψ.Holds T a) :=
  ⟨holds_rename _ _ _ _ _, holds_rename _ _ _ _ _⟩

/-- A structure, carried to another set by a bijection. -/
def carry {M N : Type} (e : M ≃ N) (S : Str L M) : Str L N :=
  ⟨fun g m => e (S.fn g (e.symm ∘ m)), fun R => {m | e.symm ∘ m ∈ S.rel R}⟩

theorem carry_iso {M N : Type} (e : M ≃ N) (S : Str L M) : IsIso S (carry e S) e := by
  have h : ∀ {k : ℕ} (m : Fin k → M), (e.symm ∘ fun i => e (m i)) = m := fun m =>
    funext fun i => e.symm_apply_apply _
  exact ⟨e.bijective, fun g m => by simp only [carry, h],
    fun R m => by simp only [carry, Set.mem_ofPred_eq, h]⟩

/-- A size can be had on each set with this number of elements. -/
theorem size_iff {n : ℕ} (hn : 1 ≤ n) (φ : Formula L) (h0 : φ.free = ∅) {N : Type}
    (hN : Nat.card N = n) : n ∈ Sizes φ ↔ ∃ S : Str L N, ∀ a, φ.Holds S a := by
  refine ⟨?_, fun ⟨S, h⟩ => ⟨hn, N, S, hN, h⟩⟩
  rintro ⟨-, M, S, hM, hS⟩
  obtain ⟨_, _⟩ := finite_of_size hM hn
  obtain ⟨_, _⟩ := finite_of_size hN hn
  obtain ⟨e⟩ := (Finite.card_eq (α := M) (β := N)).1 (hM.trans hN.symm)
  exact ⟨carry e S, ((isomorphism (carry_iso e S) φ).2 h0).1 hS⟩

/-- Assignment `sizes`, part 3, and the second sentence of `good`. If the signs of `φ` and `ψ` are kept
apart, "`φ` and `ψ`" has the common sizes and "`φ` or `ψ`" the sizes of at least one. With signs that
occur in both, "`φ` and `ψ`" may go wrong: `∀ x P(x)` and `∀ x ¬ P(x)` both have every size `n ≥ 1`, and
together they have none. For "or" with common signs nothing goes wrong. -/
theorem sizes_three :
    (∀ (L : Language.{u, v}) (L' : Language.{u', v'}) (φ : Formula L) (ψ : Formula L'),
      φ.free = ∅ → ψ.free = ∅ →
        (((left L' φ).and (right L ψ)).free = ∅ ∧ ((left L' φ).or (right L ψ)).free = ∅) ∧
        Sizes ((left L' φ).and (right L ψ)) = Sizes φ ∩ Sizes ψ ∧
        Sizes ((left L' φ).or (right L ψ)) = Sizes φ ∪ Sizes ψ) ∧
    (Sizes (Formula.all 0 (P 0)) = {n | 1 ≤ n} ∧ Sizes (Formula.all 0 (P 0).not) = {n | 1 ≤ n} ∧
      Sizes ((Formula.all 0 (P 0)).and (.all 0 (P 0).not)) = ∅) ∧
    ∀ (L : Language.{u, v}) (φ ψ : Formula L), φ.free = ∅ → ψ.free = ∅ →
      Sizes (φ.or ψ) = Sizes φ ∪ Sizes ψ := by
  refine ⟨fun L L' φ ψ h0 k0 => ?_, ?_, fun L φ ψ h0 k0 => ?_⟩
  · have f1 : (left L' φ).free = ∅ := (free_rename _ _ φ).trans h0
    have f2 : (right L ψ).free = ∅ := (free_rename _ _ ψ).trans k0
    refine ⟨⟨by simp [Formula.free, f1, f2], by simp [Formula.free, f1, f2]⟩,
      Set.ext fun n => ?_, Set.ext fun n => ?_⟩
    · constructor
      · rintro ⟨hn, M, S, hM, hS⟩
        exact ⟨⟨hn, M, _, hM, fun a => (holds_rename _ _ S φ a).1 (hS a).1⟩,
          ⟨hn, M, _, hM, fun a => (holds_rename _ _ S ψ a).1 (hS a).2⟩⟩
      · rintro ⟨⟨hn, M, S, hM, hS⟩, h⟩
        obtain ⟨T, hT⟩ := (size_iff hn ψ k0 hM).1 h
        exact ⟨hn, M, join S T, hM, fun a =>
          ⟨(holds_join S T φ ψ a).1.2 (hS a), (holds_join S T φ ψ a).2.2 (hT a)⟩⟩
    · constructor
      · rintro ⟨hn, M, S, hM, hS⟩
        obtain ⟨_, _⟩ := finite_of_size hM hn
        rcases hS fun _ => Classical.arbitrary M with h | h
        · exact Or.inl ⟨hn, M, read (K := Both L L') Sum.inl Sum.inl S, hM,
            ((free_variables_full _ φ).2.1 h0).resolve_right fun k =>
              k _ ((holds_rename _ _ S φ _).1 h)⟩
        · exact Or.inr ⟨hn, M, read (K := Both L L') Sum.inr Sum.inr S, hM,
            ((free_variables_full _ ψ).2.1 k0).resolve_right fun k =>
              k _ ((holds_rename _ _ S ψ _).1 h)⟩
      · rintro (⟨hn, M, S, hM, hS⟩ | ⟨hn, M, S, hM, hS⟩) <;>
          obtain ⟨_, _⟩ := finite_of_size hM hn
        · exact ⟨hn, M, join S (anyStr L' M), hM, fun a =>
            Or.inl ((holds_join S (anyStr L' M) φ ψ a).1.2 (hS a))⟩
        · exact ⟨hn, M, join (anyStr L M) S, hM, fun a =>
            Or.inr ((holds_join (anyStr L M) S φ ψ a).2.2 (hS a))⟩
  · refine ⟨Set.ext fun n => ⟨fun h => h.1, fun hn => ?_⟩,
      Set.ext fun n => ⟨fun h => h.1, fun hn => ?_⟩, Set.eq_empty_of_forall_notMem fun n h => ?_⟩
    · exact ⟨hn, Fin n, ⟨fun f => f.elim, fun _ => Set.univ⟩, by simp, fun _ _ => trivial⟩
    · exact ⟨hn, Fin n, ⟨fun f => f.elim, fun _ => ∅⟩, by simp, fun _ _ h => h⟩
    · obtain ⟨hn, M, S, hM, hS⟩ := h
      obtain ⟨_, ⟨m⟩⟩ := finite_of_size hM hn
      exact (hS fun _ => m).2 m ((hS fun _ => m).1 m)
  · refine Set.ext fun n => ⟨?_, ?_⟩
    · rintro ⟨hn, M, S, hM, hS⟩
      obtain ⟨_, _⟩ := finite_of_size hM hn
      rcases hS fun _ => Classical.arbitrary M with h | h
      · exact Or.inl ⟨hn, M, S, hM,
          ((free_variables_full _ φ).2.1 h0).resolve_right fun k => k _ h⟩
      · exact Or.inr ⟨hn, M, S, hM,
          ((free_variables_full _ ψ).2.1 k0).resolve_right fun k => k _ h⟩
    · rintro (⟨hn, M, S, hM, hS⟩ | ⟨hn, M, S, hM, hS⟩)
      · exact ⟨hn, M, S, hM, fun a => Or.inl (hS a)⟩
      · exact ⟨hn, M, S, hM, fun a => Or.inr (hS a)⟩

end Two

end Sizes

/-! ### The same proof twice -/

/-- Assignment `two-versions`, the note: "for every … there is" does not give "there is … for every".
The other direction is right. The structure in which it goes wrong has two elements and equality. -/
theorem two_versions :
    (∀ (X Y : Type) (r : X → Y → Prop), (∃ y, ∀ x, r x y) → ∀ x, ∃ y, r x y) ∧
    (∀ x : Bool, ∃ y, x = y) ∧ ¬ ∃ y : Bool, ∀ x, x = y :=
  ⟨fun _ _ _ ⟨y, h⟩ x => ⟨y, h x⟩, by decide, by decide⟩

end Arche.Drills.Claims.Sentences
