import Arche.Lessons.FiniteTowers
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Choose

/-! M076. A poset diagram, written out in the equations used in the lesson.
Composition `f ≫ g` here reads `g ∘ f` in the lesson. -/

namespace Arche.CofinalStages
open CategoryTheory

universe i u v

section
variable {I : Type i} [PartialOrder I] {C : Type u} [Category.{v} C]

structure Diagram (I : Type i) [PartialOrder I] (C : Type u) [Category.{v} C] where
  obj : I → C
  go : ∀ {i j}, i ≤ j → (obj i ⟶ obj j)
  idle : ∀ i, go (le_refl i) = 𝟙 (obj i)
  path : ∀ {i j k} (h : i ≤ j) (g : j ≤ k), go h ≫ go g = go (h.trans g)

/-- Cocones with a fixed target, indexed by a full subposet. -/
@[ext]
structure Family (D : Diagram I C) (S : Set I) (X : C) where
  leg : ∀ i ∈ S, D.obj i ⟶ X
  agree : ∀ {i j} (hi : i ∈ S) (hj : j ∈ S) (h : i ≤ j), D.go h ≫ leg j hj = leg i hi

variable {D : Diagram I C} {S : Set I} {X L : C}

def restrict (S : Set I) (b : Family D Set.univ X) : Family D S X where
  leg i _ := b.leg i trivial
  agree _ _ h := b.agree trivial trivial h

def DirectedStages (I : Type i) [PartialOrder I] : Prop :=
  Nonempty I ∧ ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k

def Cofinal (S : Set I) : Prop := ∀ i, ∃ j ∈ S, i ≤ j

def Meets (S : Set I) : Prop :=
  ∀ j ∈ S, ∀ k ∈ S, ∃ u ∈ S, j ≤ u ∧ k ≤ u

theorem retainedBound (joins : DirectedStages I) (reach : Cofinal S) : Meets S := by
  intro j _ k _
  obtain ⟨t, hj, hk⟩ := joins.2 j k
  obtain ⟨u, hu, htu⟩ := reach t
  exact ⟨u, hu, hj.trans htu, hk.trans htu⟩

/-- Travel via a retained upper stage u. -/
theorem through (a : Family D S X) {i j u : I} (hj : j ∈ S) (hu : u ∈ S)
    (h : i ≤ j) (g : j ≤ u) :
    D.go h ≫ a.leg j hj = D.go (h.trans g) ≫ a.leg u hu := by
  rw [← a.agree hj hu g, ← Category.assoc, D.path]

theorem independent (meet : Meets S) (a : Family D S X) {i j k : I}
    (hj : j ∈ S) (hk : k ∈ S) (h : i ≤ j) (g : i ≤ k) :
    D.go h ≫ a.leg j hj = D.go g ≫ a.leg k hk := by
  obtain ⟨u, hu, hju, hku⟩ := meet j hj k hk
  exact (through a hj hu h hju).trans (through a hk hu g hku).symm

/-- A chosen reading is also the reading at any retained upper stage. -/
theorem reconstruct (meet : Meets S) (pick : I → I) (kept : ∀ i, pick i ∈ S)
    (above : ∀ i, i ≤ pick i) (a : Family D S X) :
    ∃! b : Family D Set.univ X, restrict S b = a := by
  let leg := fun i => D.go (above i) ≫ a.leg (pick i) (kept i)
  have read (i j : I) (hj : j ∈ S) (h : i ≤ j) :
      leg i = D.go h ≫ a.leg j hj := independent meet a (kept i) hj (above i) h
  have law {i h : I} (g : i ≤ h) : D.go g ≫ leg h = leg i := by
    change D.go g ≫ D.go (above h) ≫ _ = _
    rw [← Category.assoc, D.path]
    exact (read i _ (kept h) (g.trans (above h))).symm
  let b : Family D Set.univ X := ⟨fun i _ => leg i, fun _ _ g => law g⟩
  refine ⟨b, ?_, ?_⟩
  · apply Family.ext
    funext j hj
    change leg j = a.leg j hj
    rw [read j j hj le_rfl, D.idle, Category.id_comp]
  · intro c hc
    apply Family.ext
    funext i _
    change c.leg i trivial = D.go (above i) ≫ a.leg _ _
    rw [← hc]
    exact (c.agree trivial trivial (above i)).symm

theorem extension (joins : DirectedStages I) (reach : Cofinal S) (a : Family D S X) :
    ∃! b : Family D Set.univ X, restrict S b = a := by
  have meet := retainedBound joins reach
  choose pick kept above using reach
  exact reconstruct meet pick kept above a

def Factors (c : Family D S L) (b : Family D S X) (f : L ⟶ X) : Prop :=
  ∀ i hi, c.leg i hi ≫ f = b.leg i hi

def Universal (c : Family D S L) : Prop :=
  ∀ (X : C) (b : Family D S X), ∃! f, Factors c b f

def post (c : Family D Set.univ L) (f : L ⟶ X) : Family D Set.univ X where
  leg i hi := c.leg i hi ≫ f
  agree hi hj h := by rw [← Category.assoc, c.agree hi hj h]

theorem factorsIff (joins : DirectedStages I) (reach : Cofinal S)
    (c : Family D Set.univ L) (b : Family D Set.univ X) (f : L ⟶ X) :
    Factors c b f ↔ Factors (restrict S c) (restrict S b) f := by
  refine ⟨fun h i _ => h i trivial, fun h => ?_⟩
  have heq : restrict S (post c f) = restrict S b := by
    apply Family.ext
    exact funext fun i => funext (h i)
  have eq := (extension joins reach (restrict S b)).unique heq rfl
  intro i hi
  exact congrArg (fun t => t.leg i hi) eq

theorem colimitTest (joins : DirectedStages I) (reach : Cofinal S)
    (c : Family D Set.univ L) : Universal c ↔ Universal (restrict S c) := by
  constructor
  · intro hc X a
    obtain ⟨b, rfl, _⟩ := extension joins reach a
    obtain ⟨f, hf, unique⟩ := hc X b
    exact ⟨f, (factorsIff joins reach c b f).mp hf,
      fun g hg => unique g ((factorsIff joins reach c b g).mpr hg)⟩
  · intro hc X b
    obtain ⟨f, hf, unique⟩ := hc X (restrict S b)
    exact ⟨f, (factorsIff joins reach c b f).mpr hf,
      fun g hg => unique g ((factorsIff joins reach c b g).mp hg)⟩
end

/-- Use a separate type so the ambient order on ℕ cannot silently take over. -/
@[ext] structure Degree where
  val : ℕ
  positive : 0 < val

instance : PartialOrder Degree where
  le d e := d.val ∣ e.val
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h g := Degree.ext (Nat.dvd_antisymm h g)

def three : Degree := ⟨3, by decide⟩
def fact (n : ℕ) : Degree := ⟨n.factorial, Nat.factorial_pos n⟩
def power (n : ℕ) : Degree := ⟨2 ^ n, Nat.pow_pos (by decide)⟩
def factorials : Set Degree := {d | ∃ n : ℕ, 0 < n ∧ fact n = d}
def powers : Set Degree := Set.range power

theorem directedDegrees : DirectedStages Degree := by
  refine ⟨⟨three⟩, fun d e => ?_⟩
  exact ⟨⟨d.val * e.val, Nat.mul_pos d.positive e.positive⟩,
    dvd_mul_right _ _, dvd_mul_left _ _⟩

theorem factorialMeets : Meets factorials := by
  rintro _ ⟨m, hm, rfl⟩ _ ⟨n, _, rfl⟩
  exact ⟨fact (max m n), ⟨_, hm.trans_le (le_max_left m n), rfl⟩,
    Nat.factorial_dvd_factorial (le_max_left m n),
    Nat.factorial_dvd_factorial (le_max_right m n)⟩

theorem factorialExtension {C : Type u} [Category.{v} C] {D : Diagram Degree C} {X : C}
    (a : Family D factorials X) : ∃! b : Family D Set.univ X, restrict factorials b = a :=
  reconstruct factorialMeets (fun d => fact d.val) (fun d => ⟨_, d.positive, rfl⟩)
    (fun d => Nat.dvd_factorial d.positive le_rfl) a

def Sheet (d : Degree) := {k : ℕ // 0 < k ∧ k ∣ d.val}

/-- The opening sheet and the first entries displayed in each file. -/
theorem firstSheets :
    (∀ k : ℕ, (0 < k ∧ k ∣ 6) ↔ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) ∧
    (List.range 5).map (fun n => (power n).val) = [1, 2, 4, 8, 16] ∧
    [1, 2, 3, 4, 5].map (fun n => (fact n).val) = [1, 2, 6, 24, 120] := by
  refine ⟨?_, rfl, rfl⟩
  have check : ∀ k : Fin 7, (0 < k.val ∧ k.val ∣ 6) ↔
      k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 6 := by decide
  intro k
  by_cases h : k < 7
  · exact check ⟨k, h⟩
  · have hn : ¬ k ∣ 6 := fun hd => h (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd))
    simp only [hn, and_false, false_iff]
    omega

def sheets : Diagram Degree Type where
  obj := Sheet
  go := fun {_ _} h => TypeCat.ofHom fun k => ⟨k.val, k.property.1, dvd_trans k.property.2 h⟩
  idle _ := rfl
  path _ _ := rfl

def colour (f : ℕ → Bool) : Family sheets Set.univ Bool where
  leg _ _ := TypeCat.ofHom fun k => f k.val
  agree _ _ _ := rfl

def blue := colour (fun _ => false)
def redThree := colour (fun k => decide (k = 3))

theorem miss (n : ℕ) : ¬ (3 : ℕ) ∣ 2 ^ n :=
  fun h => (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)

theorem twoCompletions :
    redThree ≠ blue ∧ restrict powers redThree = restrict powers blue := by
  have different : redThree ≠ blue := by
    intro h
    have e := congrArg (fun c : Family sheets Set.univ Bool =>
      (c.leg three trivial) (⟨3, by decide, dvd_refl _⟩ : Sheet three)) h
    exact (by decide : true ≠ false) e
  have same : restrict powers redThree = restrict powers blue := by
    apply Family.ext
    funext d hd
    obtain ⟨n, rfl⟩ := hd
    ext k
    change decide (k.val = 3) = false
    have hk : k.val ∣ 2 ^ n := k.property.2
    exact decide_eq_false fun h => miss n (h ▸ hk)
  exact ⟨different, same⟩

theorem lostColour : DirectedStages Degree ∧ Meets powers ∧
    (∀ n : ℕ, ∃ d ∈ powers, n < d.val) ∧ ¬ Cofinal powers ∧
    ¬ (∃! b : Family sheets Set.univ Bool, restrict powers b = restrict powers blue) := by
  obtain ⟨different, same⟩ := twoCompletions
  refine ⟨directedDegrees, ?_, ?_, ?_, fun h => different (h.unique same rfl)⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨power (max m n), ⟨_, rfl⟩, pow_dvd_pow 2 (le_max_left m n),
      pow_dvd_pow 2 (le_max_right m n)⟩
  · intro n
    refine ⟨power n, ⟨n, rfl⟩, ?_⟩
    change n < 2 ^ n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  · intro h
    obtain ⟨_, ⟨n, rfl⟩, hd⟩ := h three
    exact miss n hd


theorem sheetsAnswer :
    (¬ ∃! b : Family sheets Set.univ Bool, restrict powers b = restrict powers blue) ∧
    ∀ a : Family sheets factorials Bool, ∃! b : Family sheets Set.univ Bool,
      restrict factorials b = a :=
  ⟨lostColour.2.2.2.2, factorialExtension⟩

def offDiagonal : Set (ℕ × ℕ) := {i | i.1 ≠ i.2}

theorem grid {C : Type u} [Category.{v} C] {D : Diagram (ℕ × ℕ) C} {X : C}
    (a : Family D offDiagonal X) :
    (∃! b : Family D Set.univ X, restrict offDiagonal b = a) ∧
    ¬ ((5, 4) : ℕ × ℕ) ≤ (4, 5) ∧ ¬ ((4, 5) : ℕ × ℕ) ≤ (5, 4) ∧
    (5, 5) ∉ offDiagonal ∧
    D.go (by decide : (4, 4) ≤ ((5, 4) : ℕ × ℕ)) ≫ a.leg (5, 4) (by simp [offDiagonal]) =
      D.go (by decide : (4, 4) ≤ ((4, 5) : ℕ × ℕ)) ≫ a.leg (4, 5) (by simp [offDiagonal]) := by
  have bounds : DirectedStages (ℕ × ℕ) := by
    refine ⟨⟨(0, 0)⟩, ?_⟩
    rintro ⟨r, s⟩ ⟨p, q⟩
    exact ⟨(max r p, max s q), ⟨le_max_left _ _, le_max_left _ _⟩,
      ⟨le_max_right _ _, le_max_right _ _⟩⟩
  have reach : Cofinal offDiagonal := by
    rintro ⟨r, s⟩
    by_cases h : r = s
    · subst s
      exact ⟨(r + 1, r), Nat.succ_ne_self r, Nat.le_succ r, le_rfl⟩
    · exact ⟨(r, s), h, le_rfl⟩
  refine ⟨extension bounds reach a, by decide, by decide, by simp [offDiagonal], ?_⟩
  have hu : (6, 5) ∈ offDiagonal := by simp [offDiagonal]
  exact (through a (by simp [offDiagonal] : (5, 4) ∈ offDiagonal) hu
    (by decide : (4, 4) ≤ ((5, 4) : ℕ × ℕ)) (by decide)).trans
    (through a (by simp [offDiagonal] : (4, 5) ∈ offDiagonal) hu
      (by decide : (4, 4) ≤ ((4, 5) : ℕ × ℕ)) (by decide)).symm

/-- Reindex the constant singleton on a one-object discrete category.
A leg is Unit → Bool. Along each index arrow compatibility is equality. -/
def collapse : Discrete Bool ⥤ Discrete Unit := Discrete.functor fun _ => Discrete.mk ()

def copies (i : Discrete Bool) : Unit → Bool := fun _ => i.as

theorem duplicate :
    (∀ t : Discrete Unit, ∃ s : Discrete Bool, Nonempty (t ⟶ collapse.obj s)) ∧
    (∀ i j : Discrete Bool, (i ⟶ j) → copies i = copies j) ∧
    ¬ ∃ b : Discrete Unit → Unit → Bool, ∀ i, b (collapse.obj i) = copies i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨⟩⟩
    exact ⟨Discrete.mk true, ⟨𝟙 _⟩⟩
  · intro i j h
    exact funext fun _ => Discrete.eq_of_hom h
  · rintro ⟨b, hb⟩
    have eq := (hb (Discrete.mk true)).symm.trans (hb (Discrete.mk false))
    exact (by decide : true ≠ false) (congrFun eq ())

section
open Arche.FiniteTowers

variable (F : Type i) (Ω : Type u) [Field F] [Fintype F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω]

def fields : Diagram Degree (Type u) where
  obj d := K F Ω d.val
  go := fun {d e} h => TypeCat.ofHom fun x =>
    ⟨x.val, (inclusionTest F Ω d.positive e.positive).mpr h x.property⟩
  idle _ := rfl
  path _ _ := rfl

theorem fieldReturn (X : Type u) :
    (∀ a : Family (fields F Ω) factorials X, ∃! b : Family (fields F Ω) Set.univ X,
      restrict factorials b = a) ∧
    ∀ n : ℕ, ¬ K F Ω 3 ≤ K F Ω (2 ^ n) := by
  refine ⟨factorialExtension, ?_⟩
  intro n h
  exact miss n ((inclusionTest F Ω (by decide : 0 < 3) (Nat.pow_pos (by decide : 0 < 2))).mp h)

end
end Arche.CofinalStages
