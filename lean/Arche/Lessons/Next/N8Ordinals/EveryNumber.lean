import Arche.Lessons.Next.N8Ordinals.LastExponent
import Arche.Lessons.Next.N8Ordinals.Lines
import Arche.Lessons.Next.N8Ordinals.Epsilon
open Ordinal Order Filter Topology
open scoped Ordinal
noncomputable section
namespace Arche.Lessons.Next.N8Ordinals.EveryNumber
open Rounds LastExponent

/-- A map of the ordinals up to `g` into the reals as in logic.ordinals.lines (b). -/
structure Placed (g : Ordinal.{0}) (f : Ordinal.{0} → ℝ) : Prop where
  lt : ∀ a ≤ g, ∀ b ≤ g, a < b → f a < f b
  sup : ∀ l ≤ g, IsSuccLimit l → ∀ p < f l, ∃ d < l, p < f d

variable {g : Ordinal.{0}} {f : Ordinal.{0} → ℝ}

lemma Placed.le (h : Placed g f) {a b : Ordinal.{0}} (ha : a ≤ g) (hb : b ≤ g) (ab : a ≤ b) :
    f a ≤ f b := by
  rcases ab.lt_or_eq with l | rfl
  · exact (h.lt a ha b hb l).le
  · exact le_rfl

lemma Placed.inj (h : Placed g f) : Set.InjOn f (Set.Iic g) := by
  intro a ha b hb e
  rcases lt_trichotomy a b with l | l | l
  · exact ((h.lt a ha b hb l).ne e).elim
  · exact l
  · exact ((h.lt b hb a ha l).ne e.symm).elim

/-- To the right of `f b` there is always a gap. -/
lemma Placed.gap (h : Placed g f) {b : Ordinal.{0}} (hb : b ≤ g) :
    ∃ q > f b, ∀ z ≤ g, b < z → q ≤ f z := by
  rcases hb.lt_or_eq with l | rfl
  · have l' : b + 1 ≤ g := add_one_le_iff.mpr l
    exact ⟨f (b + 1), h.lt b hb _ l' (lt_add_one b),
      fun z hz bz => h.le l' hz (add_one_le_iff.mpr bz)⟩
  · exact ⟨f b + 1, by linarith, fun z hz bz => (hz.not_gt bz).elim⟩

/-- Step 2: the same points are isolated. -/
lemma same_isolated (h : Placed g f) {A : Set Ordinal.{0}} (hA : A ⊆ Set.Iic g) {b : Ordinal.{0}}
    (hb : b ∈ A) : LastExponent.Isolated A b ↔ Rounds.Isolated (f '' A) (f b) := by
  constructor
  · rintro ⟨_, alt⟩
    obtain ⟨q, hq, right⟩ := h.gap (hA hb)
    obtain ⟨p, hp, left⟩ : ∃ p < f b, ∀ z ∈ A, z < b → f z ≤ p := by
      rcases alt with rfl | ⟨d, hd, no⟩
      · exact ⟨f 0 - 1, by linarith, fun z _ hz => (not_lt_of_ge zero_le hz).elim⟩
      · have dg : d ≤ g := hd.le.trans (hA hb)
        exact ⟨f d, h.lt d dg b (hA hb) hd, fun z hz zb =>
          h.le (hA hz) dg (not_lt.mp fun dz => no z hz ⟨dz, zb⟩)⟩
    refine ⟨⟨b, hb, rfl⟩, p, q, hp, hq, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ h1 h2
    rcases lt_trichotomy z b with l | rfl | l
    · exact ((left z hz l).not_gt h1).elim
    · rfl
    · exact ((right z (hA hz) l).not_gt h2).elim
  · rintro ⟨_, p, q, hp, hq, only⟩
    by_contra hn
    have b0 : b ≠ 0 := fun e => hn ⟨hb, Or.inl e⟩
    have dense : ∀ d < b, ∃ z ∈ A, d < z ∧ z < b := by
      intro d hd
      by_contra no
      push Not at no
      exact hn ⟨hb, Or.inr ⟨d, hd, fun z hz k => (no z hz k.1).not_gt k.2⟩⟩
    -- `b` is a limit ordinal
    have lim : IsSuccLimit b := by
      rcases zero_or_succ_or_isSuccLimit b with e | ⟨d, rfl⟩ | l
      · exact (b0 e).elim
      · obtain ⟨z, _, h1, h2⟩ := dense d (lt_succ d)
        exact ((lt_succ_iff.mp h2).not_gt h1).elim
      · exact l
    obtain ⟨d, hd, pd⟩ := h.sup b (hA hb) lim p hp
    obtain ⟨z, hz, dz, zb⟩ := dense d hd
    have h1 := h.lt d (hd.le.trans (hA hb)) z (hA hz) dz
    have h2 := h.lt z (hA hz) b (hA hb) zb
    exact h2.ne (only (f z) ⟨z, hz, rfl⟩ (pd.trans h1) (h2.trans hq))

/-- Step 3: `F_x = f(X_x)`. -/
lemma rounds_eq (h : Placed g f) (x : Ordinal.{0}) :
    rounds (f '' Set.Iic g) x = f '' X g x := by
  have := erase_copy (iso := Rounds.Isolated) (iso' := LastExponent.Isolated) (U := Set.univ)
    h.inj (Set.inter_univ (f '' Set.Iic g)) (fun A hA B _ e b hb => by
      rw [Set.inter_univ] at e
      rw [e]
      exact same_isolated h hA hb) x
  rwa [Set.inter_univ] at this

/-- Among the ordinals up to `ω^a` only `ω^a` has a last exponent that is at least `a`. -/
lemma only_top {a b : Ordinal.{0}} (hb : b ≤ ω ^ a) (b0 : 0 < b) (h : a ≤ last b) : b = ω ^ a :=
  le_antisymm hb (((opow_le_opow_iff_right one_lt_omega0).mpr h).trans (endsIn_last b0).le)

lemma last_opow (a : Ordinal.{0}) : last (ω ^ a) = a := by
  have := (endsIn_add_opow 0 a).last_eq
  rwa [zero_add] at this

/-- logic.ordinals.every-number.proof. -/
theorem every_number (a : Ordinal.{0}) (ha : (Set.Iio a).Countable) :
    ∃ F : Set ℝ, IsClosed F ∧ Bornology.IsBounded F ∧ F.Countable ∧
      rounds F a ≠ ∅ ∧ rounds F (a + 1) = ∅ := by
  -- Step 1: the ordinals up to `ω^a`, placed among the numbers
  have cg : (Set.Iio (ω ^ a + 1)).Countable := by
    refine ((Epsilon.power_countable a ha).insert (ω ^ a)).mono fun x hx => ?_
    exact (lt_add_one_iff.mp hx).eq_or_lt
  obtain ⟨u, hu⟩ := (Lines.lines (ω ^ a + 1)).2.1 cg
  have cb := (Lines.lines (ω ^ a + 1)).2.2 u hu
    ⟨ω ^ a, Set.mem_Iio.mpr (lt_add_one (ω ^ a)), fun x hx => lt_add_one_iff.mp hx⟩
  let f : Ordinal.{0} → ℝ := fun x => if h : x < ω ^ a + 1 then u ⟨x, h⟩ else 0
  have fu : ∀ x (h : x < ω ^ a + 1), f x = u ⟨x, h⟩ := fun x h => dite_eq_left h
  have img : f '' Set.Iic (ω ^ a) = Set.range u := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, Set.mem_Iio.mpr (lt_add_one_iff.mpr hx)⟩, (fu x _).symm⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, Set.mem_Iic.mpr (lt_add_one_iff.mp hx), fu x hx⟩
  have pl : Placed (ω ^ a) f := by
    constructor
    · intro x hx y hy xy
      rw [fu x (lt_add_one_iff.mpr hx), fu y (lt_add_one_iff.mpr hy)]
      exact hu.strictMono xy
    · intro l hl lim p hp
      rw [fu l (lt_add_one_iff.mpr hl)] at hp
      obtain ⟨_, ⟨d, hd, rfl⟩, h⟩ := (lt_isLUB_iff (hu.sup ⟨l, _⟩ lim)).mp hp
      exact ⟨d, hd, by rwa [fu d d.2]⟩
  refine ⟨f '' Set.Iic (ω ^ a), by rw [img]; exact cb.1, by rw [img]; exact cb.2, ?_, ?_, ?_⟩
  · rw [img]
    have := cg.to_subtype
    exact Set.countable_range u
  · rw [rounds_eq pl]
    refine (Set.Nonempty.image f ⟨ω ^ a, ?_⟩).ne_empty
    rcases eq_or_ne a 0 with e | h
    · simp only [X, e, erase_zero]
      exact Set.mem_Iic.mpr le_rfl
    · -- for `a ≥ 1` the set `X_a` consists of `ω^a` alone
      have single : X (ω ^ a) a = {ω ^ a} := by
        rw [show X (ω ^ a) a = _ from claim (ω ^ a) a (one_le_iff_ne_zero.mpr h)]
        ext b
        constructor
        · rintro ⟨hb, b0, k⟩
          exact only_top hb b0 k
        · rintro rfl
          exact ⟨le_rfl, opow_pos a omega0_pos, (last_opow a).ge⟩
      rw [single]
      rfl
  · rw [rounds_eq pl, show X (ω ^ a) (a + 1) = _ from claim (ω ^ a) (a + 1) le_add_self]
    refine Set.image_eq_empty.mpr (Set.eq_empty_iff_forall_notMem.mpr ?_)
    rintro b ⟨hb, b0, h⟩
    have e := only_top hb b0 (le_self_add.trans h)
    rw [e, last_opow] at h
    exact (lt_add_one a).not_ge h

end Arche.Lessons.Next.N8Ordinals.EveryNumber
