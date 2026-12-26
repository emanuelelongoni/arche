import Arche.Lessons.Next.N4Most.ClosedCover
import Mathlib.NumberTheory.Real.Irrational

/-! A closed set of real numbers without an interval has a translate without rational numbers. -/

namespace Arche.Lessons.Next.N4Most.Shift
open Set ClosedCover

/-- `C` contains no interval of positive length. (Each such interval contains an open one.) -/
def NoInterval (C : Set ℝ) : Prop := ∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ C

/-- The set `C + t` of all `c + t` with `c ∈ C`. -/
def translate (C : Set ℝ) (t : ℝ) : Set ℝ := {x | ∃ c ∈ C, x = c + t}

/-- The mirror image `q - C`. -/
def mirror (q : ℝ) (C : Set ℝ) : Set ℝ := {t | ∃ c ∈ C, t = q - c}

/-- Step 1. The number `q` lies in `C + t` exactly if `t` lies in `q - C`. -/
lemma mem_translate_iff (C : Set ℝ) (q t : ℝ) : q ∈ translate C t ↔ t ∈ mirror q C :=
  ⟨fun ⟨c, hc, e⟩ => ⟨c, hc, by linarith⟩, fun ⟨c, hc, e⟩ => ⟨c, hc, by linarith⟩⟩

lemma mem_mirror_iff (C : Set ℝ) (q t : ℝ) : t ∈ mirror q C ↔ q - t ∈ C :=
  ⟨fun ⟨c, hc, e⟩ => by rw [e, sub_sub_cancel]; exact hc, fun h => ⟨q - t, h, by ring⟩⟩

/-- Step 1. The mirror image of a closed set is closed. -/
lemma mirror_closed {C : Set ℝ} (hC : IsClosed C) (q : ℝ) : IsClosed (mirror q C) := by
  have : mirror q C = (fun t => q - t) ⁻¹' C := ext fun t => mem_mirror_iff C q t
  rw [this]
  exact hC.preimage (continuous_const.sub continuous_id)

/-- Step 1. The mirror image of a set without an interval has none. -/
lemma mirror_noInterval {C : Set ℝ} (hC : NoInterval C) (q : ℝ) : NoInterval (mirror q C) := by
  intro a b hab sub
  refine hC (q - b) (q - a) (by linarith) fun x hx => ?_
  have := (mem_mirror_iff C q (q - x)).mp (sub ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  rwa [sub_sub_cancel] at this

/-- Steps 1 and 2, the use of Baire's theorem: countably many closed sets without an interval do not
cover `(-ε, ε)`. -/
lemma not_cover {ι : Type*} [Countable ι] {D : ι → Set ℝ} (hc : ∀ i, IsClosed (D i))
    (hn : ∀ i, NoInterval (D i)) {ε : ℝ} (hε : 0 < ε) : ∃ t, |t| < ε ∧ ∀ i, t ∉ D i := by
  by_contra! H
  obtain ⟨i, V, hV, ⟨x, hx⟩, -, hVD⟩ := baire_closed (U := Ioo (-ε) ε) isOpen_Ioo
    ⟨0, by linarith, hε⟩ hc fun t ht => mem_iUnion.mpr (H t (abs_lt.mpr ht))
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hV x hx
  rw [Real.ball_eq_Ioo] at hb
  exact hn i _ _ (by linarith) (hb.trans hVD)

/-- Step 1, part (a). -/
theorem partA {C : Set ℝ} (hc : IsClosed C) (hn : NoInterval C) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, |t| < ε ∧ ∀ q : ℚ, (q : ℝ) ∉ translate C t := by
  obtain ⟨t, ht, H⟩ := not_cover (D := fun q : ℚ => mirror q C) (fun q => mirror_closed hc q)
    (fun q => mirror_noInterval hn q) hε
  exact ⟨t, ht, fun q h => H q ((mem_translate_iff C q t).mp h)⟩

/-- Step 2, part (b). -/
theorem partB {C : ℕ → Set ℝ} (hc : ∀ n, IsClosed (C n)) (hn : ∀ n, NoInterval (C n)) {ε : ℝ}
    (hε : 0 < ε) : ∃ t, |t| < ε ∧ ∀ n, ∀ q : ℚ, (q : ℝ) ∉ translate (C n) t := by
  obtain ⟨t, ht, H⟩ := not_cover (D := fun p : ℚ × ℕ => mirror p.1 (C p.2))
    (fun p => mirror_closed (hc p.2) p.1) (fun p => mirror_noInterval (hn p.2) p.1) hε
  exact ⟨t, ht, fun n q h => H (q, n) ((mem_translate_iff _ q t).mp h)⟩

/-- Step 3. The set of `0` and all irrational numbers. -/
def example_ : Set ℝ := {x | x = 0 ∨ Irrational x}

lemma example_noInterval : NoInterval example_ := by
  intro a b hab sub
  -- the interval contains a rational number other than `0`
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
  obtain ⟨r, h3, h4⟩ := exists_rat_btwn h2
  have key (s : ℚ) (hs : (s : ℝ) ∈ Ioo a b) : (s : ℝ) = 0 :=
    (sub hs).resolve_right fun h => h ⟨s, rfl⟩
  have e1 := key q ⟨h1, h2⟩
  have e2 := key r ⟨h1.trans h3, h4⟩
  linarith

lemma example_meets (t : ℝ) : ∃ q : ℚ, (q : ℝ) ∈ translate example_ t := by
  by_cases ht : Irrational t
  · exact ⟨0, -t, Or.inr ht.neg, by simp⟩
  · obtain ⟨q, hq⟩ := not_not.mp ht
    exact ⟨q, 0, Or.inl rfl, by rw [hq, zero_add]⟩

/-- `x.top.most.shift.solution`, all three parts: (a) a translation as small as one likes takes a closed
set without an interval off the rational numbers; (b) one translation, again as small as one likes, serves
for countably many such sets; (c) for some set without an interval that is not closed no translation does. -/
theorem shift :
    (∀ C : Set ℝ, IsClosed C → NoInterval C →
      ∀ ε > 0, ∃ t, |t| < ε ∧ ∀ q : ℚ, (q : ℝ) ∉ translate C t) ∧
    (∀ C : ℕ → Set ℝ, (∀ n, IsClosed (C n)) → (∀ n, NoInterval (C n)) →
      ∀ ε > 0, ∃ t, |t| < ε ∧ ∀ n, ∀ q : ℚ, (q : ℝ) ∉ translate (C n) t) ∧
    ∃ C : Set ℝ, NoInterval C ∧ ∀ t, ∃ q : ℚ, (q : ℝ) ∈ translate C t :=
  ⟨fun _ hc hn _ hε => partA hc hn hε, fun _ hc hn _ hε => partB hc hn hε,
    example_, example_noInterval, example_meets⟩

end Arche.Lessons.Next.N4Most.Shift
