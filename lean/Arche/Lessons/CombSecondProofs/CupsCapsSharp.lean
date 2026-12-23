import Arche.Lessons.CombSecondProofs.CupsCaps

open Finset
namespace Arche.Lessons.CombSecondProofs.CupsCapsSharp
open Arche.Lessons.CombSecondProofs.CupsCaps

/-- `X` lies to the left of `Y`, and each line from `X` to `Y` is steeper than all lines through
two points of `X` and through two points of `Y`. -/
def FarAbove (X Y : Finset Plane) : Prop :=
  (∀ a ∈ X, ∀ b ∈ Y, a.1 < b.1) ∧
  ∀ a ∈ X, ∀ b ∈ Y,
    (∀ c ∈ X, ∀ d ∈ X, c.1 < d.1 → slopeOf c d < slopeOf a b) ∧
    (∀ c ∈ Y, ∀ d ∈ Y, c.1 < d.1 → slopeOf c d < slopeOf a b)

/-- The set `Y` shifted by the vector `v`. -/
def shift (Y : Finset Plane) (v : Plane) : Finset Plane := Y.map (addRightEmbedding v)

lemma mem_shift {Y : Finset Plane} {v b : Plane} : b ∈ shift Y v ↔ ∃ c ∈ Y, c + v = b := by
  simp [shift]

lemma slope_shift (c d v : Plane) : slopeOf (c + v) (d + v) = slopeOf c d := by
  simp [slopeOf]

lemma spread_shift {Y : Finset Plane} (h : Spread Y) (v : Plane) : Spread (shift Y v) := by
  intro a ha b hb e
  obtain ⟨c, hc, rfl⟩ := mem_shift.mp ha
  obtain ⟨d, hd, rfl⟩ := mem_shift.mp hb
  rw [h c hc d hd (by simpa using e)]

/-- A chain of a shifted set is a shifted chain. -/
lemma cup_shift {Y : Finset Plane} {v : Plane} {r : ℕ} (h : HasCup (shift Y v) r) : HasCup Y r := by
  obtain ⟨p, hp, m⟩ := h
  have s (a b : Plane) : slopeOf (a - v) (b - v) = slopeOf a b := by simp [slopeOf]
  refine ⟨fun i => p i - v, ⟨fun i hi => by simpa using hp.1 i hi,
    fun i hi => by simpa only [s] using hp.2 i hi⟩, fun i hi => ?_⟩
  obtain ⟨c, hc, e⟩ := mem_shift.mp (m i hi)
  simpa [← e] using hc

lemma cap_shift {Y : Finset Plane} {v : Plane} {r : ℕ} (h : HasCap (shift Y v) r) : HasCap Y r := by
  obtain ⟨p, hp, m⟩ := h
  have s (a b : Plane) : slopeOf (a - v) (b - v) = slopeOf a b := by simp [slopeOf]
  refine ⟨fun i => p i - v, ⟨fun i hi => by simpa using hp.1 i hi,
    fun i hi => by simpa only [s] using hp.2 i hi⟩, fun i hi => ?_⟩
  obtain ⟨c, hc, e⟩ := mem_shift.mp (m i hi)
  simpa [← e] using hc

/-- Sort three different points of a spread set by their first coordinates. -/
lemma general_of_sorted {P : Finset Plane} (hs : Spread P)
    (h : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a.1 < b.1 → b.1 < c.1 → slopeOf a b ≠ slopeOf b c) :
    General P := by
  have key : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a.1 < b.1 → b.1 < c.1 →
      ¬ Collinear ℝ ({a, b, c} : Set Plane) := fun a ha b hb c hc ab bc =>
    (collinear_iff_slope ab bc).not.mpr (h a ha b hb c hc ab bc)
  intro a ha b hb c hc ab ac bc
  have xab : a.1 ≠ b.1 := fun e => ab (hs a ha b hb e)
  have xac : a.1 ≠ c.1 := fun e => ac (hs a ha c hc e)
  have xbc : b.1 ≠ c.1 := fun e => bc (hs b hb c hc e)
  rcases lt_or_gt_of_ne xab with u | u <;> rcases lt_or_gt_of_ne xbc with v | v <;>
    rcases lt_or_gt_of_ne xac with w | w
  · exact key a ha b hb c hc u v
  · linarith
  · rw [Set.pair_comm b c]; exact key a ha c hc b hb w v
  · rw [Set.pair_comm b c, Set.insert_comm]; exact key c hc a ha b hb w u
  · rw [Set.insert_comm]; exact key b hb a ha c hc u w
  · rw [Set.insert_comm, Set.pair_comm a c]; exact key b hb c hc a ha v w
  · linarith
  · rw [show ({a, b, c} : Set Plane) = {c, b, a} by ext; simp; tauto]
    exact key c hc b hb a ha v u

lemma General.slopes {P : Finset Plane} (h : General P) {a b c : Plane} (ha : a ∈ P) (hb : b ∈ P)
    (hc : c ∈ P) (ab : a.1 < b.1) (bc : b.1 < c.1) : slopeOf a b ≠ slopeOf b c :=
  (collinear_iff_slope ab bc).not.mp (h a ha b hb c hc (fun e => ab.ne (by rw [e]))
    (fun e => (ab.trans bc).ne (by rw [e])) (fun e => bc.ne (by rw [e])))

lemma general_shift {Y : Finset Plane} (hs : Spread Y) (h : General Y) (v : Plane) :
    General (shift Y v) := by
  apply general_of_sorted (spread_shift hs v)
  intro a ha b hb c hc ab bc
  obtain ⟨a, ha', rfl⟩ := mem_shift.mp ha
  obtain ⟨b, hb', rfl⟩ := mem_shift.mp hb
  obtain ⟨c, hc', rfl⟩ := mem_shift.mp hc
  rw [slope_shift, slope_shift]
  exact General.slopes h ha' hb' hc' (by simpa using ab) (by simpa using bc)

/-- A finite family of real numbers has an upper bound. -/
lemma bounded {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ∃ M, ∀ i ∈ s, f i < M := by
  obtain ⟨M, hM⟩ := (s.image f).bddAbove
  exact ⟨M+1, fun i hi => by linarith [hM (mem_coe.mpr (mem_image_of_mem f hi))]⟩

/-- Step 2, the shift. First to the right, then upwards. -/
lemma place (X Y : Finset Plane) : ∃ v : Plane, FarAbove X (shift Y v) := by
  obtain ⟨t, ht⟩ := bounded (X ×ˢ Y) fun z => z.1.1 - z.2.1
  obtain ⟨M, hM⟩ := bounded (X ×ˢ X) fun z => slopeOf z.1 z.2
  obtain ⟨N, hN⟩ := bounded (Y ×ˢ Y) fun z => slopeOf z.1 z.2
  -- the height that makes the line from `a` to `b` steep enough
  obtain ⟨h, hh⟩ := bounded (X ×ˢ Y) fun z =>
    max M N * (z.2.1 + t - z.1.1) - (z.2.2 - z.1.2)
  refine ⟨(t, h), fun a ha b hb => ?_, fun a ha b hb => ?_⟩
  · obtain ⟨b, hb', rfl⟩ := mem_shift.mp hb
    have := ht (a, b) (mem_product.mpr ⟨ha, hb'⟩)
    simp only [Prod.fst_add] at this ⊢
    linarith
  · obtain ⟨b, hb', rfl⟩ := mem_shift.mp hb
    have pos := ht (a, b) (mem_product.mpr ⟨ha, hb'⟩)
    have up := hh (a, b) (mem_product.mpr ⟨ha, hb'⟩)
    simp only at pos up
    have steep : max M N < slopeOf a (b + (t, h)) := by
      unfold slopeOf
      rw [lt_div_iff₀ (by simp only [Prod.fst_add]; linarith)]
      simp only [Prod.fst_add, Prod.snd_add]
      linarith
    refine ⟨fun c hc d hd _ => ?_, fun c hc d hd _ => ?_⟩
    · exact (hM (c, d) (mem_product.mpr ⟨hc, hd⟩)).trans ((le_max_left _ _).trans_lt steep)
    · obtain ⟨c, hc', rfl⟩ := mem_shift.mp hc
      obtain ⟨d, hd', rfl⟩ := mem_shift.mp hd
      rw [slope_shift]
      exact (hN (c, d) (mem_product.mpr ⟨hc', hd'⟩)).trans ((le_max_right _ _).trans_lt steep)

variable {X Y : Finset Plane}

lemma spread_union [DecidableEq Plane] (hX : Spread X) (hY : Spread Y) (f : FarAbove X Y) :
    Spread (X ∪ Y) := by
  intro a ha b hb e
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact hX a ha b hb e
  · exact absurd e (f.1 a ha b hb).ne
  · exact absurd e (f.1 b hb a ha).ne'
  · exact hY a ha b hb e

/-- Step 2, no three points of the union are on a line. -/
lemma general_union [DecidableEq Plane] (hX : Spread X) (hY : Spread Y) (gX : General X)
    (gY : General Y) (f : FarAbove X Y) : General (X ∪ Y) := by
  apply general_of_sorted (spread_union hX hY f)
  intro a ha b hb c hc ab bc
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb <;>
    rcases mem_union.mp hc with hc | hc
  · exact General.slopes gX ha hb hc ab bc
  · exact ((f.2 b hb c hc).1 a ha b hb ab).ne
  · linarith [f.1 c hc b hb]
  · exact ((f.2 a ha b hb).2 b hb c hc bc).ne'
  · linarith [f.1 b hb a ha]
  · linarith [f.1 b hb a ha]
  · linarith [f.1 c hc b hb]
  · exact General.slopes gY ha hb hc ab bc

/-- The points of a chain that lie in `X` come before those in `Y`. -/
lemma initial [DecidableEq Plane] (f : FarAbove X Y) {r : ℕ} {p : ℕ → Plane}
    (inc : ∀ i, i + 1 < r → (p i).1 < (p (i+1)).1) (m : ∀ i < r, p i ∈ X ∪ Y) {j : ℕ} (hj : j < r)
    (h : p j ∈ X) : ∀ i ≤ j, p i ∈ X := by
  induction j with
  | zero => intro i hi; rwa [Nat.le_zero.mp hi]
  | succ j ih =>
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · refine ih (by omega) ?_ i (by omega)
      rcases mem_union.mp (m j (by omega)) with x | y
      · exact x
      · linarith [f.1 _ h _ y, inc j hj]
    · exact h

/-- In a chain that begins in `X` and ends in `Y` there is a last point in `X`. -/
lemma crossing [DecidableEq Plane] {r : ℕ} {p : ℕ → Plane} (m : ∀ i < r, p i ∈ X ∪ Y)
    (h0 : p 0 ∈ X) {j : ℕ} (hj : j < r) (h : p j ∉ X) :
    ∃ i < j, p i ∈ X ∧ p (i+1) ∈ Y := by
  induction j with
  | zero => exact absurd h0 h
  | succ j ih =>
    by_cases x : p j ∈ X
    · exact ⟨j, by omega, x, (mem_union.mp (m _ hj)).resolve_left h⟩
    · obtain ⟨i, hi, q⟩ := ih (by omega) x
      exact ⟨i, by omega, q⟩

/-- Step 2, in a cup the first point in `Y` after a point in `X` is the last point. -/
lemma cup_crossing [DecidableEq Plane] (f : FarAbove X Y) {r : ℕ} {p : ℕ → Plane} (hp : IsCup r p)
    (m : ∀ i < r, p i ∈ X ∪ Y) {i : ℕ} (hi : i + 1 < r) (x : p i ∈ X) (y : p (i+1) ∈ Y) :
    i + 2 = r := by
  by_contra ne
  have l := hp.1 (i+1) (by omega)
  have y2 : p (i+2) ∈ Y := (mem_union.mp (m _ (by omega))).resolve_left fun x2 => by
    linarith [f.1 _ x2 _ y]
  exact lt_asymm (hp.2 i (by omega)) ((f.2 _ x _ y).2 _ y _ y2 l)

/-- Step 2, in a cap the last point in `X` before a point in `Y` is the first point. -/
lemma cap_crossing (f : FarAbove X Y) [DecidableEq Plane] {r : ℕ} {p : ℕ → Plane} (hp : IsCap r p)
    (m : ∀ i < r, p i ∈ X ∪ Y) {i : ℕ} (hi : i + 1 < r) (x : p i ∈ X) (y : p (i+1) ∈ Y) :
    i = 0 := by
  by_contra ne
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
  have x0 : p i ∈ X := initial f hp.1 m (by omega) x i (by omega)
  exact lt_asymm (hp.2 i hi) ((f.2 _ x _ y).1 _ x0 _ x (hp.1 i (by omega)))

/-- Step 3, cups of the union. -/
lemma no_cup [DecidableEq Plane] (f : FarAbove X Y) {k : ℕ} (hX : ¬ HasCup X (k+1))
    (hY : ¬ HasCup Y (k+2)) : ¬ HasCup (X ∪ Y) (k+2) := by
  rintro ⟨p, hp, m⟩
  -- not all points but the last one are in `X`
  have out : p k ∉ X := fun x => hX ⟨p, ⟨fun i hi => hp.1 i (by omega),
    fun i hi => hp.2 i (by omega)⟩, fun i hi => initial f hp.1 m (by omega) x i (by omega)⟩
  by_cases h0 : p 0 ∈ X
  · obtain ⟨i, hi, x, y⟩ := crossing m h0 (by omega) out
    have := cup_crossing f hp m (by omega) x y
    omega
  · refine hY ⟨p, hp, fun i hi => (mem_union.mp (m i hi)).resolve_left fun x => ?_⟩
    exact h0 (initial f hp.1 m hi x 0 (by omega))

/-- Step 3, caps of the union. -/
lemma no_cap [DecidableEq Plane] (f : FarAbove X Y) {l : ℕ} (hX : ¬ HasCap X (l+2))
    (hY : ¬ HasCap Y (l+1)) : ¬ HasCap (X ∪ Y) (l+2) := by
  rintro ⟨p, hp, m⟩
  have out : p (l+1) ∉ X := fun x =>
    hX ⟨p, hp, fun i hi => initial f hp.1 m (by omega) x i (by omega)⟩
  -- the points after the first one are not all in `Y`
  by_cases h1 : ∀ i < l+1, p (i+1) ∈ Y
  · exact hY ⟨fun i => p (i+1), ⟨fun i hi => hp.1 (i+1) (by omega),
      fun i hi => hp.2 (i+1) (by omega)⟩, h1⟩
  · push Not at h1
    obtain ⟨j, hj, nj⟩ := h1
    have x := (mem_union.mp (m (j+1) (by omega))).resolve_right nj
    have x1 : p 1 ∈ X := initial f hp.1 m (by omega) x 1 (by omega)
    obtain ⟨i, hi, xi, yi⟩ := crossing m (initial f hp.1 m (by omega) x 0 (by omega))
      (by omega) out
    obtain rfl := cap_crossing f hp m (by omega) xi yi
    linarith [f.1 _ x1 _ yi]

/-- Step 1. One point contains no cup and no cap with two points. -/
lemma single {r : ℕ} (hr : 2 ≤ r) (z : Plane) : ¬ HasCup {z} r ∧ ¬ HasCap {z} r := by
  constructor <;>
  · rintro ⟨p, hp, m⟩
    have l := hp.1 0 (by omega)
    rw [mem_singleton.mp (m 0 (by omega)), mem_singleton.mp (m (0+1) (by omega))] at l
    exact lt_irrefl _ l

lemma single_ok (z : Plane) : Spread {z} ∧ General {z} := by
  constructor
  · intro a ha b hb _
    rw [mem_singleton.mp ha, mem_singleton.mp hb]
  · intro a ha b hb _ _ ab
    exact absurd ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm) ab

/-- Step 3, with `k = a+2` and `l = b+2`, by induction on a bound for `a+b`. -/
lemma build (N : ℕ) : ∀ a b : ℕ, a + b ≤ N → ∃ P : Finset Plane, P.card = (a+b).choose a ∧
    Spread P ∧ General P ∧ ¬ HasCup P (a+2) ∧ ¬ HasCap P (b+2) := by
  classical
  induction N with
  | zero =>
    intro a b h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact ⟨{0}, by simp, (single_ok 0).1, (single_ok 0).2, (single le_rfl 0).1, (single le_rfl 0).2⟩
  | succ N ih =>
    intro a b h
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨{0}, by simp, (single_ok 0).1, (single_ok 0).2, (single (by omega) 0).1,
        (single (by omega) 0).2⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact ⟨{0}, by simp, (single_ok 0).1, (single_ok 0).2, (single (by omega) 0).1,
        (single (by omega) 0).2⟩
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a-1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b-1, by omega⟩
    obtain ⟨X, cX, sX, gX, uX, nX⟩ := ih a (b+1) (by omega)
    obtain ⟨Y, cY, sY, gY, uY, nY⟩ := ih (a+1) b (by omega)
    obtain ⟨v, f⟩ := place X Y
    have dis : Disjoint X (shift Y v) :=
      disjoint_left.mpr fun z hx hy => lt_irrefl _ (f.1 z hx z hy)
    refine ⟨X ∪ shift Y v, ?_, spread_union sX (spread_shift sY v) f,
      general_union sX (spread_shift sY v) gX (general_shift sY gY v) f,
      no_cup f uX fun h => uY (cup_shift h), no_cap f nX fun h => nY (cap_shift h)⟩
    rw [card_union_of_disjoint dis, shift, card_map, cX, cY,
      show a+1+(b+1) = (a+(b+1))+1 by omega, Nat.choose_succ_succ,
      show a+(b+1) = a+1+b by omega]

/-- comb.second-proofs.cups-caps-sharp.proof. The second set is put far above the first. -/
theorem sharp (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ∃ P : Finset Plane, P.card = (k+l-4).choose (k-2) ∧ Spread P ∧ General P ∧
      ¬ HasCup P k ∧ ¬ HasCap P l := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 2 := ⟨k-2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, l = b + 2 := ⟨l-2, by omega⟩
  rw [show a+2+(b+2)-4 = a+b by omega, Nat.add_sub_cancel]
  exact build (a+b) a b le_rfl

end Arche.Lessons.CombSecondProofs.CupsCapsSharp
