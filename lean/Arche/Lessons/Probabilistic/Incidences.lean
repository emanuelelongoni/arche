import Arche.Lessons.Probabilistic.Crossing
import Arche.Lessons.Probabilistic.StraightLines
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.Incidences

abbrev Point := ℝ × ℝ

/-- A line of the plane. -/
def IsLine (ℓ : Set Point) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p | a * p.1 + b * p.2 = c}

/-- The pairs of a point and a line through it. -/
def inc (P : Finset Point) (L : Finset (Set Point)) : Finset (Point × Set Point) :=
  (P ×ˢ L).filter fun z => z.1 ∈ z.2

variable (P : Finset Point)

/-- The points of `P` on the line of `z` to the right of the point of `z`. -/
def later (z : Point × Set Point) : Finset Point := P.filter fun q => q ∈ z.2 ∧ z.1.1 < q.1

/-- The next point of `P` on the line. -/
def next (z : Point × Set Point) : Point :=
  if h : (later P z).Nonempty then (exists_min_image _ Prod.fst h).choose else 0

/-- The slope and the intercept of the piece from a point to the next one. -/
def slope (z : Point × Set Point) : ℝ := ((next P z).2 - z.1.2) / ((next P z).1 - z.1.1)
def icept (z : Point × Set Point) : ℝ := z.1.2 - slope P z * z.1.1

/-- The edges: a point and a line on which it has a next point. -/
def edges (L : Finset (Set Point)) : Finset (Point × Set Point) :=
  (inc P L).filter fun z => (later P z).Nonempty

variable {P} {L : Finset (Set Point)}

lemma edge_spec {z : Point × Set Point} (hz : z ∈ edges P L) :
    z.1 ∈ P ∧ z.2 ∈ L ∧ z.1 ∈ z.2 ∧ next P z ∈ P ∧ next P z ∈ z.2 ∧ z.1.1 < (next P z).1 ∧
      ∀ q ∈ P, q ∈ z.2 → z.1.1 < q.1 → (next P z).1 ≤ q.1 := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hz
  obtain ⟨h3, h4⟩ := mem_filter.mp h1
  obtain ⟨h5, h6⟩ := mem_product.mp h3
  have spec := (exists_min_image _ Prod.fst h2).choose_spec
  have e : next P z = (exists_min_image _ Prod.fst h2).choose := by simp only [next, h2, dite_true]
  rw [← e] at spec
  obtain ⟨a, b, c⟩ := mem_filter.mp spec.1
  exact ⟨h5, h6, h4, a, b, c, fun q hq hl hlt => spec.2 q (mem_filter.mpr ⟨hq, hl, hlt⟩)⟩

lemma at_left (z : Point × Set Point) : slope P z * z.1.1 + icept P z = z.1.2 := by
  unfold icept; ring

lemma at_right {z : Point × Set Point} (hz : z ∈ edges P L) :
    slope P z * (next P z).1 + icept P z = (next P z).2 := by
  have h := (edge_spec hz).2.2.2.2.2.1
  have : (next P z).1 - z.1.1 ≠ 0 := (sub_pos.mpr h).ne'
  unfold icept slope
  field_simp
  ring

/-- The line of an edge is the graph of its linear function. -/
lemma on_line {z : Point × Set Point} (hL : ∀ ℓ ∈ L, IsLine ℓ) (hz : z ∈ edges P L) (t : Point) :
    t ∈ z.2 ↔ slope P z * t.1 + icept P z = t.2 := by
  obtain ⟨_, h2, h3, _, h5, h6, _⟩ := edge_spec hz
  obtain ⟨a, b, c, hab, e⟩ := hL _ h2
  have el := at_left (P := P) z
  have er := at_right hz
  rw [e] at h3 h5 ⊢
  simp only [Set.mem_ofPred_eq] at h3 h5 ⊢
  set k := slope P z
  set d := icept P z
  have pos := sub_pos.mpr h6
  rw [← el] at h3
  rw [← er] at h5
  have s : a + b * k = 0 := by
    have : (a + b * k) * ((next P z).1 - z.1.1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right pos.ne'
  have hb : b ≠ 0 := by
    rintro rfl
    rcases hab with h | h
    · exact h (by linarith)
    · exact h rfl
  have hc : c = b * d := by linear_combination -h3 + z.1.1 * s
  rw [hc]
  constructor
  · intro h
    exact mul_left_cancel₀ hb (by linear_combination t.1 * s - h)
  · intro h
    linear_combination t.1 * s - b * h

/-- Two pieces cross at `x`. -/
def CrossAt (P : Finset Point) (z w : Point × Set Point) (x : ℝ) : Prop :=
  z.1.1 < x ∧ x < (next P z).1 ∧ w.1.1 < x ∧ x < (next P w).1 ∧
    slope P z * x + icept P z = slope P w * x + icept P w

/-- Pieces of one line with a common inner place are equal. -/
lemma same_piece (inj : Set.InjOn Prod.fst (P : Set Point)) {z w : Point × Set Point}
    (hz : z ∈ edges P L) (hw : w ∈ edges P L) (h : z.2 = w.2) {x : ℝ} (z1 : z.1.1 < x)
    (z2 : x < (next P z).1) (w1 : w.1.1 < x) (w2 : x < (next P w).1) : z = w := by
  obtain ⟨a1, _, a3, _, _, _, a7⟩ := edge_spec hz
  obtain ⟨b1, _, b3, _, _, _, b7⟩ := edge_spec hw
  refine Prod.ext (inj a1 b1 ?_) h
  rcases lt_trichotomy z.1.1 w.1.1 with q | q | q
  · linarith [a7 w.1 b1 (h ▸ b3) q]
  · exact q
  · linarith [b7 z.1 a1 (h ▸ a3) q]

/-- Two different lines have at most one common point. -/
lemma one_point (hL : ∀ ℓ ∈ L, IsLine ℓ) {z w : Point × Set Point}
    (hz : z ∈ edges P L) (hw : w ∈ edges P L) (h : z.2 ≠ w.2) {x y : ℝ}
    (hx : slope P z * x + icept P z = slope P w * x + icept P w)
    (hy : slope P z * y + icept P z = slope P w * y + icept P w) : x = y := by
  by_contra hne
  have k : slope P z = slope P w := by
    have : (slope P z - slope P w) * (x - y) = 0 := by linear_combination hx - hy
    linarith [(mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)]
  have c : icept P z = icept P w := by rw [k] at hx; linarith
  exact h (Set.ext fun t => by rw [on_line hL hz, on_line hL hw, k, c])

/-- Step 1 for points with different first coordinates. -/
lemma bound_inj (inj : Set.InjOn Prod.fst (P : Set Point)) (hL : ∀ ℓ ∈ L, IsLine ℓ)
    (hn : 1 ≤ P.card) :
    ((inc P L).card : ℝ) ≤ 4 * ((L.card : ℝ) * P.card) ^ (2 / 3 : ℝ) + L.card + 4 * P.card := by
  set E := edges P L with hE
  -- a line with `k ≥ 1` points gives `k - 1` edges
  have count : (inc P L).card ≤ E.card + L.card := by
    have : (inc P L \ E).card ≤ L.card := by
      refine card_le_card_of_injOn Prod.snd (fun z hz => ?_) ?_
      · exact (mem_product.mp (mem_filter.mp (mem_sdiff.mp hz).1).1).2
      · intro z hz w hw h
        obtain ⟨z1, z2⟩ := mem_sdiff.mp hz
        obtain ⟨w1, w2⟩ := mem_sdiff.mp hw
        have z3 := mem_filter.mp z1
        have w3 := mem_filter.mp w1
        have zP := (mem_product.mp z3.1).1
        have wP := (mem_product.mp w3.1).1
        refine Prod.ext (inj zP wP ?_) h
        rcases lt_trichotomy z.1.1 w.1.1 with q | q | q
        · exact absurd (mem_filter.mpr ⟨z1, w.1, mem_filter.mpr ⟨wP, h ▸ w3.2, q⟩⟩) z2
        · exact q
        · exact absurd (mem_filter.mpr ⟨w1, z.1, mem_filter.mpr ⟨zP, h ▸ z3.2, q⟩⟩) w2
    have := card_sdiff_add_card_eq_card (show E ⊆ inc P L from filter_subset _ _)
    omega
  obtain ⟨idx, hidx⟩ := Set.countable_iff_exists_injOn.mp L.countable_toSet
  let X := (E ×ˢ E).filter fun x => (∃ t, CrossAt P x.1 x.2 t) ∧ idx x.1.2 < idx x.2.2
  let ends (z : Point × Set Point) : Finset P := univ.filter fun v => v.1 = z.1 ∨ v.1 = next P z
  have two : ∀ z ∈ E, (ends z).card = 2 := by
    intro z hz
    obtain ⟨a1, _, _, a4, _, a6, _⟩ := edge_spec hz
    have : ends z = {⟨z.1, a1⟩, ⟨next P z, a4⟩} := by ext v; simp [ends, Subtype.ext_iff]
    rw [this, card_pair]
    intro h; have h : z.1 = next P z := congrArg Subtype.val h; rw [← h] at a6; exact lt_irrefl _ a6
  have on z (hz : z ∈ E) (v : P) (hv : v ∈ ends z) :
      slope P z * v.1.1 + icept P z = v.1.2 ∧ (v.1.1 = z.1.1 ∨ v.1.1 = (next P z).1) := by
    rcases (mem_filter.mp hv).2 with h | h <;> rw [h]
    · exact ⟨at_left z, Or.inl rfl⟩
    · exact ⟨at_right hz, Or.inr rfl⟩
  -- edges with a common end do not cross
  have four : ∀ x ∈ X, x.1 ∈ E ∧ x.2 ∈ E ∧ Disjoint (ends x.1) (ends x.2) := by
    intro x hx
    obtain ⟨h1, ⟨t, t1, t2, t3, t4, t5⟩, h3⟩ := mem_filter.mp hx
    obtain ⟨hz, hw⟩ := mem_product.mp h1
    refine ⟨hz, hw, disjoint_left.mpr fun v hv hv' => ?_⟩
    have a := on _ hz v hv
    have := one_point hL hz hw (fun h => by rw [h] at h3; exact lt_irrefl _ h3) t5
      (a.1.trans (on _ hw v hv').1.symm)
    rcases a.2 with h | h <;> linarith
  have plane : ∀ (S : Finset P) (F : Finset (Point × Set Point)), F ⊆ E →
      (∀ e ∈ F, ends e ⊆ S) → (∀ x ∈ X, ¬ (x.1 ∈ F ∧ x.2 ∈ F)) → F.card ≤ 3 * S.card := by
    intro S F hF hS hX
    rw [← card_map (Function.Embedding.subtype _) (s := S)]
    have sub : (S.map (Function.Embedding.subtype _) : Finset Point) ⊆ P := by
      intro q hq; obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hq; exact v.2
    refine StraightLines.planar F _ (inj.mono (by exact_mod_cast sub)) Prod.fst (next P)
      (slope P) (icept P) ?_ ?_ (fun e he => (edge_spec (hF he)).2.2.2.2.2.1)
      (fun e _ => at_left e) (fun e he => at_right (hF he)) ?_ ?_
    · intro e he
      exact Finset.mem_map.mpr ⟨⟨e.1, (edge_spec (hF he)).1⟩, hS e he (by simp [ends]), rfl⟩
    · intro e he
      exact Finset.mem_map.mpr ⟨⟨next P e, (edge_spec (hF he)).2.2.2.1⟩,
        hS e he (by simp [ends]), rfl⟩
    · intro e he w hw h1 h2 h3
      exact absurd ((edge_spec (hF he)).2.2.2.2.2.2 w (sub hw)
        ((on_line hL (hF he) w).mpr h3) h1) (not_le.mpr h2)
    · intro e he f hf hne x h1 h2 h3 h4 h5
      have lines : e.2 ≠ f.2 := fun h => hne (same_piece inj (hF he) (hF hf) h h1 h2 h3 h4)
      have := fun h => lines (hidx (edge_spec (hF he)).2.1 (edge_spec (hF hf)).2.1 h)
      rcases lt_or_gt_of_ne this with q | q
      · exact hX (e, f) (mem_filter.mpr ⟨mem_product.mpr ⟨hF he, hF hf⟩,
          ⟨x, h1, h2, h3, h4, h5⟩, q⟩) ⟨he, hf⟩
      · exact hX (f, e) (mem_filter.mpr ⟨mem_product.mpr ⟨hF hf, hF he⟩,
          ⟨x, h3, h4, h1, h2, h5.symm⟩, q⟩) ⟨hf, he⟩
  -- two lines cross at most once
  have pairs : X.card ≤ L.card.choose 2 := by
    rw [← card_powersetCard]
    refine card_le_card_of_injOn (fun x => {x.1.2, x.2.2}) ?_ ?_
    · intro x hx
      obtain ⟨h1, _, h3⟩ := mem_filter.mp hx
      obtain ⟨hz, hw⟩ := mem_product.mp h1
      refine mem_coe.mpr (mem_powersetCard.mpr ⟨?_, card_pair fun h => by
        rw [h] at h3; exact lt_irrefl _ h3⟩)
      exact insert_subset (edge_spec hz).2.1 (singleton_subset_iff.mpr (edge_spec hw).2.1)
    · intro x hx y hy h
      obtain ⟨h1, ⟨t, t1, t2, t3, t4, t5⟩, h3⟩ := mem_filter.mp hx
      obtain ⟨g1, ⟨s, s1, s2, s3, s4, s5⟩, g3⟩ := mem_filter.mp hy
      obtain ⟨hz, hw⟩ := mem_product.mp h1
      obtain ⟨gz, gw⟩ := mem_product.mp g1
      have h : ({x.1.2, x.2.2} : Finset (Set Point)) = {y.1.2, y.2.2} := h
      have lines : x.1.2 = y.1.2 ∧ x.2.2 = y.2.2 := by
        have a : x.1.2 ∈ ({y.1.2, y.2.2} : Finset (Set Point)) := h ▸ mem_insert_self _ _
        have b : x.2.2 ∈ ({y.1.2, y.2.2} : Finset (Set Point)) :=
          h ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at a b
        rcases a with a | a <;> rcases b with b | b
        · rw [a, b] at h3; exact absurd h3 (lt_irrefl _)
        · exact ⟨a, b⟩
        · rw [a, b] at h3; exact absurd h3 (lt_asymm g3)
        · rw [a, b] at h3; exact absurd h3 (lt_irrefl _)
      have ne : x.1.2 ≠ x.2.2 := fun h => by rw [h] at h3; exact lt_irrefl _ h3
      have val {z w} (hz : z ∈ E) (hw : w ∈ E) (h : z.2 = w.2) (u : ℝ) :
          slope P z * u + icept P z = slope P w * u + icept P w :=
        ((on_line hL hw (u, _)).mp (h ▸ (on_line hL hz (u, _)).mpr rfl)).symm
      have ts : t = s := one_point hL hz hw ne t5
        ((val hz gz lines.1 s).trans (s5.trans (val hw gw lines.2 s).symm))
      subst ts
      exact Prod.ext (same_piece inj hz gz lines.1 t1 t2 s1 s2)
        (same_piece inj hw gw lines.2 t3 t4 s3 s4)
  have count' : ((inc P L).card : ℝ) ≤ E.card + L.card := by exact_mod_cast count
  have n0 : (0 : ℝ) < P.card := by exact_mod_cast hn
  have m0 : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
  have r0 : 0 ≤ ((L.card : ℝ) * P.card) ^ (2 / 3 : ℝ) := by positivity
  rcases lt_or_ge E.card (4 * P.card) with h | h
  · have : (E.card : ℝ) < 4 * P.card := by exact_mod_cast h
    linarith
  · have cr := Crossing.strong E ends X two four (Crossing.weak E ends X plane)
      (by simpa using hn) (by simpa using h)
    rw [Fintype.card_coe] at cr
    have half : (X.card : ℝ) ≤ (L.card : ℝ) ^ 2 / 2 := by
      have a : (X.card : ℝ) ≤ (L.card.choose 2 : ℝ) := by exact_mod_cast pairs
      rw [Nat.cast_choose_two] at a
      nlinarith
    have cube : (E.card : ℝ) ^ 3 ≤ (4 * ((L.card : ℝ) * P.card) ^ (2 / 3 : ℝ)) ^ 3 := by
      have e : (((L.card : ℝ) * P.card) ^ (2 / 3 : ℝ)) ^ 3 = ((L.card : ℝ) * P.card) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
        norm_num
      rw [mul_pow, e]
      have := (div_le_iff₀ (by positivity)).mp (cr.trans half)
      nlinarith [sq_nonneg ((L.card : ℝ) * P.card)]
    have := (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).mp cube
    linarith

/-- The shear that makes all first coordinates different. -/
def shear (s : ℝ) (p : Point) : Point := (p.1 + s * p.2, p.2)

lemma shear_injective (s : ℝ) : Function.Injective (shear s) := by
  intro p q h
  have h : (p.1 + s * p.2, p.2) = (q.1 + s * q.2, q.2) := h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (by rw [h2] at h1; linarith) h2

lemma shear_line (s : ℝ) {ℓ : Set Point} (h : IsLine ℓ) : IsLine (shear s '' ℓ) := by
  obtain ⟨a, b, c, hab, rfl⟩ := h
  refine ⟨a, b - a * s, c, ?_, ?_⟩
  · by_cases ha : a = 0
    · right; subst ha; simpa using hab
    · exact Or.inl ha
  · ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩; simp only [shear]; linarith
    · intro h
      exact ⟨(q.1 - s * q.2, q.2), by linarith, by simp [shear]⟩

lemma exists_shear (P : Finset Point) : ∃ s, Set.InjOn (fun p => (shear s p).1) (P : Set Point) := by
  obtain ⟨s, hs⟩ := Set.Infinite.exists_notMem_finset (Set.infinite_univ (α := ℝ))
    ((P ×ˢ P).image fun z => -(z.1.1 - z.2.1) / (z.1.2 - z.2.2))
  refine ⟨s, fun p hp q hq h => ?_⟩
  have h : p.1 + s * p.2 = q.1 + s * q.2 := h
  by_contra hne
  by_cases h2 : p.2 = q.2
  · exact hne (Prod.ext (by rw [h2] at h; linarith) h2)
  · refine hs.2 (mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hp, hq⟩, ?_⟩)
    rw [div_eq_iff (sub_ne_zero.mpr h2)]; linarith

/-- Step 1. The bound. -/
lemma step1 (P : Finset Point) (L : Finset (Set Point)) (hL : ∀ ℓ ∈ L, IsLine ℓ)
    (hn : 1 ≤ P.card) :
    ((inc P L).card : ℝ) ≤ 4 * ((L.card : ℝ) * P.card) ^ (2 / 3 : ℝ) + L.card + 4 * P.card := by
  obtain ⟨s, hs⟩ := exists_shear P
  have iL : Function.Injective (Set.image (shear s)) := (shear_injective s).image_injective
  have cP : (P.image (shear s)).card = P.card := card_image_of_injective _ (shear_injective s)
  have cL : (L.image (Set.image (shear s))).card = L.card := card_image_of_injective _ iL
  have cI : (inc P L).card ≤ (inc (P.image (shear s)) (L.image (Set.image (shear s)))).card := by
    refine card_le_card_of_injOn (fun z => (shear s z.1, shear s '' z.2)) ?_
      fun z _ w _ h => Prod.ext (shear_injective s (congrArg Prod.fst h)) (iL (congrArg Prod.snd h))
    intro z hz
    obtain ⟨h1, h2⟩ := mem_filter.mp hz
    obtain ⟨h3, h4⟩ := mem_product.mp h1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ h3, mem_image_of_mem _ h4⟩,
      Set.mem_image_of_mem _ h2⟩
  have := bound_inj (P := P.image (shear s)) (L := L.image (Set.image (shear s))) (by
    intro p' hp' q' hq' h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_coe.mp hp')
    obtain ⟨q, hq, rfl⟩ := mem_image.mp (mem_coe.mp hq')
    rw [hs (mem_coe.mpr hp) (mem_coe.mpr hq) h]) (by
    intro ℓ hℓ
    obtain ⟨ℓ, h, rfl⟩ := mem_image.mp hℓ
    exact shear_line s (hL ℓ h)) (by rwa [cP])
  rw [cP, cL] at this
  exact le_trans (by exact_mod_cast cI) this

/-- The points of the example. -/
def gridPoints (k : ℕ) : Finset Point :=
  (Icc 1 k ×ˢ Icc 1 (2 * k ^ 2)).image fun z : ℕ × ℕ => ((z.1 : ℝ), (z.2 : ℝ))

/-- The line `y = s x + t`. -/
def steep (z : ℕ × ℕ) : Set Point := {p | p.2 = z.1 * p.1 + z.2}

/-- The lines of the example. -/
def gridLines (k : ℕ) : Finset (Set Point) := (Icc 1 k ×ˢ Icc 1 (k ^ 2)).image steep

lemma steep_injective : Function.Injective steep := by
  intro z w h
  have a : ((0 : ℝ), (z.2 : ℝ)) ∈ steep w := h ▸ by simp [steep]
  have b : ((1 : ℝ), (z.1 + z.2 : ℝ)) ∈ steep w := h ▸ by simp [steep]
  simp only [steep, Set.mem_ofPred_eq, mul_zero, zero_add, mul_one] at a b
  exact Prod.ext (by exact_mod_cast (by linarith : (z.1 : ℝ) = w.1)) (by exact_mod_cast a)

/-- Step 2. The numbers of the example. -/
lemma step2 (k : ℕ) : (∀ ℓ ∈ gridLines k, IsLine ℓ) ∧ (gridLines k).card = k ^ 3 ∧
    (gridPoints k).card = 2 * k ^ 3 ∧ (inc (gridPoints k) (gridLines k)).card = k ^ 4 := by
  have ip : Function.Injective fun z : ℕ × ℕ => ((z.1 : ℝ), (z.2 : ℝ)) := by
    intro z w h
    have h1 : (z.1 : ℝ) = w.1 := congrArg Prod.fst h
    have h2 : (z.2 : ℝ) = w.2 := congrArg Prod.snd h
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ℓ h
    obtain ⟨z, _, rfl⟩ := mem_image.mp h
    refine ⟨-z.1, 1, z.2, Or.inr one_ne_zero, ?_⟩
    ext p; simp only [steep, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · rw [gridLines, card_image_of_injective _ steep_injective, card_product, Nat.card_Icc,
      Nat.card_Icc]; simp; ring
  · rw [gridPoints, card_image_of_injective _ ip, card_product, Nat.card_Icc, Nat.card_Icc]
    simp; ring
  · -- each line has exactly one point for each `x` from `1` to `k`
    have e : inc (gridPoints k) (gridLines k) = (Icc 1 k ×ˢ (Icc 1 k ×ˢ Icc 1 (k ^ 2))).image
        fun u => (((u.1 : ℝ), ((u.2.1 * u.1 + u.2.2 : ℕ) : ℝ)), steep u.2) := by
      ext ⟨p, ℓ⟩
      simp only [inc, gridPoints, gridLines, mem_filter, mem_product, mem_image, mem_Icc,
        Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨x, y, ⟨hx, hy⟩, rfl⟩, ⟨s, t, ⟨hs, ht⟩, rfl⟩⟩, h⟩
        refine ⟨x, s, t, ⟨hx, hs, ht⟩, ?_, rfl⟩
        have h : (y : ℝ) = s * x + t := h
        rw [h]; push_cast; rfl
      · rintro ⟨x, s, t, ⟨hx, hs, ht⟩, rfl, rfl⟩
        have : s * x ≤ k * k := Nat.mul_le_mul hs.2 hx.2
        exact ⟨⟨⟨x, s * x + t, ⟨hx, by omega, by nlinarith [ht.2]⟩, rfl⟩,
          ⟨s, t, ⟨hs, ht⟩, rfl⟩⟩, by simp [steep]⟩
    rw [e, card_image_of_injective, card_product, card_product, Nat.card_Icc, Nat.card_Icc]
    · simp; ring
    · intro u w h
      have h1 : (u.1 : ℝ) = w.1 := congrArg (fun z => z.1.1) h
      exact Prod.ext (by exact_mod_cast h1) (steep_injective (congrArg Prod.snd h))

/-- comb.probabilistic.incidences.proof. The bound, and the numbers of the example. -/
theorem incidences :
    (∀ (P : Finset Point) (L : Finset (Set Point)), (∀ ℓ ∈ L, IsLine ℓ) → 1 ≤ P.card →
      1 ≤ L.card →
      ((inc P L).card : ℝ) ≤ 4 * ((L.card : ℝ) * P.card) ^ (2 / 3 : ℝ) + L.card + 4 * P.card) ∧
    ∀ k : ℕ, 1 ≤ k → (∀ ℓ ∈ gridLines k, IsLine ℓ) ∧ (gridLines k).card = k ^ 3 ∧
      (gridPoints k).card = 2 * k ^ 3 ∧ (inc (gridPoints k) (gridLines k)).card = k ^ 4 :=
  ⟨fun P L hL hn _ => step1 P L hL hn, fun k _ => step2 k⟩

end Arche.Lessons.Probabilistic.Incidences
