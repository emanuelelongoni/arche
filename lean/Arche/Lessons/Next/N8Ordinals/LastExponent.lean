import Arche.Lessons.Next.N8Ordinals.Rounds
import Arche.Lessons.OrdinalSets.NormalForm
import Arche.Lessons.OrdinalSets.ClosedUnderSums
open Ordinal Order
open scoped Ordinal
noncomputable section
namespace Arche.Lessons.Next.N8Ordinals.LastExponent
open Rounds Arche.Lessons.OrdinalSets.NormalForm
universe u

/-- `b` is isolated in the set `A` of ordinals. -/
def Isolated (A : Set Ordinal.{u}) (b : Ordinal.{u}) : Prop :=
  b ∈ A ∧ (b = 0 ∨ ∃ d < b, ∀ x ∈ A, ¬ (d < x ∧ x < b))

/-- The set `X_x`, what is left of the ordinals up to `g` after `x` rounds. -/
abbrev X (g x : Ordinal.{u}) : Set Ordinal.{u} := erase Isolated (Set.Iic g) x

/-! ### The last exponent -/

/-- The exponent of the last term of a normal form (`0` for the empty one). -/
def lastOf : Form.{u} → Ordinal.{u}
  | [] => 0
  | [(e, _)] => e
  | _ :: p :: t => lastOf (p :: t)

/-- The last exponent in the normal form of `b`. -/
def last (b : Ordinal.{u}) : Ordinal.{u} := lastOf (existsForm b).choose

/-- `b = σ + ω^e`, where `σ` is `0` or a sum of powers with exponents at least `e`, that is, a
multiple of `ω^e`. -/
def EndsIn (b e : Ordinal.{u}) : Prop := ∃ s, ω ^ e ∣ s ∧ b = s + ω ^ e

lemma lastOf_le {t : Form.{u}} (ht : valid t) (ne : t ≠ []) : ∃ p ∈ t, p.1 = lastOf t := by
  induction t with
  | nil => exact (ne rfl).elim
  | cons p t ih =>
    cases t with
    | nil => exact ⟨p, by simp, rfl⟩
    | cons q t =>
      obtain ⟨r, hr, e⟩ := ih ht.2.2 (by simp)
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

lemma endsIn_value {t : Form.{u}} (ht : valid t) (ne : t ≠ []) : EndsIn (value t) (lastOf t) := by
  induction t with
  | nil => exact (ne rfl).elim
  | cons p t ih =>
    obtain ⟨e, c⟩ := p
    cases t with
    | nil =>
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' ht.1
      refine ⟨ω ^ e * c, dvd_mul_right _ _, ?_⟩
      simp only [value, lastOf, add_zero, Nat.cast_add, Nat.cast_one, mul_add_one]
    | cons q t =>
      obtain ⟨s, hs, eq⟩ := ih ht.2.2 (by simp)
      obtain ⟨r, hr, er⟩ := lastOf_le ht.2.2 (by simp : q :: t ≠ [])
      have lt : lastOf (q :: t) < e := er ▸ ht.2.1 r hr
      refine ⟨ω ^ e * c + s, (dvd_add_iff ((opow_dvd_opow _ lt.le).mul_right _)).mpr hs, ?_⟩
      change ω ^ e * c + value (q :: t) = _ + ω ^ lastOf (q :: t)
      rw [eq, add_assoc]

lemma endsIn_last {b : Ordinal.{u}} (hb : 0 < b) : EndsIn b (last b) := by
  have h := (existsForm b).choose_spec
  have := endsIn_value h.1 (fun e => hb.ne (by rw [← h.2, e]; rfl))
  rwa [h.2] at this

lemma EndsIn.pos {b e : Ordinal.{u}} (h : EndsIn b e) : 0 < b := by
  obtain ⟨s, _, rfl⟩ := h
  exact (opow_pos e omega0_pos).trans_le le_add_self

/-- The exponent is determined. -/
lemma EndsIn.not_lt {b e d : Ordinal.{u}} (h : EndsIn b e) (h' : EndsIn b d) : ¬ e < d := by
  intro lt
  obtain ⟨s, ⟨s, rfl⟩, rfl⟩ := h
  obtain ⟨r, hr, eq⟩ := h'
  have dv : ω ^ (e + 1) ∣ ω ^ e * s + ω ^ e := by
    rw [eq]
    have k := opow_dvd_opow ω (add_one_le_iff.mpr lt)
    exact (dvd_add_iff (k.trans hr)).mpr k
  obtain ⟨c, hc⟩ := dv
  rw [← mul_add_one, opow_add_one, mul_assoc] at hc
  have hc : s + 1 = ω * c := mul_left_cancel₀ (opow_pos e omega0_pos).ne' hc
  -- a number `s + 1` is not a multiple of `ω`
  obtain ⟨n, hn⟩ := lt_omega0.mp (Ordinal.mod_lt s omega0_ne_zero)
  have hs := Ordinal.div_add_mod s ω
  rw [hn] at hs
  have : ω ∣ ω * (s / ω) + ((n + 1 : ℕ) : Ordinal.{u}) := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hs, hc]
    exact dvd_mul_right _ _
  rw [dvd_add_iff (dvd_mul_right _ _)] at this
  have := Ordinal.le_of_dvd (by exact_mod_cast Nat.succ_ne_zero n) this
  exact (natCast_lt_omega0 _).not_ge this

lemma EndsIn.last_eq {b e : Ordinal.{u}} (h : EndsIn b e) : last b = e :=
  le_antisymm (_root_.not_lt.mp (h.not_lt (endsIn_last h.pos)))
    (_root_.not_lt.mp ((endsIn_last h.pos).not_lt h))

/-- Whichever normal form of `b` one takes, `last b` is the exponent of its last term. -/
lemma last_value {t : Form.{u}} (ht : valid t) (ne : t ≠ []) : last (value t) = lastOf t :=
  (endsIn_value ht ne).last_eq

/-- The last exponent of `s + r` is that of `r`, if `s` has only exponents that are not smaller. -/
lemma EndsIn.add {s r e d : Ordinal.{u}} (hs : ω ^ d ∣ s) (h : EndsIn r e) (ed : e ≤ d) :
    EndsIn (s + r) e := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨s + t, (dvd_add_iff ((opow_dvd_opow _ ed).trans hs)).mpr ht, (add_assoc _ _ _).symm⟩

/-- The last exponent of `s + ω^e` is `e`, whatever `s` is. -/
lemma endsIn_add_opow (s e : Ordinal.{u}) : EndsIn (s + ω ^ e) e := by
  refine ⟨ω ^ e * (s / ω ^ e), dvd_mul_right _ _, ?_⟩
  conv_lhs => rw [← Ordinal.div_add_mod s (ω ^ e), add_assoc,
    add_omega0_opow (Ordinal.mod_lt s (opow_pos e omega0_pos).ne')]

lemma EndsIn.le {b e : Ordinal.{u}} (h : EndsIn b e) : ω ^ e ≤ b := by
  obtain ⟨s, _, rfl⟩ := h
  exact le_add_self

/-- The last exponent is `0` exactly for the ordinals `d + 1`. -/
lemma last_zero {b : Ordinal.{u}} (hb : 0 < b) : last b = 0 ↔ ∃ d, b = d + 1 := by
  constructor
  · intro h
    obtain ⟨s, _, e⟩ := endsIn_last hb
    exact ⟨s, by rwa [h, opow_zero] at e⟩
  · rintro ⟨d, rfl⟩
    exact EndsIn.last_eq ⟨d, by simp, by simp⟩

/-! ### The rounds -/

/-- The claim for `x ≥ 1`. -/
def Claim (g x : Ordinal.{u}) : Prop := X g x = {b | b ≤ g ∧ 0 < b ∧ x ≤ last b}

/-- Step 1: the first round. -/
lemma step_one (g : Ordinal.{u}) : Claim g (0 + 1) := by
  unfold Claim X
  rw [erase_add_one, erase_zero]
  ext b
  constructor
  · rintro ⟨hb, hn⟩
    have b0 : 0 < b := pos_iff_ne_zero.mpr fun h => hn ⟨hb, Or.inl h⟩
    refine ⟨hb, b0, ?_⟩
    rw [zero_add, one_le_iff_ne_zero]
    intro h
    obtain ⟨d, rfl⟩ := (last_zero b0).mp h
    exact hn ⟨hb, Or.inr ⟨d, lt_add_one d, fun x _ h => (lt_add_one_iff.mp h.2).not_gt h.1⟩⟩
  · rintro ⟨hb, b0, h⟩
    rw [zero_add, one_le_iff_ne_zero] at h
    refine ⟨hb, ?_⟩
    rintro ⟨_, h0 | ⟨d, hd, no⟩⟩
    · exact b0.ne' h0
    · have lt : d + 1 < b := (add_one_le_iff.mpr hd).lt_of_ne fun e =>
        h ((last_zero b0).mpr ⟨d, e.symm⟩)
      exact no (d + 1) (lt.le.trans hb) ⟨lt_add_one d, lt⟩

/-- Step 2: one more round. -/
lemma step_succ {g x : Ordinal.{u}} (ih : Claim g x) : Claim g (x + 1) := by
  unfold Claim X at *
  rw [erase_add_one, ih]
  ext b
  constructor
  · rintro ⟨⟨hb, b0, hx⟩, hn⟩
    refine ⟨hb, b0, add_one_le_iff.mpr (hx.lt_of_ne fun e => ?_)⟩
    -- the last exponent is `x`: nothing of `X_x` lies between `s` and `b = s + ω^x`
    obtain ⟨s, hs, eq⟩ := endsIn_last b0
    rw [← e] at hs eq
    refine hn ⟨⟨hb, b0, hx⟩, Or.inr ⟨s, ?_, ?_⟩⟩
    · rw [eq]
      exact lt_add_of_pos_right s (opow_pos x omega0_pos)
    · rintro y ⟨_, y0, hy⟩ ⟨h1, h2⟩
      obtain ⟨r, rfl⟩ := exists_add_of_le h1.le
      have r0 : 0 < r := pos_iff_ne_zero.mpr fun h => by simp [h] at h1
      have rlt : r < ω ^ x := by rwa [eq, add_lt_add_iff_left] at h2
      have small : last r < x := (opow_lt_opow_iff_right one_lt_omega0).mp
        ((endsIn_last r0).le.trans_lt rlt)
      rw [((endsIn_last r0).add hs small.le).last_eq] at hy
      exact small.not_ge hy
  · rintro ⟨hb, b0, hx⟩
    have hx : x < last b := add_one_le_iff.mp hx
    refine ⟨⟨hb, b0, hx.le⟩, ?_⟩
    rintro ⟨_, h0 | ⟨d, hd, no⟩⟩
    · exact b0.ne' h0
    -- the last exponent `e` is larger: `s + r + ω^x` lies between `d` and `b = s + ω^e`
    obtain ⟨s, hs, eq⟩ := endsIn_last b0
    obtain ⟨r, hr, le⟩ : ∃ r < ω ^ last b, d ≤ s + r := by
      rcases le_total d s with h | h
      · exact ⟨0, opow_pos _ omega0_pos, by simpa using h⟩
      · obtain ⟨r, rfl⟩ := exists_add_of_le h
        exact ⟨r, by rwa [eq, add_lt_add_iff_left] at hd, le_rfl⟩
    have sum : r + ω ^ x < ω ^ last b := OrdinalSets.ClosedUnderSums.powers _ _ _ hr
      ((opow_lt_opow_iff_right one_lt_omega0).mpr hx)
    have lt : s + r + ω ^ x < b := by
      conv_rhs => rw [eq]
      rwa [add_assoc, add_lt_add_iff_left]
    refine no (s + r + ω ^ x) ⟨lt.le.trans hb, ?_, ?_⟩
      ⟨le.trans_lt (lt_add_of_pos_right _ (opow_pos x omega0_pos)), lt⟩
    · exact (opow_pos x omega0_pos).trans_le le_add_self
    · exact (endsIn_add_opow (s + r) x).last_eq.ge

/-- Step 3: limit ordinals, and the induction. -/
theorem claim (g x : Ordinal.{u}) (hx : 1 ≤ x) : Claim g x := by
  induction x using limitRecOn with
  | zero => exact (not_lt_of_ge hx zero_lt_one).elim
  | add_one x ih =>
    rcases eq_or_ne x 0 with rfl | h
    · exact step_one g
    · exact step_succ (ih (one_le_iff_ne_zero.mpr h))
  | limit x hl ih =>
    have one : (1 : Ordinal.{u}) < x := by simpa using hl.add_one_lt hl.bot_lt
    unfold Claim X at *
    ext b
    rw [mem_limit hl]
    constructor
    · intro h
      have h1 := (ih 1 one le_rfl).subset (h 1 one)
      refine ⟨h1.1, h1.2.1, not_lt.mp fun lt => ?_⟩
      have next := hl.add_one_lt lt
      have := ((ih _ next (le_add_self)).subset (h _ next)).2.2
      exact (lt_add_one (last b)).not_ge this
    · rintro ⟨hb, b0, h⟩ z hz
      rcases eq_or_ne z 0 with rfl | z0
      · rw [erase_zero]; exact hb
      · exact (ih z hz (one_le_iff_ne_zero.mpr z0)).superset ⟨hb, b0, hz.le.trans h⟩

/-- logic.ordinals.last-exponent.proof. For `x ≥ 1` the set `X_x` consists of the positive ordinals
up to `g` whose last exponent is at least `x`; the last exponent may be read off from any normal
form. The other parts are the example: what the first and the second round erase, and `ω²`. -/
theorem last_exponent (g : Ordinal.{u}) :
    (∀ t : Form.{u}, valid t → t ≠ [] → last (value t) = lastOf t) ∧
    (∀ x ≥ 1, X g x = {b | b ≤ g ∧ 0 < b ∧ x ≤ last b}) ∧
    X g 0 \ X g 1 = {b | b ≤ g ∧ (b = 0 ∨ ∃ d, b = d + 1)} ∧
    X g 1 \ X g 2 = {b | b ≤ g ∧ ∃ d, b = d + ω} ∧
    (∀ n : ℕ, ω * (n + 1 : ℕ) ≤ g → ω * (n + 1 : ℕ) ∈ X g 1 \ X g 2) ∧
    (ω ^ (2 : Ordinal.{u}) ≤ g → ω ^ (2 : Ordinal.{u}) ∈ X g 2) := by
  have c1 : X g 1 = _ := claim g 1 le_rfl
  have c2 : X g 2 = _ := claim g 2 one_le_two
  have second : X g 1 \ X g 2 = {b | b ≤ g ∧ ∃ d, b = d + ω} := by
    rw [c1, c2]
    ext b
    constructor
    · rintro ⟨⟨hb, b0, h⟩, hn⟩
      have e : last b = 1 := le_antisymm (by
        rw [← lt_add_one_iff, one_add_one_eq_two]
        exact not_le.mp fun h => hn ⟨hb, b0, h⟩) h
      obtain ⟨s, _, eq⟩ := endsIn_last b0
      exact ⟨hb, s, by rwa [e, opow_one] at eq⟩
    · rintro ⟨hb, d, rfl⟩
      have h := endsIn_add_opow d 1
      rw [opow_one] at h
      refine ⟨⟨hb, h.pos, h.last_eq.ge⟩, fun k => ?_⟩
      have := k.2.2
      rw [h.last_eq] at this
      exact one_lt_two.not_ge this
  refine ⟨fun t => last_value, claim g, ?_, second, fun n hn => ?_, fun h => ?_⟩
  · rw [c1]
    simp only [X, erase_zero]
    ext b
    constructor
    · rintro ⟨hb, hn⟩
      refine ⟨hb, or_iff_not_imp_left.mpr fun h => ?_⟩
      have b0 := pos_iff_ne_zero.mpr h
      rw [← last_zero b0]
      by_contra k
      exact hn ⟨hb, b0, one_le_iff_ne_zero.mpr k⟩
    · rintro ⟨hb, h⟩
      refine ⟨hb, fun k => ?_⟩
      rcases h with rfl | h
      · exact lt_irrefl _ k.2.1
      · exact one_le_iff_ne_zero.mp k.2.2 ((last_zero k.2.1).mpr h)
  · rw [second]
    exact ⟨hn, ω * n, by rw [Nat.cast_add, Nat.cast_one, mul_add_one]⟩
  · rw [c2]
    have e := endsIn_add_opow 0 (2 : Ordinal.{u})
    rw [zero_add] at e
    exact ⟨h, e.pos, e.last_eq.ge⟩

end Arche.Lessons.Next.N8Ordinals.LastExponent
