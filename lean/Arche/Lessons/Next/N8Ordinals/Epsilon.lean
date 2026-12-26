import Arche.Lessons.OrdinalSets.NormalForm

open Ordinal Order
open scoped Ordinal
open Arche.Lessons.OrdinalSets.NormalForm (Form value valid normalForm)

namespace Arche.Lessons.Next.N8Ordinals.Epsilon

universe u

/-- The tower `ω, ω ^ ω, …`. -/
noncomputable def tower : ℕ → Ordinal.{u}
  | 0 => ω
  | n + 1 => ω ^ tower n

/-- The least upper bound of the tower. -/
noncomputable def eps : Ordinal.{u} := ⨆ n, tower n

/-- `eps` is the least upper bound of the tower. -/
lemma eps_isLUB : IsLUB (Set.range tower.{u}) eps :=
  ⟨by rintro _ ⟨n, rfl⟩; exact Ordinal.le_iSup tower.{u} n,
    fun _ hc => Ordinal.iSup_le fun n => hc ⟨n, rfl⟩⟩

/-- Step 1. The tower is strictly increasing. -/
lemma climbs (n : ℕ) : tower.{u} n < tower (n + 1) := by
  induction n with
  | zero =>
    calc (ω : Ordinal.{u}) = ω ^ (1 : Ordinal) := (opow_one _).symm
      _ < ω ^ (ω : Ordinal) := (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0
  | succ n ih => exact (opow_lt_opow_iff_right one_lt_omega0).mpr ih

lemma tower_lt (n : ℕ) : tower.{u} n < eps :=
  (climbs n).trans_le (Ordinal.le_iSup tower.{u} (n + 1))

/-- Step 1. Each ordinal below the top is below some member of the tower. -/
lemma below {b : Ordinal.{u}} (hb : b < eps) : ∃ n, b < tower n :=
  Ordinal.lt_iSup_iff.mp hb

/-- Step 1. The top is a limit ordinal. -/
lemma eps_limit : IsSuccLimit eps.{u} := by
  rw [isSuccLimit_iff, isSuccPrelimit_iff_succ_lt]
  refine ⟨fun h => ?_, fun b hb => ?_⟩
  · exact (omega0_pos.trans (tower_lt.{u} 0)).ne' h
  · obtain ⟨n, hn⟩ := below hb
    exact (succ_le_of_lt hn).trans_lt (tower_lt n)

/-- Step 1. The top is its own exponent. -/
lemma fixed : ω ^ eps.{u} = eps := by
  apply le_antisymm
  · rw [opow_le_of_isSuccLimit omega0_ne_zero eps_limit]
    intro b hb
    obtain ⟨n, hn⟩ := below hb
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr hn).le.trans (tower_lt (n + 1)).le
  · refine Ordinal.iSup_le fun n => (climbs n).le.trans ?_
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr (tower_lt n)).le

/-- Step 2. Every solution is at least the top. -/
lemma least {x : Ordinal.{u}} (hx : ω ^ x = x) : eps ≤ x := by
  have big : 1 < x := by
    by_contra h
    rcases (not_lt.mp h).lt_or_eq with h0 | h1
    · rw [show x = 0 by simpa using h0, opow_zero] at hx
      exact one_ne_zero hx
    · rw [h1, opow_one] at hx
      exact one_lt_omega0.ne' hx
  refine Ordinal.iSup_le fun n => ?_
  induction n with
  | zero =>
    calc (ω : Ordinal.{u}) = ω ^ (1 : Ordinal) := (opow_one _).symm
      _ ≤ ω ^ x := (opow_le_opow_iff_right one_lt_omega0).mpr big.le
      _ = x := hx
  | succ n ih =>
    calc tower (n + 1) = ω ^ tower n := rfl
      _ ≤ ω ^ x := (opow_le_opow_iff_right one_lt_omega0).mpr ih
      _ = x := hx

/-- Step 3. `n` copies of a countable ordinal are countable. -/
lemma copies {a : Ordinal.{u}} (ha : (Set.Iio a).Countable) (n : ℕ) :
    (Set.Iio (a * n)).Countable := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ih.union (ha.image (a * n + ·))).mono fun x hx => ?_
    rw [Set.mem_Iio, Nat.cast_succ, mul_add_one] at hx
    rcases lt_or_ge x (a * n) with h | h
    · exact Or.inl h
    · obtain ⟨r, rfl⟩ := exists_add_of_le h
      exact Or.inr ⟨r, (add_lt_add_iff_left _).mp hx, rfl⟩

/-- Step 3. If `b` is countable, so is `ω ^ b`, by induction on `b`. -/
lemma power_countable (b : Ordinal.{u}) (hb : (Set.Iio b).Countable) :
    (Set.Iio (ω ^ b)).Countable := by
  induction b using Ordinal.limitRecOn with
  | zero =>
    refine (Set.countable_singleton (0 : Ordinal.{u})).mono fun x hx => ?_
    rw [Set.mem_Iio, opow_zero] at hx
    simpa using hx
  | add_one b ih =>
    have small := ih (hb.mono (Set.Iio_subset_Iio le_self_add))
    refine (Set.countable_iUnion (copies small)).mono fun x hx => ?_
    rw [Set.mem_Iio, opow_add_one, lt_mul_iff_of_isSuccLimit isSuccLimit_omega0] at hx
    obtain ⟨c, hc, hx⟩ := hx
    obtain ⟨n, rfl⟩ := lt_omega0.mp hc
    exact Set.mem_iUnion.mpr ⟨n, hx⟩
  | limit b lim ih =>
    refine (hb.biUnion fun c hc =>
      ih c hc (hb.mono (Set.Iio_subset_Iio (le_of_lt hc)))).mono fun x hx => ?_
    obtain ⟨c, hc, hx⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).mp hx
    exact Set.mem_biUnion hc hx

/-- Step 3. All members of the tower are countable. -/
lemma tower_countable (n : ℕ) : (Set.Iio (tower.{u} n)).Countable := by
  induction n with
  | zero =>
    refine (Set.countable_range fun n : ℕ => (n : Ordinal.{u})).mono fun x hx => ?_
    obtain ⟨n, rfl⟩ := lt_omega0.mp hx
    exact ⟨n, rfl⟩
  | succ n ih => exact power_countable _ ih

/-- Step 3. Their union is countable. -/
lemma countable : (Set.Iio eps.{u}).Countable :=
  (Set.countable_iUnion tower_countable).mono fun _ hx => Set.mem_iUnion.mpr (below hx)

/-- Step 4. `b ≤ ω ^ b`, by induction. -/
lemma le_power (b : Ordinal.{u}) : b ≤ ω ^ b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    refine le_of_forall_lt fun c hc => (ih c hc).trans_lt ?_
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr hc

/-- Step 4. All exponents in the normal form of `a < eps` are smaller than `a`. -/
lemma exponents {a : Ordinal.{u}} (ha : a < eps) (t : Form.{u}) (ht : valid t)
    (e : value t = a) : ∀ p ∈ t, p.1 < a := by
  cases t with
  | nil => simp
  | cons p t =>
    obtain ⟨b, c⟩ := p
    obtain ⟨hc, others, -⟩ := ht
    have first : ω ^ b ≤ a := by
      rw [← e]
      calc ω ^ b = ω ^ b * (1 : ℕ) := by simp
        _ ≤ ω ^ b * c := mul_le_mul_right (by exact_mod_cast hc) _
        _ ≤ value ((b, c) :: t) := le_self_add
    have le : b ≤ a := (le_power b).trans first
    have ne : b ≠ a := by
      rintro rfl
      exact ha.not_ge (least (first.antisymm (le_power b)))
    have lt := lt_of_le_of_ne le ne
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact lt
    · exact (others p hp).trans lt

/-- Finite expressions in the signs `0`, `+` and `ω`, where `ω` carries an exponent. -/
inductive Signs
  | zero
  | add (s t : Signs)
  | power (s : Signs)

/-- The ordinal that an expression denotes. -/
noncomputable def Signs.denotes : Signs → Ordinal.{u}
  | zero => 0
  | add s t => s.denotes + t.denotes
  | power s => ω ^ s.denotes

/-- If all exponents of a normal form can be written, so can its value. -/
lemma write_form (t : Form.{u}) (h : ∀ p ∈ t, ∃ s : Signs, s.denotes = p.1) :
    ∃ s : Signs, s.denotes = value t := by
  induction t with
  | nil => exact ⟨.zero, rfl⟩
  | cons p t ih =>
    obtain ⟨b, c⟩ := p
    obtain ⟨r, hr⟩ := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨s, hs⟩ := h (b, c) List.mem_cons_self
    have repeated : ∀ n : ℕ, ∃ q : Signs, q.denotes = ω ^ b * n := by
      intro n
      induction n with
      | zero => exact ⟨.zero, by simp [Signs.denotes]⟩
      | succ n ih =>
        obtain ⟨q, hq⟩ := ih
        exact ⟨.add q (.power s), by
          rw [Signs.denotes, Signs.denotes, hq, hs, Nat.cast_succ, mul_add_one]⟩
    obtain ⟨q, hq⟩ := repeated c
    exact ⟨.add q r, by rw [Signs.denotes, hq, hr]; rfl⟩

/-- Write the exponents in the same way, then their exponents, and so on. -/
lemma written (a : Ordinal.{u}) (ha : a < eps) : ∃ s : Signs, s.denotes = a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | h0
    · exact ⟨.zero, rfl⟩
    obtain ⟨t, ⟨-, ht, e⟩, -⟩ := (normalForm a (pos_of_ne_zero h0)).1
    have small := exponents ha t ht e
    obtain ⟨s, hs⟩ := write_form t fun p hp => ih p.1 (small p hp) ((small p hp).trans ha)
    exact ⟨s, hs.trans e⟩

/-- **logic.ordinals.epsilon.proof.** The number `eps` is the least upper bound of the tower
`a₀ = ω`, `aₙ₊₁ = ω ^ aₙ`; parts (a), (b), (c) and the two consequences in the statement. -/
theorem epsilon :
    (tower.{u} 0 = ω ∧ (∀ n, tower.{u} (n + 1) = ω ^ tower n) ∧
      IsLUB (Set.range tower.{u}) eps) ∧
    -- (a)
    IsLeast {x : Ordinal.{u} | ω ^ x = x} eps ∧
    -- (b)
    ((∀ b : Ordinal.{u}, (Set.Iio b).Countable → (Set.Iio (ω ^ b)).Countable) ∧
      (Set.Iio eps.{u}).Countable) ∧
    -- (c)
    (∀ a : Ordinal.{u}, 0 < a → a < eps →
      ∃! t : Form.{u}, (t ≠ [] ∧ valid t ∧ value t = a) ∧ ∀ p ∈ t, p.1 < a) ∧
    -- expressions with the signs `0`, `+` and `ω`
    (∀ a : Ordinal.{u}, a < eps → ∃ s : Signs, s.denotes = a) ∧
    -- the normal form of `eps`
    (∀ t : Form.{u}, (t ≠ [] ∧ valid t ∧ value t = eps) ↔ t = [(eps, 1)]) := by
  refine ⟨⟨rfl, fun _ => rfl, eps_isLUB⟩, ⟨fixed, fun x hx => least hx⟩,
    ⟨power_countable, countable⟩, ?_, written, ?_⟩
  · intro a h0 ha
    obtain ⟨t, ht, unique⟩ := (normalForm a h0).1
    exact ⟨t, ⟨ht, exponents ha t ht.2.1 ht.2.2⟩, fun s hs => unique s hs.1⟩
  · have own : ([(eps, 1)] : Form.{u}) ≠ [] ∧ valid [(eps.{u}, 1)] ∧
        value [(eps.{u}, 1)] = eps := by
      refine ⟨by simp, by simp [valid], ?_⟩
      simp [value, fixed]
    intro t
    constructor
    · intro ht
      exact (normalForm eps (omega0_pos.trans (tower_lt 0))).1.unique ht own
    · rintro rfl
      exact own

end Arche.Lessons.Next.N8Ordinals.Epsilon
