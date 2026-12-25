import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace Arche.Developments.HundredBoxes.Claim5

/-!
Certificate for the claim `m5` of
`dev.grp.permutations.average-number-of-cycles.hundred-boxes`, stated in the section "Tables again".

The persons are written `0, 1, 2, ...` in place of `1, 2, 3, ...`. So when the person `m` comes in,
the `m` persons `0, ..., m - 1` sit there already, and there are `m + 1` possibilities.
-/

open Equiv Finset

/-- What one sees in the room: who sits directly to the left of whom, and which persons sit together
at each table. Somebody who has not come in yet has no neighbour, and there `left` is the
identity. -/
structure Room where
  /-- `left x` is the person directly to the left of `x`, and `x` itself if `x` sits alone. -/
  left : ℕ → ℕ
  /-- The tables, each as the set of the persons who sit there. -/
  tables : Finset (Finset ℕ)

/-- Nobody has come in yet. -/
def Room.empty : Room := ⟨id, ∅⟩

/-- The person `m` begins a new table, and is then the own neighbour. -/
def Room.newTable (R : Room) (m : ℕ) : Room := ⟨Function.update R.left m m, insert {m} R.tables⟩

/-- The person `m` sits down directly to the left of `j`: now `m` is to the left of `j`, and to the
left of `m` is the person who was to the left of `j`. The table of `j` gets the person `m`, and the
other tables stay as they are. -/
def Room.sitLeftOf (R : Room) (m j : ℕ) : Room :=
  ⟨Function.update (Function.update R.left m (R.left j)) j m,
    R.tables.image fun T => if j ∈ T then insert m T else T⟩

/-- The choices of `n` persons: the person `m` chooses a new table (`none`) or one of the `m`
persons who are there already. -/
abbrev Choices (n : ℕ) : Type := (m : Fin n) → Option (Fin m)

/-- The room after `n` persons have sat down, one after another, with the choices `c`. -/
def seat : (n : ℕ) → Choices n → Room
  | 0, _ => Room.empty
  | n + 1, c =>
    match c (Fin.last n) with
    | none => (seat n fun m => c m.castSucc).newTable n
    | some j => (seat n fun m => c m.castSucc).sitLeftOf n j

/-- The cycle of `s` through `x`: all points that lie on one cycle with `x`. For a fixed point it
is `{x}`. -/
def cyc {X : Type*} [Fintype X] [DecidableEq X] (s : Perm X) (x : X) : Finset X :=
  {y | s.SameCycle x y}

/-- The set of all cycles of `s`, each as the set of its points, fixed points included. -/
def cycles {X : Type*} [Fintype X] [DecidableEq X] (s : Perm X) : Finset (Finset X) :=
  univ.image (cyc s)

/-- The room after the choices `c`, written as a permutation of all numbers. -/
def perm : (n : ℕ) → Choices n → Perm ℕ
  | 0, _ => 1
  | n + 1, c =>
    match c (Fin.last n) with
    | none => perm n fun m => c m.castSucc
    | some j => (perm n fun m => c m.castSucc) * swap (j : ℕ) n

/-- Whoever has not come in yet is fixed. -/
theorem perm_fix (n : ℕ) (c : Choices n) (x : ℕ) (hx : n ≤ x) : perm n c x = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [perm]
    split
    · exact ih _ x (by omega)
    · next j _ =>
      have hj : (j : ℕ) < n := j.2
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by omega) (by omega)]
      exact ih _ x (by omega)

/-- The neighbours are described by this permutation. -/
theorem left_eq (n : ℕ) (c : Choices n) (x : ℕ) : (seat n c).left x = perm n c x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hn := perm_fix n (fun m => c m.castSucc) n le_rfl
    rw [seat, perm]
    split
    · simp only [Room.newTable]
      by_cases hx : x = n
      · rw [hx, hn, Function.update_self]
      · rw [Function.update_of_ne hx, ih]
    · next j _ =>
      have hj : (j : ℕ) < n := j.2
      simp only [Room.sitLeftOf, Perm.mul_apply]
      by_cases hx : x = j
      · rw [hx, Function.update_self, swap_apply_left, hn]
      · rw [Function.update_of_ne hx]
        by_cases hx' : x = n
        · rw [hx', Function.update_self, swap_apply_right, ih]
        · rw [Function.update_of_ne hx', swap_apply_of_ne_of_ne hx hx', ih]

/-- If each step of `s` stays on a cycle of `t`, then each cycle of `s` lies in a cycle of `t`. -/
theorem sameCycle_of_step {X : Type*} (s t : Perm X) (h : ∀ x, t.SameCycle x (s x)) {x y : X}
    (hxy : s.SameCycle x y) : t.SameCycle x y := by
  have nat : ∀ (i : ℕ) (x : X), t.SameCycle x ((s ^ i) x) := by
    intro i
    induction i with
    | zero => exact fun x => Perm.SameCycle.refl _ _
    | succ i ih =>
      intro x
      rw [pow_succ', Perm.mul_apply]
      exact (ih x).trans (h _)
  obtain ⟨k, rfl⟩ := hxy
  cases k with
  | ofNat i => exact nat i x
  | negSucc i =>
    have := nat (i + 1) ((s ^ (Int.negSucc i)) x)
    rw [zpow_negSucc, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this
    rw [zpow_negSucc]
    exact this.symm

/-- The tables: nobody sits at a table before coming in, everybody who has come in sits at a table,
the left neighbour sits at the same table, and those who sit together are on one cycle. -/
theorem tables_inv (n : ℕ) (c : Choices n) :
    (∀ T ∈ (seat n c).tables, T.Nonempty ∧ ∀ x ∈ T, x < n ∧ perm n c x ∈ T ∧
      ∀ y ∈ T, (perm n c).SameCycle x y) ∧
    ∀ x < n, ∃ T ∈ (seat n c).tables, x ∈ T := by
  induction n with
  | zero => exact ⟨fun T hT => absurd hT (notMem_empty T), fun x hx => absurd hx x.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih fun m => c m.castSucc
    have hn := perm_fix n (fun m => c m.castSucc) n le_rfl
    rw [seat, perm]
    split
    · refine ⟨fun T hT => ?_, fun x hx => ?_⟩
      · rcases mem_insert.1 hT with rfl | hT
        · refine ⟨singleton_nonempty n, fun x hx => ?_⟩
          rw [mem_singleton.1 hx, hn]
          exact ⟨by omega, mem_singleton_self n, fun y hy => by
            rw [mem_singleton.1 hy]⟩
        · obtain ⟨h1, h2⟩ := ih1 T hT
          exact ⟨h1, fun x hx => ⟨by have := (h2 x hx).1; omega, (h2 x hx).2⟩⟩
      · by_cases h : x = n
        · exact ⟨{n}, mem_insert_self _ _, mem_singleton.2 h⟩
        · obtain ⟨T, hT, hxT⟩ := ih2 x (by omega)
          exact ⟨T, mem_insert_of_mem hT, hxT⟩
    · next j _ =>
      have hj : (j : ℕ) < n := j.2
      set p := perm n fun m => c m.castSucc with hp
      set q := p * swap (j : ℕ) n with hq
      have qj : q j = n := by rw [hq, Perm.mul_apply, swap_apply_left, hn]
      have qn : q n = p j := by rw [hq, Perm.mul_apply, swap_apply_right]
      have qx : ∀ x : ℕ, x ≠ j → x ≠ n → q x = p x := fun x h1 h2 => by
        rw [hq, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
      have one : ∀ x, q.SameCycle x (q x) := fun x =>
        Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      have jn : q.SameCycle j n := by
        have := one j
        rwa [qj] at this
      have step : ∀ x, q.SameCycle x (p x) := by
        intro x
        by_cases h1 : x = j
        · rw [h1, ← qn]
          exact jn.trans (one n)
        by_cases h2 : x = n
        · rw [h2, hn]
        rw [← qx x h1 h2]
        exact one x
      have old : ∀ {x y}, p.SameCycle x y → q.SameCycle x y := sameCycle_of_step p q step
      refine ⟨fun T hT => ?_, fun x hx => ?_⟩
      · obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
        obtain ⟨h1, h2⟩ := ih1 S hS
        split_ifs with hjS
        · have all : ∀ x ∈ insert n S, q.SameCycle j x := by
            intro x hx
            rcases mem_insert.1 hx with rfl | hx
            · exact jn
            · exact old ((h2 _ hjS).2.2 x hx)
          refine ⟨insert_nonempty _ _, fun x hx => ⟨?_, ?_, fun y hy =>
            (all x hx).symm.trans (all y hy)⟩⟩
          · rcases mem_insert.1 hx with rfl | hx
            · omega
            · have := (h2 x hx).1
              omega
          · by_cases h3 : x = j
            · rw [h3, qj]
              exact mem_insert_self _ _
            · rcases mem_insert.1 hx with rfl | hx
              · rw [qn]
                exact mem_insert_of_mem (h2 _ hjS).2.1
              · rw [qx x h3 (by have := (h2 x hx).1; omega)]
                exact mem_insert_of_mem (h2 x hx).2.1
        · refine ⟨h1, fun x hx => ?_⟩
          have h3 := h2 x hx
          refine ⟨by omega, ?_, fun y hy => old (h3.2.2 y hy)⟩
          rw [qx x (fun e => hjS (e ▸ hx)) (by omega)]
          exact h3.2.1
      · by_cases h : x = n
        · obtain ⟨T, hT, hjT⟩ := ih2 j hj
          refine ⟨_, mem_image_of_mem _ hT, ?_⟩
          rw [ite_eq_left hjT, h]
          exact mem_insert_self _ _
        · obtain ⟨T, hT, hxT⟩ := ih2 x (by omega)
          refine ⟨_, mem_image_of_mem _ hT, ?_⟩
          split_ifs
          · exact mem_insert_of_mem hxT
          · exact hxT

/-- The film runs backwards: the final neighbours determine all choices. -/
theorem perm_injective (n : ℕ) : Function.Injective (perm n) := by
  induction n with
  | zero => exact fun c d _ => funext fun m => m.elim0
  | succ n ih =>
    intro c d h
    have fc := perm_fix n (fun m => c m.castSucc) n le_rfl
    have fd := perm_fix n (fun m => d m.castSucc) n le_rfl
    -- who has the last person to the left?
    have back : ∀ e : Choices (n + 1), ∀ j, e (Fin.last n) = some j → perm (n + 1) e j = n := by
      intro e j hj
      rw [perm, hj]
      change ((perm n fun m => e m.castSucc) * swap (j : ℕ) n) j = n
      rw [Perm.mul_apply, swap_apply_left, perm_fix n _ n le_rfl]
    have alone : ∀ e : Choices (n + 1), e (Fin.last n) = none → perm (n + 1) e n = n := by
      intro e he
      rw [perm, he]
      exact perm_fix n _ n le_rfl
    have last : c (Fin.last n) = d (Fin.last n) := by
      cases hc : c (Fin.last n) with
      | none =>
        cases hd : d (Fin.last n) with
        | none => rfl
        | some j =>
          have h1 := (perm (n + 1) d).injective
            ((back d j hd).trans (h ▸ (alone c hc).symm))
          have hj : (j : ℕ) < n := j.2
          omega
      | some i =>
        have hi : (i : ℕ) < n := i.2
        cases hd : d (Fin.last n) with
        | none =>
          have h1 := (perm (n + 1) c).injective
            ((back c i hc).trans (h ▸ (alone d hd).symm))
          omega
        | some j =>
          have h1 := (perm (n + 1) d).injective ((h ▸ back c i hc).trans (back d j hd).symm)
          rw [Fin.ext h1]
    have rest : perm n (fun m => c m.castSucc) = perm n fun m => d m.castSucc := by
      rw [perm, perm, last] at h
      cases hd : d (Fin.last n) with
      | none =>
        rw [hd] at h
        exact h
      | some j =>
        rw [hd] at h
        exact mul_right_cancel h
    have rest := ih rest
    funext m
    cases m using Fin.lastCases with
    | last => exact last
    | cast m => exact congrFun rest m

/-- Nobody who has come in sits next to somebody who has not. -/
theorem perm_lt (n : ℕ) (c : Choices n) (x : ℕ) (hx : x < n) : perm n c x < n := by
  by_contra h
  have := (perm n c).injective (perm_fix n c _ (not_lt.1 h))
  omega

/-- The permutation of the `n` persons that is made by the choices `c`. -/
noncomputable def made (n : ℕ) (c : Choices n) : Perm (Fin n) :=
  Equiv.ofBijective (fun x => ⟨perm n c x, perm_lt n c x x.2⟩)
    (Finite.injective_iff_bijective.1 fun _ _ h =>
      Fin.ext ((perm n c).injective (congrArg Fin.val h)))

theorem made_apply (n : ℕ) (c : Choices n) (x : Fin n) : (made n c x : ℕ) = perm n c x := rfl

theorem made_injective (n : ℕ) : Function.Injective (made n) := by
  intro c d h
  refine perm_injective n (Equiv.ext fun x => ?_)
  by_cases hx : x < n
  · have := congrArg Fin.val (Equiv.congr_fun h ⟨x, hx⟩)
    exact this
  · rw [perm_fix n c x (not_lt.1 hx), perm_fix n d x (not_lt.1 hx)]

theorem card_choices (n : ℕ) : Fintype.card (Choices n) = n.factorial := by
  rw [Fintype.card_pi, ← Finset.prod_range_add_one_eq_factorial, ← Fin.prod_univ_eq_prod_range]
  simp

theorem made_bijective (n : ℕ) : Function.Bijective (made n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨made_injective n, by rw [card_choices, Fintype.card_perm, Fintype.card_fin]⟩

/-- Two persons are on one cycle of the permutation of the `n` persons exactly when they are on one
cycle of the permutation of all numbers. -/
theorem made_sameCycle (n : ℕ) (c : Choices n) (x y : Fin n) :
    (made n c).SameCycle x y ↔ (perm n c).SameCycle x y := by
  have nat : ∀ i : ℕ, (((made n c) ^ i) x : ℕ) = ((perm n c) ^ i) x := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, made_apply, ih]
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨i, by rw [zpow_natCast, nat]⟩
  · intro h
    -- the set of the persons on the cycle of `x` is closed under `perm n c`
    have key : ∀ k : ℤ, ∀ w : Fin n, ∃ v : Fin n, (v : ℕ) = ((perm n c) ^ k) w ∧
        (made n c).SameCycle w v := by
      intro k
      induction k with
      | zero => exact fun w => ⟨w, rfl, Perm.SameCycle.refl _ _⟩
      | succ k ih =>
        intro w
        obtain ⟨v, hv, h⟩ := ih w
        refine ⟨made n c v, ?_, Perm.sameCycle_apply_right.2 h⟩
        rw [made_apply, hv, add_comm, zpow_add, zpow_one, Perm.mul_apply]
      | pred k ih =>
        intro w
        obtain ⟨v, hv, h⟩ := ih w
        refine ⟨(made n c).symm v, ?_, Perm.sameCycle_symm_apply_right.2 h⟩
        apply (perm n c).injective
        rw [← made_apply, Equiv.apply_symm_apply, hv, ← Perm.mul_apply, ← zpow_one_add]
        congr 2
        ring
    obtain ⟨k, hk⟩ := h
    obtain ⟨v, hv, h⟩ := key k x
    rwa [Fin.ext (hv.trans hk)] at h

/-- The tables are the cycles. -/
theorem tables_eq (n : ℕ) (c : Choices n) :
    (seat n c).tables = (cycles (made n c)).image fun C => C.map Fin.valEmbedding := by
  obtain ⟨h1, h2⟩ := tables_inv n c
  -- the table of `x` is the cycle of `x`
  have key : ∀ T ∈ (seat n c).tables, ∀ x : Fin n, (x : ℕ) ∈ T →
      (cyc (made n c) x).map Fin.valEmbedding = T := by
    intro T hT x hx
    have closed : ∀ i : ℕ, (((made n c) ^ i) x : ℕ) ∈ T := by
      intro i
      induction i with
      | zero => exact hx
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply, made_apply]
        exact ((h1 T hT).2 _ ih).2.1
    ext y
    simp only [cyc, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨y, h, rfl⟩
      obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
      exact closed i
    · intro hy
      exact ⟨⟨y, ((h1 T hT).2 y hy).1⟩, (made_sameCycle n c _ _).2
        (((h1 T hT).2 x hx).2.2 y hy), rfl⟩
  ext T
  simp only [cycles, mem_image, mem_univ, true_and, exists_exists_eq_and]
  constructor
  · intro hT
    obtain ⟨x, hx⟩ := (h1 T hT).1
    exact ⟨⟨x, ((h1 T hT).2 x hx).1⟩, key T hT _ hx⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨T, hT, hx⟩ := h2 x x.2
    rwa [key T hT x hx]

/-- The logarithm of a million, from the logarithm of 2: `2^33 < 10^10` and `10^3 < 2^10`. -/
theorem log_million : 13.7 < Real.log 1000000 ∧ Real.log 1000000 < 13.9 := by
  have e : Real.log 1000000 = 6 * Real.log 10 := by
    rw [show (1000000 : ℝ) = 10 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have h1 : 33 * Real.log 2 < 10 * Real.log 10 := by
    have := Real.log_lt_log (by norm_num) (show (2 : ℝ) ^ 33 < 10 ^ 10 by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    exact_mod_cast this
  have h2 : 3 * Real.log 10 < 10 * Real.log 2 := by
    have := Real.log_lt_log (by norm_num) (show (10 : ℝ) ^ 3 < 2 ^ 10 by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    exact_mod_cast this
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  rw [e]
  constructor <;> linarith

/-- The sum of a million terms, compared with the logarithm. -/
theorem harmonic_million : 14 < harmonic 1000000 ∧ harmonic 1000000 < 15 := by
  obtain ⟨h1, h2⟩ := log_million
  have up := harmonic_le_one_add_log 1000000
  have low : 1 / 2 < Real.eulerMascheroniSeq 1000000 :=
    Real.one_half_lt_eulerMascheroniSeq_six.trans
      (Real.strictMono_eulerMascheroniSeq (by norm_num))
  have e : ((1000000 : ℕ) : ℝ) = 1000000 := by norm_num
  have mono : Real.log 1000000 < Real.log (1000000 + 1) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.eulerMascheroniSeq, e] at low
  rw [e] at up
  generalize Real.log (1000000 + 1) = L at low mono
  generalize Real.log 1000000 = K at h1 h2 up mono
  constructor
  · have : (14 : ℝ) < (harmonic 1000000 : ℝ) := by linarith
    exact_mod_cast this
  · have : (harmonic 1000000 : ℝ) < 15 := by linarith
    exact_mod_cast this

/-- The claim `m5`. -/
theorem certificate :
    -- the number of possibilities of the person `m`, and of all ways to sit down
    (∀ m : ℕ, Fintype.card (Option (Fin m)) = m + 1) ∧
    (∀ n : ℕ, Fintype.card (Choices n) = n.factorial ∧
      Fintype.card (Perm (Fin n)) = n.factorial ∧
      -- each permutation is made in exactly one way, if each person is sent to the left neighbour
      (∀ s : Perm (Fin n), ∃! c : Choices n, ∀ x : Fin n, (seat n c).left x = s x) ∧
      -- and each way to sit down gives a permutation; its cycles are the tables
      ∀ c : Choices n, ∃ s : Perm (Fin n), (∀ x : Fin n, (seat n c).left x = s x) ∧
        (seat n c).tables = (cycles s).image (fun C => C.map Fin.valEmbedding) ∧
        #(seat n c).tables = #(cycles s)) ∧
    -- the sum `1 + 1/2 + ... + 1/n`
    (5 < ∑ k ∈ Icc (1 : ℕ) 100, 1 / (k : ℚ) ∧ ∑ k ∈ Icc (1 : ℕ) 100, 1 / (k : ℚ) < 5.2) ∧
    (14 < ∑ k ∈ Icc (1 : ℕ) 1000000, 1 / (k : ℚ) ∧ ∑ k ∈ Icc (1 : ℕ) 1000000, 1 / (k : ℚ) < 15) := by
  have left_iff : ∀ (n : ℕ) (c : Choices n) (s : Perm (Fin n)),
      (∀ x : Fin n, (seat n c).left x = s x) ↔ made n c = s := by
    intro n c s
    simp only [left_eq, ← made_apply, Fin.val_inj, Equiv.ext_iff]
  refine ⟨fun m => by simp, fun n => ⟨card_choices n, by rw [Fintype.card_perm, Fintype.card_fin],
    fun s => ?_, fun c => ⟨made n c, (left_iff n c _).2 rfl, tables_eq n c, ?_⟩⟩, ?_, ?_⟩
  · simp only [left_iff]
    exact (made_bijective n).existsUnique s
  · rw [tables_eq, card_image_of_injective _ (map_injective _)]
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · have h := harmonic_million
    simp only [harmonic_eq_sum_Icc, ← one_div] at h
    exact h

end Arche.Developments.HundredBoxes.Claim5
