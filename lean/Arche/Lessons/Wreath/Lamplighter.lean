import Arche.Lessons.Wreath.Baumslag
import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Set.Finite.List

/-!
The lamplighter group: the restricted wreath product of a group with two elements by the integers.
A state is a pair of a finitely supported function (the lamps) and an integer (the lamplighter).
-/

namespace Arche.Lessons.Wreath.Lamplighter

open Subgroup Restricted Presentation
open scoped commutatorElement

/-- The two states of a lamp. -/
abbrev C2 := Multiplicative (ZMod 2)
abbrev Z := Multiplicative ℤ
/-- The lamplighter group. -/
abbrev L := W C2 Z

/-- The lamp at the integer `x`. -/
def lamp (v : L) (x : ℤ) : ZMod 2 := (v.1.left (.ofAdd x)).toAdd
/-- The position of the lamplighter. -/
def pos (v : L) : ℤ := v.1.right.toAdd

/-- The move to the right. -/
def t : L := inQ (.ofAdd 1)
/-- The switch. -/
noncomputable def a : L := inA (.ofAdd 1)

lemma state_ext {v w : L} (h : ∀ x, lamp v x = lamp w x) (h' : pos v = pos w) : v = w :=
  W_ext h h'

lemma lamp_mul (v w : L) (x : ℤ) : lamp (v * w) x = lamp v x + lamp w (x - pos v) := by
  show lamp v x + (w.1.left (v.1.right⁻¹ * .ofAdd x)).toAdd = _
  rw [mul_comm]; rfl

lemma pos_mul (v w : L) : pos (v * w) = pos v + pos w := rfl
lemma lamp_one (x : ℤ) : lamp 1 x = 0 := rfl
lemma lamp_t (x : ℤ) : lamp t x = 0 := rfl
lemma pos_t : pos t = 1 := rfl
lemma pos_a : pos a = 0 := rfl

lemma lamp_a (x : ℤ) : lamp a x = if x = 0 then 1 else 0 := by
  by_cases h : x = 0
  · subst h; rw [ite_eq_left rfl]; exact congrArg Multiplicative.toAdd (inA_left_one (Q := Z) _)
  · rw [ite_eq_right h]
    exact congrArg Multiplicative.toAdd (inA_left_ne (Q := Z) _ (x := .ofAdd x) h)

lemma t_pow (k : ℤ) : t ^ k = inQ (.ofAdd k) := by
  rw [t, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- `t^k a t^{-k}` is the state with one lit lamp at `k` and the lamplighter at `0`. -/
lemma lit (k : ℤ) : pos (t ^ k * a * (t ^ k)⁻¹) = 0 ∧
    ∀ x, lamp (t ^ k * a * (t ^ k)⁻¹) x = if x = k then 1 else 0 := by
  rw [← zpow_neg, t_pow, t_pow]
  refine ⟨by show k + 0 + -k = 0; ring, fun x => ?_⟩
  rw [lamp_mul, lamp_mul, lamp_a]
  show 0 + (if x - k = 0 then 1 else 0) + 0 = _
  simp [sub_eq_zero]

/-- `a` and `t` generate. -/
lemma generated : closure {a, t} = (⊤ : Subgroup L) := by
  rw [eq_top_iff]
  intro v _
  have ha : a ∈ closure {a, t} := Subgroup.subset_closure (.inl rfl)
  have ht : t ∈ closure {a, t} := Subgroup.subset_closure (.inr rfl)
  refine generate _ (fun c => ?_) (fun q => ?_) v
  · have : ∀ c : C2, c = 1 ∨ c = .ofAdd 1 := by decide
    rcases this c with rfl | rfl
    · rw [map_one]; exact one_mem _
    · exact ha
  · have := zpow_mem ht q.toAdd
    rwa [t_pow] at this

/-! ### The presentation -/

abbrev F := FreeGroup (Unit ⊕ Unit)
abbrev fa : F := .of (.inl ())
abbrev ft : F := .of (.inr ())

/-- The relators `a²` and `[t^k a t^{-k}, a]` for `k ≥ 1`. -/
def rels : Set F := {fa ^ 2} ∪ {r | ∃ k : ℕ, 1 ≤ k ∧ r = ⁅ft ^ k * fa * (ft ^ k)⁻¹, fa⁆}

lemma power (w : FreeGroup Unit) : ∃ k : ℤ, FreeGroup.of () ^ k = w :=
  mem_zpowers_iff.mp (free_mem (K := zpowers (FreeGroup.of ())) (fun _ => mem_zpowers _) w)

/-- `C₂ = ⟨x | x²⟩`. -/
def α : FreeGroup Unit →* C2 := FreeGroup.lift fun _ => .ofAdd 1
/-- `ℤ = ⟨y | ⟩`. -/
def β : FreeGroup Unit →* Z := FreeGroup.lift fun _ => .ofAdd 1

lemma α_pow (k : ℤ) : α (.of () ^ k) = .ofAdd (k : ZMod 2) := by
  rw [map_zpow, α, FreeGroup.lift_apply_of, ← ofAdd_zsmul]; simp
lemma β_pow (k : ℤ) : β (.of () ^ k) = .ofAdd k := by
  rw [map_zpow, β, FreeGroup.lift_apply_of, ← ofAdd_zsmul]; simp

lemma α_ker : α.ker = normalClosure {FreeGroup.of () ^ 2} := by
  apply le_antisymm
  · intro w hw
    obtain ⟨k, rfl⟩ := power w
    have : ((k : ℤ) : ZMod 2) = 0 := (α_pow k).symm.trans hw
    obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp this
    rw [zpow_mul]
    exact zpow_mem (subset_normalClosure (by simp)) m
  · apply normalClosure_le_normal
    rintro _ rfl
    show α _ = 1
    rw [map_pow, α, FreeGroup.lift_apply_of]; rfl

lemma β_ker : β.ker = normalClosure ∅ := by
  rw [normalClosure_empty, eq_bot_iff]
  intro w hw
  obtain ⟨k, rfl⟩ := power w
  have : k = 0 := (β_pow k).symm.trans hw
  rw [this, zpow_zero]; exact one_mem _

/-- The presentation in the proof of Baumslag's theorem gives the stated one: a relator with
a negative exponent is conjugate to the inverse of one with a positive exponent. -/
lemma presented : Function.Surjective (toW α β) ∧ (toW α β).ker = normalClosure rels := by
  have sα : Function.Surjective α := fun c => by
    have : ∀ c : C2, c = .ofAdd ((0 : ℤ) : ZMod 2) ∨ c = .ofAdd ((1 : ℤ) : ZMod 2) := by decide
    rcases this c with rfl | rfl
    · exact ⟨_, α_pow 0⟩
    · exact ⟨_, α_pow 1⟩
  obtain ⟨sur, ker⟩ := presentation α β (bar := fun q => .of () ^ q.toAdd) sα α_ker β_ker
    fun q => β_pow _
  refine ⟨sur, ker.trans (le_antisymm (normalClosure_le_normal ?_) (normalClosure_le_normal ?_))⟩
  · rintro _ ((⟨_, rfl, rfl⟩ | ⟨_, h, rfl⟩) | ⟨q, hq, ⟨⟩, ⟨⟩, rfl⟩)
    · exact subset_normalClosure (.inl (by simp))
    · exact h.elim
    · let mk := QuotientGroup.mk' (normalClosure rels)
      have pos (k : ℕ) (hk : 1 ≤ k) : Commute (mk ft ^ k * mk fa * (mk ft ^ k)⁻¹) (mk fa) := by
        have : mk ⁅ft ^ k * fa * (ft ^ k)⁻¹, fa⁆ = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (.inr ⟨k, hk, rfl⟩))
        rw [map_commutatorElement, map_mul, map_mul, map_inv, map_pow] at this
        exact commutatorElement_eq_one_iff_mul_comm.mp this
      have all (k : ℤ) (hk : k ≠ 0) : Commute (mk ft ^ k * mk fa * (mk ft ^ k)⁻¹) (mk fa) := by
        obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
        · rw [zpow_natCast]; exact pos n (by omega)
        · have := (pos n (by omega)).symm.map (MulAut.conj (mk ft ^ (-(n : ℤ)))).toMonoidHom
          have e : (MulAut.conj (mk ft ^ (-(n : ℤ)))).toMonoidHom
              (mk ft ^ n * mk fa * (mk ft ^ n)⁻¹) = mk fa := by
            show mk ft ^ (-(n : ℤ)) * (mk ft ^ n * mk fa * (mk ft ^ n)⁻¹) *
              (mk ft ^ (-(n : ℤ)))⁻¹ = mk fa
            rw [zpow_neg, zpow_natCast]; group
          rw [e] at this
          exact this
      apply (QuotientGroup.eq_one_iff _).mp
      show mk _ = 1
      rw [com, map_commutatorElement, map_mul, map_mul, map_inv, map_zpow, map_zpow,
        FreeGroup.map.of]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (all q.toAdd fun h => hq (Multiplicative.toAdd.injective h)).eq
  · rintro _ (rfl | ⟨k, hk, rfl⟩)
    · exact subset_normalClosure (.inl (.inl ⟨_, rfl, by simp⟩))
    · refine subset_normalClosure (.inr ⟨.ofAdd (k : ℤ), ?_, (), (), ?_⟩)
      · intro h
        have : (k : ℤ) = 0 := congrArg Multiplicative.toAdd h
        omega
      · simp [com]

lemma toW_a : toW α β fa = a := by
  rw [toW, FreeGroup.lift_apply_of]
  show inA (α (.of ())) = _
  rw [α, FreeGroup.lift_apply_of]; rfl

lemma toW_t : toW α β ft = t := by
  rw [toW, FreeGroup.lift_apply_of]
  show inQ (β (.of ())) = _
  rw [β, FreeGroup.lift_apply_of]; rfl

/-! ### The subgroup of the lamp states -/

/-- The states with the lamplighter at `0`. -/
abbrev B : Subgroup L := (pr : L →* Z).ker

lemma mem_B {v : L} : v ∈ B ↔ pos v = 0 := Iff.rfl

lemma B_comm {v w : L} (hv : v ∈ B) (hw : w ∈ B) : v * w = w * v :=
  state_ext (fun x => by
    rw [lamp_mul, lamp_mul, mem_B.mp hv, mem_B.mp hw, sub_zero, add_comm]) (add_comm _ _)

lemma B_order {v : L} (hv : v ∈ B) (h : v ≠ 1) : orderOf v = 2 := by
  have two : ∀ c : ZMod 2, c + c = 0 := by decide
  refine orderOf_eq_prime (state_ext (fun x => ?_) ?_) h
  · rw [pow_two, lamp_mul, mem_B.mp hv, sub_zero, two]; rfl
  · rw [pow_two, pos_mul, mem_B.mp hv]; rfl

/-- Finitely many elements reach only finitely many lamps. -/
lemma B_not_fg : ¬ B.FG := by
  intro h
  obtain ⟨S, hS, fS⟩ := (fg_iff B).mp h
  let R : Set ℤ := ⋃ v ∈ S, {x | lamp v x ≠ 0}
  have fR : R.Finite := fS.biUnion fun v _ =>
    v.2.preimage (f := Multiplicative.ofAdd) (Multiplicative.ofAdd.injective.injOn)
  let K : Subgroup L :=
    { carrier := {v | pos v = 0 ∧ ∀ x ∉ R, lamp v x = 0}
      one_mem' := ⟨rfl, fun _ _ => rfl⟩
      mul_mem' := fun {v w} hv hw => ⟨by rw [pos_mul, hv.1, hw.1, add_zero], fun x hx => by
        rw [lamp_mul, hv.1, sub_zero, hv.2 x hx, hw.2 x hx, add_zero]⟩
      inv_mem' := fun {v} hv => by
        have p : pos v⁻¹ = 0 := by show -pos v = 0; rw [hv.1, neg_zero]
        refine ⟨p, fun x hx => ?_⟩
        have := lamp_mul v⁻¹ v x
        rwa [inv_mul_cancel, lamp_one, p, sub_zero, hv.2 x hx, add_zero, eq_comm] at this }
  have le : B ≤ K := by
    rw [← hS, closure_le]
    refine fun v hv => ⟨mem_B.mp (hS ▸ Subgroup.subset_closure hv), fun x hx => ?_⟩
    by_contra h
    exact hx (Set.mem_biUnion hv h)
  obtain ⟨k, hk⟩ := fR.exists_notMem
  have := (le (mem_B.mpr (lit k).1)).2 k hk
  rw [(lit k).2, ite_eq_left rfl] at this
  exact absurd this (by decide)

/-! ### Growth -/

/-- The walk to the right that switches the lamps according to a list. -/
noncomputable def walk : List Bool → List L
  | [] => []
  | [b] => if b then [a] else []
  | b :: c :: l => (if b then [a] else []) ++ t :: walk (c :: l)

lemma walk_length : ∀ l : List Bool, (walk l).length ≤ 2 * l.length - 1
  | [] => by simp [walk]
  | [b] => by cases b <;> simp [walk]
  | b :: c :: l => by
    have := walk_length (c :: l)
    cases b <;> simp [walk] at this ⊢ <;> omega

lemma walk_letters : ∀ l : List Bool, ∀ g ∈ walk l, g = a ∨ g = t
  | [] => by simp [walk]
  | [b] => by cases b <;> simp [walk]
  | b :: c :: l => by
    have := walk_letters (c :: l)
    cases b <;> simp only [walk] <;> intro g hg <;> simp at hg <;> grind

/-- The switch at the place where the lamplighter stands. -/
noncomputable def sw (b : Bool) : L := if b then a else 1

lemma lamp_sw (b : Bool) (x : ℤ) : lamp (sw b) x = if x = 0 then (if b then 1 else 0) else 0 := by
  cases b <;> simp [sw, lamp_a, lamp_one]
lemma pos_sw (b : Bool) : pos (sw b) = 0 := by cases b <;> rfl

lemma walk_one (b : Bool) : (walk [b]).prod = sw b := by cases b <;> simp [walk, sw]
lemma walk_step (b c : Bool) (l : List Bool) :
    (walk (b :: c :: l)).prod = sw b * t * (walk (c :: l)).prod := by
  cases b <;> simp [walk, sw, mul_assoc]

lemma lamp_step (b : Bool) (v : L) (x : ℤ) :
    lamp (sw b * t * v) x = lamp (sw b) x + lamp v (x - 1) := by
  rw [lamp_mul, lamp_mul, pos_mul, lamp_t, pos_sw, pos_t]; simp

/-- Lamps on the left of the start stay dark. -/
lemma walk_left : ∀ l : List Bool, ∀ x < 0, lamp (walk l).prod x = 0
  | [], _, _ => rfl
  | [b], x, hx => by rw [walk_one, lamp_sw, ite_eq_right (by omega)]
  | b :: c :: l, x, hx => by
    rw [walk_step, lamp_step, lamp_sw, ite_eq_right (by omega), walk_left _ _ (by omega), add_zero]

/-- Different choices of the lamps give different states. -/
lemma walk_injective : ∀ l l' : List Bool, l.length = l'.length →
    (walk l).prod = (walk l').prod → l = l'
  | [], [], _, _ => rfl
  | [b], [b'], _, h => by
    have := congrArg (lamp · 0) h
    simp only [walk_one, lamp_sw] at this
    revert this; cases b <;> cases b' <;> decide
  | b :: c :: l, b' :: c' :: l', len, h => by
    have e := congrArg (lamp · 0) h
    simp only [walk_step, lamp_step, lamp_sw] at e
    rw [walk_left _ _ (by norm_num), walk_left _ _ (by norm_num)] at e
    have bb : b = b' := by revert e; cases b <;> cases b' <;> decide
    subst bb
    rw [walk_step, walk_step] at h
    rw [walk_injective (c :: l) (c' :: l') (by simpa using len) (mul_left_cancel h)]

/-- The products of at most `m` factors from `{a, t}`. -/
def ball (m : ℕ) : Set L := {g | ∃ l : List L, l.length ≤ m ∧ (∀ x ∈ l, x = a ∨ x = t) ∧ l.prod = g}

lemma ball_finite (m : ℕ) : (ball m).Finite := by
  have fin := List.finite_length_le Bool m
  have := fin.image fun l => (l.map fun b => bif b then a else t).prod
  refine this.subset ?_
  rintro _ ⟨l, hl, h, rfl⟩
  classical
  refine ⟨l.map fun x => decide (x = a), by simpa using hl, ?_⟩
  show ((l.map _).map _).prod = l.prod
  rw [List.map_map]
  congr 1
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id l)
  by_cases e : x = a
  · simp [e]
  · have := (h x hx).resolve_left e
    show (bif decide (x = a) then a else t) = x
    rw [decide_eq_false e]
    exact this.symm

lemma growth (n : ℕ) : 2 ^ n ≤ (ball (2 * n - 1)).ncard := by
  let f (v : List.Vector Bool n) : L := (walk v.1).prod
  have inj : Function.Injective f := fun v w h =>
    Subtype.ext (walk_injective _ _ (v.2.trans w.2.symm) h)
  have sub : Set.range f ⊆ ball (2 * n - 1) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨walk v.1, by have := walk_length v.1; rwa [v.2] at this, walk_letters _, rfl⟩
  calc 2 ^ n = Nat.card (List.Vector Bool n) := by
        rw [Nat.card_eq_fintype_card, card_vector, Fintype.card_bool]
    _ = (Set.range f).ncard := (Set.ncard_range_of_injective inj).symm
    _ ≤ _ := Set.ncard_le_ncard sub (ball_finite _)

lemma ball_mono {m n : ℕ} (h : m ≤ n) : ball m ⊆ ball n :=
  fun _ ⟨l, hl, h', e⟩ => ⟨l, hl.trans h, h', e⟩

/-- grp.wreath.eg-lamplighter. The picture and the generators, the presentation and the absence of a
finite one, the subgroup of the lamp states, and the growth. -/
theorem lamplighter :
    -- the product and the two moves
    ((∀ (v w : L) (x : ℤ), lamp (v * w) x = lamp v x + lamp w (x - pos v)) ∧
      (∀ v w : L, pos (v * w) = pos v + pos w) ∧
      (∀ v : L, pos (v * t) = pos v + 1 ∧ ∀ x, lamp (v * t) x = lamp v x) ∧
      (∀ v : L, pos (v * a) = pos v ∧
        ∀ x, lamp (v * a) x = lamp v x + if x = pos v then 1 else 0) ∧
      closure {a, t} = (⊤ : Subgroup L)) ∧
    -- the presentation
    ((∀ k : ℤ, pos (t ^ k * a * (t ^ k)⁻¹) = 0 ∧
        ∀ x, lamp (t ^ k * a * (t ^ k)⁻¹) x = if x = k then 1 else 0) ∧
      (∀ k l : ℤ, Commute (t ^ k * a * (t ^ k)⁻¹) (t ^ l * a * (t ^ l)⁻¹)) ∧
      (∃ e : PresentedGroup rels ≃* L, e (.of (.inl ())) = a ∧ e (.of (.inr ())) = t) ∧
      ¬ Group.IsFinitelyPresented L) ∧
    -- the lamp states with the lamplighter at 0
    ((∀ v : L, v ∈ B ↔ pos v = 0) ∧ B.Normal ∧ (∀ v ∈ B, ∀ w ∈ B, v * w = w * v) ∧
      (∀ v ∈ B, v ≠ 1 → orderOf v = 2) ∧ Nonempty (L ⧸ B ≃* Multiplicative ℤ) ∧ Group.IsSolvable L ∧
      ¬ B.FG) ∧
    -- the growth
    (∀ n : ℕ, 2 ^ n ≤ (ball (2 * n - 1)).ncard ∧ (ball (3 * n)).Finite ∧
      2 ^ n ≤ (ball (3 * n)).ncard) := by
  have com : ∀ k l : ℤ, Commute (t ^ k * a * (t ^ k)⁻¹) (t ^ l * a * (t ^ l)⁻¹) :=
    fun k l => B_comm (mem_B.mpr (lit k).1) (mem_B.mpr (lit l).1)
  refine ⟨⟨lamp_mul, pos_mul, fun v => ⟨rfl, fun x => ?_⟩, fun v => ⟨?_, fun x => ?_⟩, generated⟩,
    ⟨lit, com, ?_, fun h => ?_⟩,
    ⟨fun v => mem_B, inferInstance, fun v hv w hw => B_comm hv hw, fun v => B_order, ?_, ?_, B_not_fg⟩,
    fun n => ⟨growth n, ball_finite _,
      (growth n).trans (Set.ncard_le_ncard (ball_mono (by omega)) (ball_finite _))⟩⟩
  · rw [lamp_mul, lamp_t, add_zero]
  · rw [pos_mul, pos_a, add_zero]
  · rw [lamp_mul, lamp_a]; simp only [sub_eq_zero]
  · obtain ⟨sur, ker⟩ := presented
    exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ sur), toW_a, toW_t⟩
  · -- the theorem of Baumslag: the integers are infinite
    have := (((Baumslag.baumslag C2 Z).1 inferInstance).mp h).2
    exact not_finite Z
  · exact ⟨QuotientGroup.quotientKerEquivOfSurjective pr fun q => ⟨inQ q, rfl⟩⟩
  · have : Group.IsSolvable B := Group.isSolvable_of_comm fun v w => Subtype.ext (B_comm v.2 w.2)
    exact Group.isSolvable_of_ker_le_range B.subtype (pr : L →* Z) (by rw [range_subtype])

end Arche.Lessons.Wreath.Lamplighter
