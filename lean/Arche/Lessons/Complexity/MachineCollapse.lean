import Arche.Lessons.Complexity.Savitch
import Arche.Lessons.Complexity.MachineDescribe
import Arche.Lessons.Complexity.MachineCall
import Arche.Lessons.Complexity.MachineClock

/-!
# An oracle for which guessing does not help

The oracle `strong` contains the words that describe a machine, a word `x` and a number of marks,
such that the machine accepts `x` within the space of the marks. The universal machine recognises
these words in linear space, so a deterministic machine `V` decides them in polynomial space
(theorem of Savitch). In a nondeterministic computation with this oracle and polynomial time the
answers can be computed by `V`. This gives a machine without oracle in polynomial space, and one
question to the oracle replaces it.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

namespace Collapse

/-! ### A machine that marks `n + 2` cells -/

/-- Go to the right along the input and write a mark in each step. -/
def marker : TM where
  ι := Unit
  Q := Bool
  Γ := Bool
  finι := inferInstance
  finQ := inferInstance
  finΓ := inferInstance
  blank := false
  start := false
  acc := {true}
  rej := ∅
  disj := Set.disjoint_empty _
  tr _ a _ q d g μ := d = .R ∧ g = (fun _ => true) ∧
    q = decide (a = .right) ∧ μ = fun _ => if a = .right then .S else .R
  total _ _ _ _ := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩

lemma sign_right {x : List Bool} {p : ℕ} (hp : p ≤ x.length + 1) :
    sign x p = .right ↔ p = x.length + 1 := by
  cases p with
  | zero => simp [sign]
  | succ p =>
    by_cases h : p < x.length
    · simp [sign, h]; omega
    · simp [sign, h]; omega

/-- The marks in the cells `0, …, j - 1`. -/
def marked (j : ℕ) (z : ℤ) : Bool := decide (0 ≤ z ∧ z < j)

lemma marked_next (j : ℕ) : Function.update (marked j) (j : ℤ) true = marked (j + 1) := by
  funext z
  rw [Function.update_apply]
  unfold marked
  split
  · next h => exact (decide_eq_true (by omega)).symm
  · next h => exact decide_eq_decide.mpr (by push_cast; omega)

lemma marker_way (x : List Bool) : ∀ j ≤ x.length + 1,
    marker.Reach x ⟨false, j, fun _ => marked j, fun _ => j⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    have : marker.init = ⟨false, 0, fun _ => marked 0, fun _ => (0 : ℕ)⟩ := by
      refine Cfg.ext rfl rfl ?_ rfl
      funext _ z
      exact (decide_eq_false (by simp only [Nat.cast_zero]; omega)).symm
    rw [← this]; exact .refl
  | succ j ih =>
    intro hj
    have r : ¬ sign x j = .right := by rw [sign_right (by omega)]; omega
    refine (ih (by omega)).tail ⟨(by rintro (h | h) <;> cases h),
      .R, fun _ => true, fun _ => .R, ⟨rfl, rfl, (decide_eq_false r).symm, ?_⟩, ?_, ?_, ?_⟩
    · funext _; exact (ite_eq_right r).symm
    · simp only [shift]; omega
    · funext _; exact (marked_next j).symm
    · funext _; simp [Dir.int]

lemma marker_marks : marker.Marks fun n => n + 2 := by
  refine ⟨?_, (), true, Bool.noConfusion, fun x => ⟨⟨true, x.length + 1, fun _ => marked
    (x.length + 1 + 1), fun _ => (x.length + 1 : ℕ)⟩, (marker_way x _ le_rfl).tail
      ⟨(by rintro (h | h) <;> cases h), .R, fun _ => true, fun _ => .S,
        ⟨rfl, rfl, (decide_eq_true ((sign_right le_rfl).mpr rfl)).symm, ?_⟩, ?_, ?_, ?_⟩,
      .inl rfl, ?_⟩⟩
  · rintro q - a g _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  · funext _; exact (ite_eq_left ((sign_right le_rfl).mpr rfl)).symm
  · simp [shift]
  · funext _; exact (marked_next _).symm
  · funext _; simp [Dir.int]
  · have : {z : ℤ | marked (x.length + 1 + 1) z = true} =
        ((Finset.Ico (0 : ℤ) (x.length + 2 : ℕ) : Finset ℤ) : Set ℤ) := by
      ext z
      simp only [marked, Set.mem_ofPred_eq, decide_eq_true_eq, Finset.coe_Ico, Set.mem_Ico]
    change {z : ℤ | marked (x.length + 1 + 1) z = true}.ncard = _
    rw [this, Set.ncard_coe_finset, Int.card_Ico]
    simp only; omega

lemma marker_space : marker.InSpace fun n => 1 * (n + 2) := by
  intro x f N hf i
  refine (TM.space_of_bounds hf i 0 (x.length + 2) fun c r => ?_).trans (by simp only; omega)
  have : c.p ≤ x.length + 1 ∧ ∀ i, c.head i = c.p := by
    induction r with
    | refl => exact ⟨by simp [TM.init], fun _ => rfl⟩
    | @tail b _ _ s ih =>
      obtain ⟨-, d, g, μ, ⟨rfl, -, -, rfl⟩, h₁, -, h₃⟩ := s
      obtain ⟨hp, hh⟩ := ih
      rw [h₁, h₃]
      refine ⟨by simp only [shift]; omega, fun i => ?_⟩
      simp only [hh i, shift]
      by_cases r : sign x b.p = .right
      · rw [ite_eq_left r]
        have := (sign_right hp).mp r
        simp only [Dir.int]; omega
      · rw [ite_eq_right r]
        have := mt (sign_right hp).mpr r
        simp only [Dir.int]; omega
  have := this.2 i
  omega

/-! ### The oracle -/

/-- The words `code rs (entries x l)` for which the machine with the description `rs` accepts `x`
in the space that is given by `l` marks; that is, the words that the universal machine accepts. -/
def strong : Set (List Bool) := {w | Univ.U.Accepts w}

/-- The oracle can be decided in polynomial space. -/
theorem strong_space : ∃ (V : TM) (C : ℕ), V.Decides strong ∧
    V.InSpace fun n => C * (n + 2) ^ 2 := by
  refine Savitch.savitch (fun n => n + 2) (fun n => ?_) ⟨marker, 1, marker_marks, marker_space⟩
    strong Univ.U (fun _ => Iff.rfl) Univ.space
  rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity), Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := n + 2)).le

/-! ### Bounds by polynomials -/

/-- `f` is bounded by a power of `n + 2`. -/
def Poly (f : ℕ → ℕ) : Prop := ∃ K, ∀ n, f n ≤ (n + 2) ^ K

lemma Poly.const (c : ℕ) : Poly fun _ => c := ⟨c, fun n =>
  (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left (by omega) c)⟩

lemma Poly.id : Poly fun n => n := ⟨1, fun n => by simp⟩

lemma Poly.mul {f g} (hf : Poly f) (hg : Poly g) : Poly fun n => f n * g n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun n => by rw [pow_add]; exact Nat.mul_le_mul (ha n) (hb n)⟩

lemma Poly.add {f g} (hf : Poly f) (hg : Poly g) : Poly fun n => f n + g n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun n => ?_⟩
  have h₁ : (n + 2) ^ a ≤ (n + 2) ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : (n + 2) ^ b ≤ (n + 2) ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have := ha n
  have := hb n
  rw [pow_succ]
  nlinarith

lemma Poly.pow {f} (hf : Poly f) (k : ℕ) : Poly fun n => f n ^ k := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * k, fun n => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha n) k⟩

/-! ### Bounds for the computations -/

/-- After `m` steps the heads are at most at the distance `m`, and only cells at a smaller distance
are written. -/
lemma near {N : OTM} {A : Set (List Bool)} {x f m} (hf : N.Comp A x f m) :
    (∀ i, |(f m).head i| ≤ m) ∧ ∀ i z, (f m).tape i z ≠ N.blank → |z| < m := by
  induction m with
  | zero =>
    rw [hf.1]
    exact ⟨fun i => by simp [TM.init], fun i z h => absurd rfl h⟩
  | succ m ih =>
    obtain ⟨h₁, h₂⟩ := ih ⟨hf.1, fun i hi => hf.2 i (by omega)⟩
    obtain ⟨-, ⟨-, d, g, μ, -, -, t, h⟩ | ⟨-, e⟩⟩ := hf.2 m (by omega)
    · refine ⟨fun i => ?_, fun i z hz => ?_⟩
      · rw [h]
        have a := abs_le.mp (h₁ i)
        change |(f m).head i + (μ i).int| ≤ _
        rw [abs_le]; push_cast
        generalize μ i = v
        cases v <;> simp only [Dir.int] <;> omega
      · rw [t] at hz
        by_cases e : z = (f m).head i
        · have := h₁ i; rw [← e] at this; push_cast; omega
        · have := h₂ i z (by simpa [Function.update_of_ne e] using hz)
          push_cast; omega
    · rw [e]
      exact ⟨fun i => (h₁ i).trans (by push_cast; omega),
        fun i z hz => (h₂ i z hz).trans (by push_cast; omega)⟩

/-- A word that is asked is not longer than the time. -/
lemma word_le {N : OTM} {A : Set (List Bool)} {x c} {T : ℕ} (h : N.Reach A x c)
    (time : ∀ f m, N.Comp A x f m → m ≤ T) :
    (∀ i, |c.head i| ≤ T) ∧ ∀ y, N.Written (c.tape N.o) y → y.length ≤ T := by
  obtain ⟨f, m, hf, rfl⟩ := h.comp
  have hm := time f m hf
  refine ⟨fun i => ((near hf).1 i).trans (by omega), fun y hy => ?_⟩
  rcases Nat.eq_zero_or_pos y.length with e | e
  · omega
  · have w := hy.1 (y.length - 1) (by omega)
    have := (near hf).2 N.o _ (w ▸ N.bit_blank _)
    rw [abs_lt] at this
    omega

lemma input_le {V : TM} {y e} (h : V.Reach y e) : e.p ≤ y.length + 1 := by
  induction h with
  | refl => simp [TM.init]
  | tail _ s ih =>
    obtain ⟨-, d, _, _, -, k, -⟩ := s
    rw [k]; exact Call.shift_le' y ih d

/-! ### The question -/

open Univ in
/-- The words that the machine with one question writes on the oracle tape. -/
lemma question_eq (rs : List Rule) (K : ℕ) : ∃ D : Clock.Data, ∀ x : List Bool,
    Clock.question D x = Univ.code rs (entries x ((x.length + 2) ^ K - 1)) := by
  let pre := (program rs).flatMap Token.enc ++ (Token.put 0 .left).enc
  let e := fun b => (Token.put 0 (.bit b)).enc
  let mid := (Token.put 0 .right).enc
  let mark := (Token.put 1 (.bit false)).enc ++ (Token.put 2 (.bit false)).enc
  let B := pre.length + (e false).length + (e true).length + mid.length + mark.length
  refine ⟨⟨B, K, ⟨pre, by omega⟩, fun b => ⟨e b, by cases b <;> omega⟩, ⟨mid, by omega⟩,
    ⟨mark, by omega⟩⟩, fun x => ?_⟩
  have marks : ∀ l, (((List.replicate l [((1 : Fin 3), Sign.bit false), (2, .bit false)]).flatten).map
      fun e => Token.put e.1 e.2).flatMap Token.enc = (List.replicate l mark).flatten := by
    intro l
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
        List.map_append, List.flatMap_append, ih]
      simp [mark]
  simp only [Clock.question, Univ.code, entries, List.map_append, List.flatMap_append, marks,
    List.map_cons, List.flatMap_cons, List.map_map, List.flatMap_map,
    List.append_assoc, pre, e, mid, List.cons_append,
    List.nil_append, Function.comp_def]

/-! ### The theorem -/

/-- Step 1 of the proof: `NP` with the oracle `strong` is contained in `P` with this oracle. -/
theorem NP_sub_P : NP strong ⊆ P strong := by
  rintro L ⟨N, C, k, hN, time⟩
  obtain ⟨V, C', hV, space⟩ := strong_space
  -- the machine without oracle that computes the answers
  let W := Call.tiles N V
  obtain ⟨rs, B, desc⟩ := Univ.described W.machine
  -- the bounds
  let T : ℕ → ℕ := fun n => C * (n + 1) ^ k
  let q : ℕ → ℕ := fun n => T n + 1 + C' * (T n + 2) ^ 2
  have hT : Poly T := (Poly.const C).mul ((Poly.id.add (.const 1)).pow k)
  have hq : Poly q := (hT.add (.const 1)).add ((Poly.const C').mul ((hT.add (.const 2)).pow 2))
  obtain ⟨K, hK⟩ : Poly fun n => B * (q n + (n + 2) + q n + 2) + B + 1 :=
    (((Poly.const B).mul (((hq.add (Poly.id.add (.const 2))).add hq).add (.const 2))).add
      (.const B)).add (.const 1)
  -- the only question
  obtain ⟨D, hD⟩ := question_eq rs K
  have : L = {x | Clock.question D x ∈ strong} := by
    ext x
    change x ∈ L ↔ Clock.question D x ∈ strong
    rw [hD x, ← hN x]
    obtain ⟨sound, complete⟩ := desc x ((x.length + 2) ^ K - 1)
    refine ⟨fun h => complete (q x.length + (x.length + 2) + q x.length + 2)
      (Nat.le_sub_one_of_lt (hK x.length)) (W.machine_complete
        (Call.tiles_complete hV (q x.length) ?_ ?_ h)), fun h => ?_⟩
    · intro c hc i
      refine ((word_le hc fun f m => time x f m).1 i).trans ?_
      exact_mod_cast (by simp only [q, T]; omega : C * (x.length + 1) ^ k ≤ q x.length)
    · intro c hc _ y hy e he
      have hl : y.length ≤ T x.length := (word_le hc fun f m => time x f m).2 y hy
      refine ⟨(input_le he).trans (by simp only [q]; omega), fun i => ?_⟩
      have h₁ := TM.head_lt he i fun f m hf => space y f m hf i
      have h₂ : C' * (y.length + 2) ^ 2 ≤ C' * (T x.length + 2) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      refine h₁.le.trans ?_
      exact_mod_cast h₂.trans (by simp only [q]; omega)
    · obtain ⟨u, v, h⟩ := W.machine_sound (sound h)
      exact Call.tiles_sound hV h
  rw [this]
  exact Clock.in_P D strong

/-- With the oracle `strong` guessing does not help. -/
theorem collapse : P strong = NP strong := (P_sub_NP strong).antisymm NP_sub_P

end Collapse
end Arche.Lessons.Complexity.Machine
