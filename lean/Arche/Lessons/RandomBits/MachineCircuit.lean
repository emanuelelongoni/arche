import Arche.Lessons.RandomBits.Shared

/-!
# Fast algorithms give small circuits

The table of the computation of a deterministic machine with several tapes. The entry in the row
`i` and the column `z` consists of the input sign and the symbols in the cells `z` of all tapes and
of the heads that are there at time `i`; the state is kept apart. Each step is a run over the row,
which collects the symbols under the heads, and after it each new entry is a fixed function of the
three entries over it, of the state and of the collected symbols. All these are functions of a
fixed number of bits, so each of them costs a fixed number of gates.
-/

namespace Arche.Lessons.RandomBits.MachineCircuit

open Shared Arche.Lessons.Complexity.Machine Arche.Lessons.LowerBounds.Shannon Relation

/-! ### Step 1: the table -/

section table
variable (M : TM)

attribute [local instance] TM.finι TM.finQ TM.finΓ

instance : Nonempty M.Q := ⟨M.start⟩
instance : Nonempty M.Γ := ⟨M.blank⟩

abbrev Act := M.Q × Dir × (M.ι → M.Γ) × (M.ι → Dir)

open Classical in
/-- What the machine does in a given state with given signs; it does nothing after the end. -/
noncomputable def act (q : M.Q) (g : Sign × (M.ι → M.Γ)) : Act M :=
  if h : q ∉ M.acc ∪ M.rej ∧ ∃ r : Act M, M.tr q g.1 g.2 r.1 r.2.1 r.2.2.1 r.2.2.2 then h.2.choose
  else (q, .S, g.2, fun _ => .S)

/-- The signs under the heads. -/
def seen (x : Word) (c : M.Conf) : Sign × (M.ι → M.Γ) := (sign x c.p, fun i => c.tape i (c.head i))

noncomputable def next (x : Word) (c : M.Conf) : M.Conf :=
  let r := act M c.q (seen M x c)
  ⟨r.1, shift x c.p r.2.1, fun i => Function.update (c.tape i) (c.head i) (r.2.2.1 i),
    fun i => c.head i + (r.2.2.2 i).int⟩

/-- The configuration at time `i`; a machine that has stopped keeps its configuration. -/
noncomputable def run (x : Word) : ℕ → M.Conf
  | 0 => M.init
  | i + 1 => next M x (run x i)

variable {M} {x : Word}

lemma next_step {c : M.Conf} (h : c.q ∉ M.acc ∪ M.rej) : M.Step x c (next M x c) := by
  obtain ⟨q, d, g, μ, t⟩ := M.total c.q h (seen M x c).1 (seen M x c).2
  have ex : c.q ∉ M.acc ∪ M.rej ∧ ∃ r : Act M,
    M.tr c.q (seen M x c).1 (seen M x c).2 r.1 r.2.1 r.2.2.1 r.2.2.2 := ⟨h, (q, d, g, μ), t⟩
  refine ⟨h, _, _, _, ?_, rfl, rfl, rfl⟩
  have e : act M c.q (seen M x c) = ex.2.choose := dite_eq_left ex
  have := ex.2.choose_spec
  rw [← e] at this
  exact this

lemma next_stop {c : M.Conf} (h : c.q ∈ M.acc ∪ M.rej) : next M x c = c := by
  have e : act M c.q (seen M x c) = (c.q, .S, (seen M x c).2, fun _ => .S) :=
    dite_eq_right fun k => k.1 h
  unfold next
  simp only [e]
  refine Cfg.ext rfl rfl (funext fun i => Function.update_eq_self _ _) (funext fun i => ?_)
  simp [Dir.int]

lemma run_reach (i : ℕ) : M.Reach x (run M x i) := by
  induction i with
  | zero => exact .refl
  | succ i ih =>
    by_cases h : (run M x i).q ∈ M.acc ∪ M.rej
    · rw [run, next_stop h]; exact ih
    · exact ih.tail (next_step h)

/-- After the time bound the machine has stopped. -/
lemma run_halt {T : ℕ} (time : ∀ f N, M.Comp x f N → N ≤ T) :
    (run M x T).q ∈ M.acc ∪ M.rej := by
  by_contra h
  have all : ∀ j ≤ T, (run M x j).q ∉ M.acc ∪ M.rej := by
    intro j hj k
    have stay : ∀ l, run M x (j + l) = run M x j := by
      intro l
      induction l with
      | zero => rfl
      | succ l ih => rw [← add_assoc, run, ih, next_stop k]
    have := stay (T - j)
    rw [Nat.add_sub_cancel' hj] at this
    exact h (this ▸ k)
  have := time (run M x) (T + 1) ⟨rfl, fun i hi => next_step (all i (by omega))⟩
  omega

lemma accepts_run (det : M.Det) {T : ℕ} (time : ∀ f N, M.Comp x f N → N ≤ T) :
    M.Accepts x ↔ (run M x T).q ∈ M.acc := by
  refine ⟨?_, fun h => ⟨_, run_reach T, h⟩⟩
  rintro ⟨c, r, h⟩
  rcases ReflTransGen.cases_head (det.path r (run_reach T) (run_halt time)) with e | ⟨b, s, -⟩
  · exact e ▸ h
  · exact absurd (.inl h) s.1

variable (M)

/-- An entry of the table: the sign on the input tape, the symbols, and which heads are here (`none`
stands for the head on the input tape). -/
abbrev Entry := Sign × (M.ι → M.Γ) × (Option M.ι → Bool)

variable {M}

def heads (c : M.Conf) : Option M.ι → ℤ
  | none => c.p
  | some i => c.head i

def entry (x : Word) (c : M.Conf) (z : ℤ) : Entry M :=
  (sign x z.toNat, fun i => c.tape i z, fun j => decide (heads c j = z))

/-- The head on the input tape does not leave the two end marks. -/
def eff : Sign → Dir → Dir
  | .left, .L => .S
  | .right, .R => .S
  | _, d => d

lemma shift_eff {p : ℕ} (hp : p ≤ x.length + 1) (d : Dir) :
    (shift x p d : ℤ) = p + (eff (sign x p) d).int ∧ shift x p d ≤ x.length + 1 := by
  rcases p with _ | p
  · cases d <;> simp [shift, sign, eff, Dir.int]
  · rcases Nat.lt_or_ge p x.length with l | l
    · have e : sign x (p + 1) = .bit x[p] := by simp [sign, l]
      rw [e]
      cases d <;> simp [shift, eff, Dir.int] <;> omega
    · have e : sign x (p + 1) = .right := by simp [sign, l]
      rw [e]
      cases d <;> simp [shift, eff, Dir.int] <;> omega

def moves (a : Sign) (r : Act M) : Option M.ι → Dir
  | none => eff a r.2.1
  | some i => r.2.2.2 i

/-- The fixed function `F`: the new entry from the three old entries, the state and the signs
under the heads. -/
noncomputable def F (v : (M.Q × (Sign × (M.ι → M.Γ))) × Entry M × Entry M × Entry M) : Entry M :=
  let r := act M v.1.1 v.1.2
  (v.2.2.1.1, fun i => if v.2.2.1.2.2 (some i) then r.2.2.1 i else v.2.2.1.2.1 i,
    fun j => match moves v.1.2.1 r j with
      | .R => v.2.1.2.2 j
      | .S => v.2.2.1.2.2 j
      | .L => v.2.2.2.2.2 j)

lemma heads_next {c : M.Conf} (hp : c.p ≤ x.length + 1) (j : Option M.ι) :
    heads (next M x c) j =
      heads c j + (moves (seen M x c).1 (act M c.q (seen M x c)) j).int := by
  cases j with
  | none => exact (shift_eff hp _).1
  | some i => rfl

lemma entry_next {c : M.Conf} (hp : c.p ≤ x.length + 1) (z : ℤ) :
    entry x (next M x c) z =
      F ((c.q, seen M x c), entry x c (z - 1), entry x c z, entry x c (z + 1)) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · change Function.update (c.tape i) (c.head i) _ z = _
    simp only [F, entry, heads, Function.update_apply, decide_eq_true_eq, @eq_comm _ (c.head i) z]
  · simp only [entry, F, heads_next hp]
    cases moves (seen M x c).1 (act M c.q (seen M x c)) j <;> simp only [Dir.int] <;>
      congr 1 <;> rw [eq_iff_iff] <;> omega

/-! The run over the row that collects the signs under the heads. -/

def take (g : Sign × (M.ι → M.Γ)) (e : Entry M) : Sign × (M.ι → M.Γ) :=
  (if e.2.2 none then e.1 else g.1, fun i => if e.2.2 (some i) then e.2.1 i else g.2 i)

/-- What is collected in the columns `-W, …, -W + j - 1`. -/
def collect (x : Word) (c : M.Conf) (W : ℕ) : ℕ → Sign × (M.ι → M.Γ)
  | 0 => (.left, fun _ => M.blank)
  | j + 1 => take (collect x c W j) (entry x c (-W + j))

lemma collect_eq {c : M.Conf} {W : ℕ} (h : ∀ j, |heads c j| ≤ W) :
    collect x c W (2 * W + 1) = seen M x c := by
  have all : ∀ j : ℕ, (heads c none < -W + j → (collect x c W j).1 = sign x c.p) ∧
      ∀ i, heads c (some i) < -W + j → (collect x c W j).2 i = c.tape i (c.head i) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun k => ?_, fun i k => ?_⟩
      · have := abs_le.mp (h none); push_cast at k; omega
      · have := abs_le.mp (h (some i)); push_cast at k; omega
    | succ j ih =>
      refine ⟨fun k => ?_, fun i k => ?_⟩
      · by_cases e : heads c none = -W + j
        · simp only [collect, take, entry, e, decide_true, ite_true]
          rw [← e]; rfl
        · simp only [collect, take, entry, e, decide_false, Bool.false_eq_true, ite_false]
          exact ih.1 (by push_cast at k; omega)
      · by_cases e : heads c (some i) = -W + j
        · simp only [collect, take, entry, e, decide_true, ite_true]
          rw [← e]; rfl
        · simp only [collect, take, entry, e, decide_false, Bool.false_eq_true, ite_false]
          exact ih.2 i (by push_cast at k; omega)
  have := all (2 * W + 1)
  refine Prod.ext (this.1 ?_) (funext fun i => this.2 i ?_)
  · have := abs_le.mp (h none); push_cast; omega
  · have := abs_le.mp (h (some i)); push_cast; omega

/-- In `i` steps no head goes further than `i` cells, and all other cells are blank. -/
lemma inside (i : ℕ) : (run M x i).p ≤ x.length + 1 ∧ (∀ j, |heads (run M x i) j| ≤ i) ∧
    ∀ j (z : ℤ), (i : ℤ) ≤ |z| → (run M x i).tape j z = M.blank := by
  induction i with
  | zero =>
    refine ⟨Nat.zero_le _, fun j => ?_, fun _ _ _ => rfl⟩
    cases j <;> simp [run, heads, TM.init]
  | succ i ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    refine ⟨(shift_eff h₁ _).2, fun j => ?_, fun j z hz => ?_⟩
    · rw [run, heads_next h₁]
      have := abs_le.mp (h₂ j)
      rw [abs_le]
      generalize moves _ _ j = d
      cases d <;> simp only [Dir.int] <;> push_cast <;> omega
    · push_cast at hz
      have : z ≠ (run M x i).head j := by
        rintro rfl
        have := h₂ (some j)
        simp only [heads] at this
        omega
      change Function.update _ _ _ z = _
      rw [Function.update_of_ne this]
      exact h₃ j z (by omega)

/-! ### Steps 2 to 4: the gates -/

section gates
variable (M)

/-- A number of bits that is large enough for all functions that occur. -/
noncomputable def width : ℕ :=
  Nat.card M.Q + Nat.card (Sign × (M.ι → M.Γ)) + 3 * Nat.card (Entry M)

/-- The constant `K`: enough gates for each of these functions. -/
noncomputable def cost : ℕ := (width M + 2) * 2 ^ (width M + 1)

variable {M} {n s : ℕ} {S : Set (Cube n → Bool)}

lemma cards : 1 ≤ Nat.card M.Q ∧ 1 ≤ Nat.card (Sign × (M.ι → M.Γ)) ∧ 1 ≤ Nat.card (Entry M) := by
  have : Nonempty (Sign × (M.ι → M.Γ)) := ⟨.left, fun _ => M.blank⟩
  have : Nonempty (Entry M) := ⟨.left, fun _ => M.blank, fun _ => false⟩
  exact ⟨Nat.card_pos, Nat.card_pos, Nat.card_pos⟩

/-- Each value costs at most `K` gates. -/
lemma value {A : Type} [Finite A] {k : ℕ} (hA : Nat.card A ≤ width M + 2) (hk : 1 ≤ k)
    (hk' : k ≤ width M) {Y : Cube n → A} (h : Avail s S) (hY : Reads S k Y) :
    Avail (s + cost M) (S ∪ Bits Y) :=
  (h.value hk hY).mono (Nat.add_le_add_left (Nat.mul_le_mul hA
    (Nat.pow_le_pow_right (by norm_num) (by omega))) _) subset_rfl

/-- The configuration at time `i` for the input `x_1 … x_n`. -/
noncomputable def at_ (M : TM) (i : ℕ) (x : Cube n) : M.Conf := run M (List.ofFn x) i

/-- The variables and the bits of the row `i`: of the state and of the entries in the columns
`-W, …, W`. -/
noncomputable def Row (M : TM) (n W i : ℕ) : Set (Cube n → Bool) :=
  (Set.range fun (j : Fin n) (x : Cube n) => x j) ∪ Bits (fun x : Cube n => (at_ M i x).q) ∪
    ⋃ z : Fin (2 * W + 1), Bits fun x : Cube n => entry (List.ofFn x) (at_ M i x) (-W + z.val)

lemma row_nonempty (hn : 1 ≤ n) (W i : ℕ) : (Row M n W i).Nonempty :=
  ⟨_, .inl (.inl ⟨⟨0, hn⟩, rfl⟩)⟩

/-- The sign in a cell of the input tape depends on at most one variable. -/
lemma sign_reads (hS : (Set.range fun (j : Fin n) (x : Cube n) => x j) ⊆ S) (hn : 1 ≤ n) (p : ℕ) :
    Reads S 1 fun x : Cube n => sign (List.ofFn x) p := by
  have ne : S.Nonempty := ⟨_, hS ⟨⟨0, hn⟩, rfl⟩⟩
  rcases p with _ | p
  · exact .const ne 1 _
  · by_cases l : p < n
    · have := (Reads.bit (hS ⟨⟨p, l⟩, rfl⟩)).map Sign.bit
      convert this using 2 with x
      simp [sign, l]
    · have := Reads.const ne 1 Sign.right
      convert this using 2 with x
      simp [sign, l]

/-- Every entry of the row `i` is known, also those outside the table, which are constant. -/
lemma entry_reads (hn : 1 ≤ n) {W i : ℕ} (hi : i ≤ W) (hW : n + 1 ≤ W) (z : ℤ) :
    Reads (Row M n W i) (Nat.card (Entry M))
      fun x : Cube n => entry (List.ofFn x) (at_ M i x) z := by
  have : Nonempty (Entry M) := ⟨.left, fun _ => M.blank, fun _ => false⟩
  by_cases hz : -(W : ℤ) ≤ z ∧ z ≤ W
  · refine .of_bits fun f hf => .inr (Set.mem_iUnion.mpr ⟨⟨(z + W).toNat, by omega⟩, ?_⟩)
    have e : -(W : ℤ) + ((z + W).toNat : ℕ) = z := by omega
    simp only [e]
    exact hf
  · have far : (W : ℤ) < |z| := by
      rcases abs_cases z with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
    have key : ∀ x : Cube n, entry (List.ofFn x) (at_ M i x) z =
        ((if 0 ≤ z then .right else .left : Sign), fun _ => M.blank, fun _ => false) := by
      intro x
      obtain ⟨-, h₂, h₃⟩ := inside (M := M) (x := List.ofFn x) i
      refine Prod.ext ?_ (Prod.ext (funext fun j => h₃ j z (by omega)) (funext fun j => ?_))
      · simp only [entry]
        split
        · obtain ⟨p, hp⟩ : ∃ p, z.toNat = p + 1 := ⟨z.toNat - 1, by omega⟩
          rw [hp]
          simp [sign, show n ≤ p by omega]
        · rw [show z.toNat = 0 by omega]; rfl
      · have := h₂ j
        refine decide_eq_false fun e => ?_
        change heads (run M (List.ofFn x) i) j = z at e
        rw [e] at this
        omega
    simp only [key]
    exact .const (row_nonempty hn W i) _ _

/-- Step 2: the first row. -/
lemma first_row (hn : 1 ≤ n) (W : ℕ) :
    Avail (cost M + (2 * W + 1) * cost M) (Row M n W 0) := by
  obtain ⟨c₁, c₂, c₃⟩ := cards (M := M)
  have ne : (Set.range fun (j : Fin n) (x : Cube n) => x j).Nonempty := ⟨_, ⟨0, hn⟩, rfl⟩
  have h := value (M := M) (by unfold width; omega) le_rfl (by unfold width; omega)
    (avail_vars (n := n)) (Reads.const ne 1 M.start)
  have := h.each (K := cost M) (N := 2 * W + 1) (fun z : Fin (2 * W + 1) =>
    Bits fun x : Cube n => entry (List.ofFn x) (at_ M 0 x) (-W + z.val)) fun z s S' hS hs => by
      refine value (by unfold width; omega) le_rfl (by unfold width; omega) hs ?_
      exact (sign_reads (Set.subset_union_left.trans hS) hn _).map
        fun a : Sign => ((a, fun _ => M.blank, fun j => decide (heads M.init j = -W + z.val)) :
          Entry M)
  exact this.mono (by omega) subset_rfl

/-- Step 3: a row from the row before it. -/
lemma next_row (hn : 1 ≤ n) {W i : ℕ} (hi : i ≤ W) (hW : n + 1 ≤ W) (h : Avail s (Row M n W i)) :
    Avail (s + cost M * (4 * W + 4)) (Row M n W (i + 1)) := by
  obtain ⟨c₁, c₂, c₃⟩ := cards (M := M)
  have : Nonempty (Sign × (M.ι → M.Γ)) := ⟨.left, fun _ => M.blank⟩
  have : Nonempty (Entry M) := ⟨.left, fun _ => M.blank, fun _ => false⟩
  -- the run over the row
  have g₀ : Avail (s + cost M) (Row M n W i ∪
      Bits fun x : Cube n => collect (List.ofFn x) (at_ M i x) W 0) :=
    value (by unfold width; omega) le_rfl (by unfold width; omega) h
      (.const (row_nonempty hn W i) 1 _)
  have g₁ := Avail.rounds (K := cost M) (N := 2 * W + 1) (fun j => Row M n W i ∪
      Bits fun x : Cube n => collect (List.ofFn x) (at_ M i x) W j) (fun j _ s hs => by
    have r₁ := (Reads.of_bits (S := Row M n W i ∪
      Bits fun x : Cube n => collect (List.ofFn x) (at_ M i x) W j) Set.subset_union_right).prod
      ((entry_reads hn hi hW (-W + j)).mono Set.subset_union_left)
    refine (value (by unfold width; omega) (by omega) (by unfold width; omega) hs
      (r₁.map fun v => take v.1 v.2)).mono le_rfl ?_
    rintro f (hf | hf)
    · exact .inl (.inl hf)
    · exact .inr hf) g₀
  have col : ∀ x : Cube n, collect (List.ofFn x) (at_ M i x) W (2 * W + 1) =
      seen M (List.ofFn x) (at_ M i x) := fun x =>
    collect_eq fun j => ((inside (M := M) (x := List.ofFn x) i).2.1 j).trans (by omega)
  simp only [col] at g₁
  set S := Row M n W i ∪ Bits fun x : Cube n => seen M (List.ofFn x) (at_ M i x) with hS
  -- state and signs under the heads
  have r₀ : Reads S (Nat.card M.Q + Nat.card (Sign × (M.ι → M.Γ)))
      fun x : Cube n => ((at_ M i x).q, seen M (List.ofFn x) (at_ M i x)) :=
    (Reads.of_bits (S := S) fun f hf => Or.inl (Or.inl (Or.inr hf))).prod
      (Reads.of_bits Set.subset_union_right)
  -- the new state
  have g₂ := value (M := M) (by unfold width; omega) (by omega) (by unfold width; omega) g₁
    (r₀.map fun v => (act M v.1 v.2).1)
  -- the new entries
  have g₃ := g₂.each (K := cost M) (N := 2 * W + 1) (fun z : Fin (2 * W + 1) =>
    Bits fun x : Cube n => entry (List.ofFn x) (at_ M (i + 1) x) (-W + z.val)) fun z s S' hS' hs => by
      have sub : Row M n W i ⊆ S' :=
        Set.subset_union_left.trans (Set.subset_union_left.trans hS')
      have r := (r₀.mono (Set.subset_union_left.trans hS')).prod
        (((entry_reads (M := M) hn hi hW (-W + z.val - 1)).mono sub).prod
          (((entry_reads hn hi hW (-W + z.val)).mono sub).prod
            ((entry_reads hn hi hW (-W + z.val + 1)).mono sub)))
      have := value (M := M) (by unfold width; omega) (by omega) (by unfold width; omega) hs
        (r.map F)
      convert this using 4 with x
      exact entry_next (inside i).1 _
  refine g₃.mono (le_of_eq (by ring)) ?_
  rintro f ((hf | hf) | hf)
  · exact .inl (.inl (.inl (.inl (.inl hf))))
  · exact .inl (.inr hf)
  · exact .inr hf

/-- Step 4: the last row and the answer. -/
theorem size (hn : 1 ≤ n) {L : Set Word} (hM : M.Decides L) {T : ℕ}
    (time : ∀ (x : Cube n) f N, M.Comp (List.ofFn x) f N → N ≤ T) [DecidablePred (· ∈ L)] :
    ∃ s ≤ 4 * cost M * (T + 1) * (T + n + 2) + 1,
      HasCircuit (fun x : Cube n => decide (List.ofFn x ∈ L)) s := by
  classical
  obtain ⟨c₁, c₂, c₃⟩ := cards (M := M)
  let W := T + n + 1
  have h := Avail.rounds (K := cost M * (4 * W + 4)) (N := T) (Row M n W)
    (fun i hi s hs => next_row hn (by omega) (by omega) hs) (first_row hn W)
  have r : Reads (Row M n W T) (Nat.card M.Q) fun x : Cube n => (at_ M T x).q :=
    .of_bits fun f hf => .inl (.inr hf)
  have g := value (M := M) (by simp) c₁ (by unfold width; omega) h
    (r.map fun q => decide (q ∈ M.acc))
  obtain ⟨s', hs', out⟩ := g.out (f := fun x : Cube n => decide (List.ofFn x ∈ L)) (.inr ⟨true, by
    funext x
    have := (hM.2.2 (List.ofFn x)).symm.trans (accepts_run hM.1 (time x))
    simp only [at_, Bool.decide_eq_true]
    exact decide_eq_decide.mpr this.symm⟩)
  refine ⟨s', hs'.trans ?_, out⟩
  have e : W = T + n + 1 := rfl
  rw [e]
  nlinarith [Nat.zero_le (cost M * (T + n + 1)), Nat.zero_le (cost M)]

end gates
end table

/-- `L` has polynomial circuits. -/
def PolyCircuits (L : Set Word) : Prop := ∃ C k : ℕ, ∀ n, 1 ≤ n → ∃ s ≤ poly C k n,
  ∃ f : Cube n → Bool, HasCircuit f s ∧ ∀ x, f x = true ↔ List.ofFn x ∈ L

/-- `logic.complexity.p-circuits.proof`. For `L` in `P` there are constants `C`, `k` such that for
each `n ≥ 1` a circuit with at most `C (n + 1) ^ k` gates has the value `1` exactly for the words of
length `n` in `L`. The class `P` is that of deterministic machines with a read-only input tape and
any fixed number of work tapes. -/
theorem p_circuits {L : Set Word} (hL : L ∈ PTime) : PolyCircuits L := by
  classical
  obtain ⟨M, C, k, hM, time⟩ := hL
  refine ⟨4 * cost M * (C + 1) * (C + 2) + 1, 2 * k + 1, fun n hn => ?_⟩
  obtain ⟨s, hs, h⟩ := size (M := M) hn hM (T := poly C k n) fun x f N hf => by
    simpa using time _ f N hf
  refine ⟨s, hs.trans ?_, _, h, fun x => by simp⟩
  unfold poly
  have p : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have a : C * (n + 1) ^ k + 1 ≤ (C + 1) * (n + 1) ^ k := by nlinarith
  have b : C * (n + 1) ^ k + n + 2 ≤ (C + 2) * ((n + 1) ^ k * (n + 1)) := by
    have : (n + 1) ^ k * 1 ≤ (n + 1) ^ k * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    have : 1 * (n + 1) ≤ (n + 1) ^ k * (n + 1) := Nat.mul_le_mul_right _ p
    nlinarith
  have q : 1 ≤ (n + 1) ^ (2 * k + 1) := Nat.one_le_pow _ _ (by omega)
  calc _ ≤ 4 * cost M * ((C + 1) * (n + 1) ^ k) * ((C + 2) * ((n + 1) ^ k * (n + 1))) +
        (n + 1) ^ (2 * k + 1) :=
        Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b) q
    _ = _ := by ring

end Arche.Lessons.RandomBits.MachineCircuit
