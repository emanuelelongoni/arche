import Arche.Lessons.Quantum.Shared2
import Arche.Lessons.LowerBounds.Shannon

/-! Calculate, copy, and calculate back. Circuits are those of the lower bounds. -/

open Matrix
open scoped ComplexOrder
open Arche.Lessons.Quantum.Shared Arche.Lessons.LowerBounds.Shannon

noncomputable section
namespace Arche.Lessons.Next.N13QuantumB.Uncompute

variable {n s : ℕ}

/-- The places of the bits: `n` inputs, `s` working bits and one bit for the result. -/
abbrev Place (n s : ℕ) := Fin n ⊕ Fin s ⊕ Unit

/-- The contents of all bits: an element of `{0,1}^n × {0,1}^s × {0,1}`. -/
abbrev Bits (n s : ℕ) := Place n s → Bool

/-- The contents `(x, z, b)`. -/
def conf (x : Cube n) (z : Fin s → Bool) (b : Bool) : Bits n s :=
  Sum.elim x (Sum.elim z fun _ => b)

/-- The map changes at most the bit `p`, and the change depends on at most two other bits. -/
def Small (F : Bits n s → Bits n s) : Prop :=
  ∃ (p : Place n s) (Q : Finset (Place n s)), Q.card ≤ 2 ∧ p ∉ Q ∧
    (∀ t q, q ≠ p → F t q = t q) ∧
    ∀ t t', (∀ q ∈ Q, t q = t' q) → (F t p ^^ t p) = (F t' p ^^ t' p)

/-- Add to the bit `p` the value of `β` at the bits `u` and `v`. -/
def add (p : Place n s) (β : Bool → Bool → Bool) (u v : Place n s) (t : Bits n s) : Bits n s :=
  Function.update t p (t p ^^ β (t u) (t v))

/-- Step 1: such a map is its own inverse if it does not read the bit `p`. -/
theorem add_add {p u v : Place n s} (β : Bool → Bool → Bool) (hu : u ≠ p) (hv : v ≠ p) :
    Function.Involutive (add p β u v) := by
  intro t
  simp only [add, Function.update_self, Function.update_of_ne hu, Function.update_of_ne hv,
    Function.update_idem, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Function.update_eq_self]

theorem add_small {p u v : Place n s} (β : Bool → Bool → Bool) (hu : u ≠ p) (hv : v ≠ p) :
    Small (add p β u v) := by
  refine ⟨p, {u, v}, Finset.card_le_two, by simp [hu.symm, hv.symm],
    fun t q hq => Function.update_of_ne hq _ _, fun t t' h => ?_⟩
  rw [add, add, Function.update_self, Function.update_self, h u (by simp), h v (by simp)]
  cases t p <;> cases t' p <;> simp

/-- The bit where an entry `x_j` or `g_j` of the first `k` gates is read. -/
def read {k : ℕ} (hk : k ≤ s) : Fin n ⊕ Fin k → Place n s :=
  Sum.map id fun j => Sum.inl (j.castLE hk)

/-- The maps `R_1, …, R_k` of the first `k` gates. -/
def maps : {k : ℕ} → Circuit n k → k ≤ s → List (Bits n s → Bits n s)
  | _, .nil, _ => []
  | k + 1, .snoc c g, hk => maps c (Nat.le_of_succ_le hk) ++
      [add (.inr (.inl ⟨k, hk⟩)) g.1 (read (Nat.le_of_succ_le hk) g.2.1)
        (read (Nat.le_of_succ_le hk) g.2.2)]

theorem maps_length {k : ℕ} (c : Circuit n k) (hk : k ≤ s) : (maps c hk).length = k := by
  induction c with
  | nil => rfl
  | snoc c g ih => simp [maps, ih]

theorem read_ne {k : ℕ} (hk : k + 1 ≤ s) (u : Fin n ⊕ Fin k) :
    read (n := n) (Nat.le_of_succ_le hk) u ≠ .inr (.inl ⟨k, hk⟩) := by
  rcases u with i | j
  · simp [read]
  · simp only [read, Sum.map_inr, ne_eq, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff,
      Fin.val_castLE]
    exact j.2.ne

theorem maps_good {k : ℕ} (c : Circuit n k) (hk : k ≤ s) :
    ∀ F ∈ maps c hk, Small F ∧ Function.Involutive F := by
  induction c with
  | nil => simp [maps]
  | snoc c g ih =>
    intro F hF
    rcases List.mem_append.1 hF with h | h
    · exact ih _ F h
    · obtain rfl := List.mem_singleton.1 h
      exact ⟨add_small _ (read_ne hk _) (read_ne hk _), add_add _ (read_ne hk _) (read_ne hk _)⟩

/-- Carry out the maps of a list, the first one first. -/
def run (l : List (Bits n s → Bits n s)) (t : Bits n s) : Bits n s := l.foldl (fun t F => F t) t

/-- The working bits after `k` gates: the values of these gates, and `0` behind them. -/
def work {k : ℕ} (c : Circuit n k) (x : Cube n) : Fin s → Bool :=
  fun j => if h : j.1 < k then c.val x ⟨j, h⟩ else false

theorem conf_read {k : ℕ} (c : Circuit n k) (hk : k ≤ s) (x : Cube n) (b : Bool)
    (u : Fin n ⊕ Fin k) : conf x (work c x) b (read hk u) = Sum.elim x (c.val x) u := by
  rcases u with i | j <;> simp [conf, read, work]

/-- Step 2: after `R_1, …, R_k` the working bits are the values of the gates. -/
theorem forward {k : ℕ} (c : Circuit n k) (hk : k ≤ s) (x : Cube n) (b : Bool) :
    run (maps c hk) (conf x (fun _ => false) b) = conf x (work c x) b := by
  induction c with
  | nil =>
    have : work (s := s) .nil x = fun _ => false :=
      funext fun j => dite_eq_right (Nat.not_lt_zero _)
    rw [this]
    rfl
  | @snoc k c g ih =>
    rw [maps, run, List.foldl_append]
    change add _ _ _ _ (run (maps c _) _) = _
    rw [ih, add, conf_read, conf_read]
    funext p
    by_cases hp : p = .inr (.inl ⟨k, hk⟩)
    · subst hp
      rw [Function.update_self]
      simp only [conf, work, Sum.elim_inr, Sum.elim_inl, lt_irrefl, dite_false, Bool.false_xor,
        Nat.lt_succ_self, dite_true, Circuit.val]
      exact (Fin.snoc_last (α := fun _ => Bool) _ _).symm
    · rw [Function.update_of_ne hp]
      rcases p with i | j | u
      · rfl
      · have ne : j.1 ≠ k := fun e => hp (by congr 2; exact Fin.ext e)
        simp only [conf, work, Sum.elim_inr, Sum.elim_inl]
        by_cases h : j.1 < k
        · rw [dite_eq_left h, dite_eq_left (Nat.lt_succ_of_lt h)]
          exact (Fin.snoc_castSucc (α := fun _ => Bool) _ _ ⟨j, h⟩).symm
        · rw [dite_eq_right h, dite_eq_right (by omega)]
      · rfl

/-- Step 3: the maps in the reverse order undo the list. -/
theorem back (l : List (Bits n s → Bits n s)) (h : ∀ F ∈ l, Function.Involutive F)
    (t : Bits n s) : run l.reverse (run l t) = t := by
  induction l generalizing t with
  | nil => rfl
  | cons F l ih =>
    rw [List.reverse_cons, run, List.foldl_append]
    change F (run l.reverse (run l (F t))) = t
    rw [ih (fun G hG => h G (List.mem_cons_of_mem _ hG)), h F List.mem_cons_self]

/-- The operator that takes `e_t` to `e_{F t}`. -/
def op (F : Bits n s → Bits n s) : Op (Bits n s) := of fun t' t => if t' = F t then 1 else 0

theorem op_basis (F : Bits n s → Bits n s) (t : Bits n s) :
    op F *ᵥ Pi.single t 1 = Pi.single (F t) 1 := by
  ext t'
  simp [op, Pi.single_apply]

/-- Step 4: a bijective map permutes the basis, so its operator is unitary. -/
theorem op_unitary {F : Bits n s → Bits n s} (h : Function.Injective F) : (op F)ᴴ * op F = 1 := by
  ext t t'
  simp only [Matrix.mul_apply, conjTranspose_apply, op, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (F t) (fun u _ hu => by simp [hu]) (by simp)]
  simp [h.eq_iff]

/-- Carry out the operators of a list of maps, the first one first. -/
def runOp (l : List (Bits n s → Bits n s)) (v : Bits n s → ℂ) : Bits n s → ℂ :=
  l.foldl (fun v F => op F *ᵥ v) v

theorem runOp_sum {ι : Type*} [Fintype ι] (l : List (Bits n s → Bits n s)) (a : ι → ℂ)
    (t : ι → Bits n s) : runOp l (∑ i, a i • Pi.single (t i) 1) =
      ∑ i, a i • (Pi.single (run l (t i)) 1 : Bits n s → ℂ) := by
  induction l generalizing t with
  | nil => rfl
  | cons F l ih =>
    change runOp l (op F *ᵥ _) = _
    rw [mulVec_sum]
    simp only [mulVec_smul, op_basis]
    exact ih fun i => F (t i)

/-- ana.quantum.uncompute.proof. -/
theorem uncompute (_hn : 1 ≤ n) (f : Cube n → Bool) (s : ℕ) (hf : HasCircuit f s) :
    ∃ L : List (Bits n s → Bits n s), L.length = 2 * s + 1 ∧
      (∀ F ∈ L, Small F) ∧ (∀ F ∈ L, Function.Involutive F) ∧
      (∀ x b, run L (conf x (fun _ => false) b) = conf x (fun _ => false) (b ^^ f x)) ∧
      (∀ F ∈ L, (op F)ᴴ * op F = 1 ∧ ∀ t, op F *ᵥ Pi.single t 1 = Pi.single (F t) 1) ∧
      ∀ a : Cube n × Bool → ℂ,
        runOp L (∑ i, a i • Pi.single (conf i.1 (fun _ => false) i.2) 1) =
          ∑ i, a i • (Pi.single (conf i.1 (fun _ => false) (i.2 ^^ f i.1)) 1 : Bits n s → ℂ) := by
  obtain ⟨m, rfl, c, hc⟩ := hf
  let M := maps c le_rfl
  let R : Bits n (m + 1) → Bits n (m + 1) :=
    add (.inr (.inr ())) (fun u _ => u) (.inr (.inl (Fin.last m))) (.inr (.inl (Fin.last m)))
  let L := M ++ R :: M.reverse
  have good : ∀ F ∈ L, Small F ∧ Function.Involutive F := by
    intro F hF
    rcases List.mem_append.1 hF with h | h
    · exact maps_good c _ F h
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨add_small _ (by simp) (by simp), add_add _ (by simp) (by simp)⟩
      · exact maps_good c _ F (List.mem_reverse.1 h)
  have whole (x : Cube n) (b : Bool) :
      run L (conf x (fun _ => false) b) = conf x (fun _ => false) (b ^^ f x) := by
    have copy : R (conf x (work c x) b) = conf x (work c x) (b ^^ f x) := by
      have last : work (s := m + 1) c x (Fin.last m) = f x := by
        rw [← hc x]
        simp only [work, Fin.val_last, Nat.lt_succ_self, dite_true]
        rfl
      funext p
      rcases p with i | j | u
      · exact Function.update_of_ne (by simp) _ _
      · exact Function.update_of_ne (by simp) _ _
      · refine (Function.update_self _ _ _).trans ?_
        change (b ^^ work c x (Fin.last m)) = _
        rw [last]
        rfl
    rw [run, List.foldl_append]
    change run M.reverse (R (run M _)) = _
    rw [forward, copy, ← forward c le_rfl x (b ^^ f x)]
    exact back M (fun F hF => (maps_good c _ F hF).2) _
  refine ⟨L, ?_, fun F h => (good F h).1, fun F h => (good F h).2, whole,
    fun F h => ⟨op_unitary (good F h).2.injective, op_basis F⟩, fun a => ?_⟩
  · simp only [L, M, List.length_append, List.length_cons, List.length_reverse, maps_length]
    ring
  · rw [runOp_sum]
    simp only [whole]

end Arche.Lessons.Next.N13QuantumB.Uncompute
