import Arche.Lessons.ZeroKnowledge.PerfectZK
import Arche.Lessons.ZeroKnowledge.BlindStates
import Arche.Lessons.ZeroKnowledge.GraphIsomorphism

/-!
# Isomorphic graphs: the laws of one attempt

* `orders`: choose the vertices one after the other, each time uniformly among those that are left.
  The order obtained is that of a uniform permutation (`orders_uniform`).
* `follow`: the verifier `V*` acts until he asks his question.
* `probe`: the same with a guess `b` (`1` for the question `0` and `2` for the question `1`); if the
  guess is wrong, the attempt is forgotten.
* `one_round`: for the two guesses together, a probe amounts to one conversation with the prover and one
  failure. Hence the guess is right with probability `1/2`, whatever has been seen.
-/

namespace Arche.Lessons.ZeroKnowledge.IsomorphismLaw

open scoped ENNReal
open Function Arche.Lessons.Complexity Arche.Lessons.Complexity.GraphsCode
open Arche.Lessons.SumCheck.IP (Word Action)
open Repetition Shared PerfectZK BlindStates
open GraphIsomorphism (answer answer_right)

variable {N : ℕ}

/-! ### Uniform choices -/

lemma pick_bind_apply {β : Type*} (M : ℕ) (f : ℕ → PMF β) (v : β) :
    (pick (M + 1)).bind f v = ∑ i : Fin (M + 1), ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ * f (i.val + 1) v := by
  rw [pick, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  simp

lemma pick_two {β : Type*} (f : ℕ → PMF β) (v : β) :
    (pick 2).bind f v = 2⁻¹ * (f 1 v + f 2 v) := by
  rw [pick_bind_apply, Fin.sum_univ_two, mul_add]; simp

lemma mem_pick {M r : ℕ} (h₁ : 1 ≤ r) (h₂ : r ≤ M) : r ∈ (pick M).support := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (h₁.trans h₂)
  exact (PMF.mem_support_map_iff _ _ _).mpr
    ⟨⟨r - 1, by omega⟩, by simp [PMF.mem_support_iff], by simp; omega⟩

/-- A probability after a first step is an expected value. -/
lemma bind_expected {α β : Type*} (p : PMF α) (f : α → PMF β) (v : β) :
    p.bind f v = expected p fun a => f a v := PMF.bind_apply _ _ _

/-! ### The random order -/

/-- Choose the entries of `l`, which has length `m`, one after the other. -/
noncomputable def orders : ℕ → List (Fin N) → PMF (List (Fin N))
  | 0, _ => PMF.pure []
  | m + 1, l => (pick (m + 1)).bind fun r =>
      (l[r - 1]?).elim (PMF.pure []) fun v => (orders m (l.erase v)).map (v :: ·)

open Classical in
lemma map_cons (p : PMF (List (Fin N))) (u v : Fin N) (o : List (Fin N)) :
    p.map (u :: ·) (v :: o) = if v = u then p o else 0 := by
  rw [PMF.map_apply]
  refine (tsum_eq_single o fun a ha => ite_eq_right fun h => ha (List.cons.inj h).2.symm).trans ?_
  by_cases h : v = u <;> simp [h]

/-- All orders of `l` have the same probability. -/
lemma orders_apply (m : ℕ) {l : List (Fin N)} (hl : l.length = m) (hn : l.Nodup)
    (o : List (Fin N)) : orders m l o = if o.Perm l then ((m.factorial : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  induction m generalizing l o with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    rw [orders, PMF.pure_apply, Nat.factorial_zero, Nat.cast_one, inv_one]
    exact ite_congr (propext List.perm_nil.symm) (fun _ => rfl) fun _ => rfl
  | succ m ih =>
    have lt (i : Fin (m + 1)) : i.val < l.length := i.2.trans_eq hl.symm
    have get (i : Fin (m + 1)) : l[i.val + 1 - 1]? = some (l[i.val]'(lt i)) :=
      List.getElem?_eq_getElem (lt i)
    rw [orders, pick_bind_apply]
    simp only [get, Option.elim_some]
    cases o with
    | nil =>
      have : ¬ ([] : List (Fin N)).Perm l := fun h => by have := h.length_eq; simp [hl] at this
      simp [this, PMF.map_apply]
    | cons v o =>
      simp only [map_cons]
      by_cases hv : v ∈ l
      · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hv
        rw [Finset.sum_eq_single ⟨i, hi.trans_eq hl⟩]
        · have hp : (v :: o).Perm l ↔ o.Perm (l.erase v) := by
            rw [List.cons_perm_iff_perm_erase]; simp [hv]
          simp only [e, ite_true, hp]
          rw [ih (by rw [List.length_erase_of_mem hv, hl]; rfl) (hn.erase v)]
          split_ifs
          · rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (.inl (by simp)) (.inl (by simp))]
          · simp
        · intro j _ hj
          have : v ≠ l[j.val]'(lt _) := fun h => hj (Fin.ext (by
            exact (hn.getElem_inj_iff).mp (h.symm.trans e.symm)))
          simp [this]
        · simp
      · have hp : ¬ (v :: o).Perm l := fun h => hv (h.subset List.mem_cons_self)
        have (i : Fin (m + 1)) : v ≠ l[i.val]'(lt _) := fun h => hv (h ▸ List.getElem_mem _)
        simp [this, hp]

/-- The vertices in the order that belongs to `τ`: the place `i` has the vertex that `τ` sends to `i`. -/
def ord (τ : Perm N) : List (Fin N) := (List.finRange N).map ⇑τ⁻¹

/-- The order is that of a uniform permutation. -/
lemma orders_uniform : orders N (List.finRange N) = (uniform (Perm N)).map ord := by
  classical
  ext o
  rw [orders_apply N (by simp) (List.nodup_finRange N), uniform_map]
  have inj {τ τ' : Perm N} (h : ord τ = ord τ') : τ = τ' := by
    refine inv_injective (Equiv.ext fun i => ?_)
    exact List.map_inj_left.mp h i (List.mem_finRange i)
  split_ifs with h
  · obtain ⟨σ, rfl⟩ := exists_perm h
    have : (Finset.univ.filter fun τ : Perm N => ord τ = (List.finRange N).map σ) = {σ⁻¹} := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro e; exact inj (by rw [e]; simp [ord])
      · rintro rfl; simp [ord]
    rw [this]
    simp [Fintype.card_perm]
  · have : (Finset.univ.filter fun τ : Perm N => ord τ = o) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun τ _ e => h ?_
      rw [← e]
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange N).map τ⁻¹.injective)
        (List.nodup_finRange N)).mpr fun a => ?_
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨τ a, by simp⟩
    rw [this]; simp

/-- The matrix of `τ(G)` is that of `G` in the order of `τ`. -/
lemma graphWord_shuffle (τ : Perm N) (G : Graph N) :
    graphWord (shuffle τ G) = matrixWord G (ord τ) := by
  rw [graphWord_eq, ← matrixWord_shuffle τ G (ord τ)]
  congr 1
  simp [ord, List.map_map]

/-! ### Until the question -/

section probe
variable {α : Type*} (act : View → Action) (x z : Word)

/-- `V*` acts until he sends his question. Everything other than the message `1` is the question `0`.
If he ends, `halt` follows. -/
noncomputable def follow (good : Bool → ℕ → List ℕ → List Word → PMF α)
    (halt : List ℕ → List Word → PMF α) : ℕ → List ℕ → List Word → PMF α
  | 0, cs, rs => halt cs rs
  | n + 1, cs, rs => match act (x, z, cs, rs) with
    | .stop _ => halt cs rs
    | .choose M => (pick M).bind fun r => follow good halt n (cs ++ [r]) rs
    | .send w => good (decide (w = [true])) n cs rs

/-- The same with the guess `b`. The end counts like the question `0`. -/
noncomputable def probe (good : ℕ → List ℕ → List Word → PMF α)
    (halt : List ℕ → List Word → PMF α) (bad : PMF α) (b : ℕ) : ℕ → List ℕ → List Word → PMF α
  | 0, cs, rs => if b = 1 then halt cs rs else bad
  | n + 1, cs, rs => match act (x, z, cs, rs) with
    | .stop _ => if b = 1 then halt cs rs else bad
    | .choose M => (pick M).bind fun r => probe good halt bad b n (cs ++ [r]) rs
    | .send w => if decide (w = [true]) = decide (b = 2) then good n cs rs else bad

variable {act x z}

/-- The two guesses together give one conversation and one failure. -/
lemma probe_add (good : Bool → ℕ → List ℕ → List Word → PMF α)
    (halt : List ℕ → List Word → PMF α) (bad : PMF α) (v : α) (n : ℕ) (cs : List ℕ)
    (rs : List Word) :
    probe act x z (good false) halt bad 1 n cs rs v + probe act x z (good true) halt bad 2 n cs rs v =
      follow act x z good halt n cs rs v + bad v := by
  induction n generalizing cs rs with
  | zero => simp [probe, follow]
  | succ n ih =>
    simp only [probe, follow]
    cases act (x, z, cs, rs) with
    | stop b => simp
    | choose M =>
      simp only [PMF.bind_apply]
      rw [← tsum_add]
      simp only [← mul_add, ih]
      simp only [mul_add]
      rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | send w =>
      by_cases h : w = [true]
      · simp [h, add_comm]
      · simp [h]

lemma follow_const (p : PMF α) (n : ℕ) (cs : List ℕ) (rs : List Word) :
    follow act x z (fun _ _ _ _ => p) (fun _ _ => p) n cs rs = p := by
  induction n generalizing cs rs with
  | zero => rfl
  | succ n ih =>
    simp only [follow]
    cases act (x, z, cs, rs) <;> simp [ih]

/-- An attempt in which the vertices have been put into the order `o`. The answer in the case of
success is the word for `o`. -/
noncomputable def test (act : View → Action) (x z : Word) (G₀ G₁ : Graph N)
    (good : Word → ℕ → List ℕ → List Word → PMF α)
    (halt : List ℕ → List Word → PMF α) (bad : PMF α) (n : ℕ) (cs : List ℕ) (rs : List Word) (b : ℕ)
    (o : List (Fin N)) : PMF α :=
  probe act x z (good (listWord (names o))) halt bad b n cs
    (rs ++ [matrixWord (side G₀ G₁ (decide (b = 2))) o])

/-- Step 4 of the proof. For `b = 1` the prover's `σ` is the permutation `τ` of the attempt, and for
`b = 2` it is `τ φ`. -/
lemma one_round {φ : Perm N} {G₀ G₁ : Graph N} (h : shuffle φ G₀ = G₁)
    (good : Word → ℕ → List ℕ → List Word → PMF α) (halt : List ℕ → List Word → PMF α)
    (bad : PMF α) (n : ℕ) (cs : List ℕ) (rs : List Word) (v : α) :
    (orders N (List.finRange N)).bind (test act x z G₀ G₁ good halt bad n cs rs 1) v +
      (orders N (List.finRange N)).bind (test act x z G₀ G₁ good halt bad n cs rs 2) v =
    (uniform (Perm N)).bind (fun σ => follow act x z
      (fun q => good (listWord (names (ord (answer φ σ q))))) halt n cs
        (rs ++ [graphWord (shuffle σ G₀)])) v + bad v := by
  have e₂ : orders N (List.finRange N) =
      (uniform (Perm N)).map fun σ => ord (answer φ σ true) := by
    rw [orders_uniform]
    conv_lhs => rw [← uniform_equiv (Equiv.mulRight φ⁻¹), PMF.map_comp]
    rfl
  have e₁ : orders N (List.finRange N) =
      (uniform (Perm N)).map fun σ => ord (answer φ σ false) := orders_uniform
  conv_lhs => rw [e₂]; arg 1; rw [← e₂, e₁]
  have m (σ : Perm N) (b : Bool) : matrixWord (side G₀ G₁ b) (ord (answer φ σ b)) =
      graphWord (shuffle σ G₀) := by rw [← graphWord_shuffle, answer_right h]
  rw [PMF.bind_map, PMF.bind_map, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  have t (σ : Perm N) := probe_add (act := act) (x := x) (z := z)
    (fun q => good (listWord (names (ord (answer φ σ q))))) halt bad v n cs
    (rs ++ [graphWord (shuffle σ G₀)])
  simp only [← mul_add, comp_apply, test, decide_true]
  have d₁ : decide (1 = 2) = false := rfl
  rw [d₁]
  simp only [m, t]
  simp only [mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end probe

end Arche.Lessons.ZeroKnowledge.IsomorphismLaw
