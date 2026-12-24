import Arche.Lessons.MachinesAndEquations.RegisterMachine

/-! Rewriting of words: a carriage that runs along the word. -/
namespace Arche.Lessons.MachinesAndEquations.Rewriting
open Shared Function Relation

/-! ### Step 1: the alphabet and the rules -/

/-- The letters `[`, `]`, `1`, `#`. -/
inductive Sign
  | lb | rb | one | hash
  deriving DecidableEq, Fintype
open Sign

/-- The carriages `q_i`, `b_i` and `p_{i,c}`, for the lines `i = 0, …, l` and the registers
`c = 0, …, k - 1`. -/
inductive Car (l k : ℕ)
  | q (i : Fin (l + 1))
  | b (i : Fin (l + 1))
  | p (i : Fin (l + 1)) (c : Fin k)
  deriving DecidableEq, Fintype
open Car

abbrev Letter (l k : ℕ) := Sign ⊕ Car l k

/-- The register that a line concerns. -/
def reg : Line → ℕ
  | .inc j _ => j
  | .dec j _ _ => j

variable {k : ℕ} {prog : Prog}

/-- The rules: `Rule l κ r l' κ' r'` stands for `l κ r → l' κ' r'`, with one carriage on each
side. -/
inductive Rule (k : ℕ) (prog : Prog) : List Sign → Car prog.length k → List Sign →
    List Sign → Car prog.length k → List Sign → Prop
  | start (i c) : i.val < prog.length → c.val = 0 → Rule k prog [] (q i) [] [] (p i c) []
  | passOne (i c l) : prog[i.val]? = some l → c.val < reg l →
      Rule k prog [] (p i c) [one] [one] (p i c) []
  | passHash (i c c' l) : prog[i.val]? = some l → c.val < reg l → c'.val = c.val + 1 →
      Rule k prog [] (p i c) [hash] [hash] (p i c') []
  | add (i c a) : prog[i.val]? = some (.inc c.val a.val) → Rule k prog [] (p i c) [] [] (b a) [one]
  | sub (i c a e) : prog[i.val]? = some (.dec c.val a.val e) →
      Rule k prog [] (p i c) [one] [] (b a) []
  | zero (i c a e) : prog[i.val]? = some (.dec c.val a e.val) →
      Rule k prog [] (p i c) [hash] [] (b e) [hash]
  | backOne (i) : Rule k prog [one] (b i) [] [] (b i) [one]
  | backHash (i) : Rule k prog [hash] (b i) [] [] (b i) [hash]
  | turn (i) : Rule k prog [lb] (b i) [] [lb] (q i) []
  | endOne (i) : i.val = prog.length → Rule k prog [] (q i) [one] [] (q i) []
  | endHash (i) : i.val = prog.length → Rule k prog [] (q i) [hash] [] (q i) []

/-- A word with exactly one carriage. -/
def W {l k : ℕ} (P : List Sign) (κ : Car l k) (S : List Sign) : List (Letter l k) :=
  P.map .inl ++ .inr κ :: S.map .inl

/-- There are finitely many rules. -/
lemma rules_finite (k : ℕ) (prog : Prog) :
    {r : List (Letter prog.length k) × List (Letter prog.length k) |
      ∃ l κ m l' κ' m', Rule k prog l κ m l' κ' m' ∧ r = (W l κ m, W l' κ' m')}.Finite := by
  have h := List.finite_length_le Sign 1
  refine ((h.prod ((Set.finite_univ (α := Car prog.length k)).prod (h.prod (h.prod
    ((Set.finite_univ (α := Car prog.length k)).prod h))))).image
    fun x => (W x.1 x.2.1 x.2.2.1, W x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)).subset ?_
  rintro _ ⟨l, κ, m, l', κ', m', hr, rfl⟩
  refine ⟨(l, κ, m, l', κ', m'), ?_, rfl⟩
  cases hr <;> simp

/-- The list of the rules. -/
noncomputable def rules (k : ℕ) (prog : Prog) : Tiles (Letter prog.length k) :=
  (rules_finite k prog).toFinset.toList

lemma mem_rules {r} : r ∈ rules k prog ↔
    ∃ l κ m l' κ' m', Rule k prog l κ m l' κ' m' ∧ r = (W l κ m, W l' κ' m') := by
  simp [rules]

lemma step_mk {l κ m l' κ' m'} (h : Rule k prog l κ m l' κ' m') (P S : List Sign) :
    Step (rules k prog) (W (P ++ l) κ (m ++ S)) (W (P ++ l') κ' (m' ++ S)) := by
  have := Step.mk (mem_rules.mpr ⟨l, κ, m, l', κ', m', h, rfl⟩) (P.map .inl) (S.map .inl)
  simpa [W] using this

/-- The place of the carriage is determined. -/
lemma cut {l : ℕ} {X Y : List (Letter l k)} {κ κ' : Car l k} (P S : List Sign)
    (h : W P κ S = X ++ .inr κ' :: Y) : X = P.map .inl ∧ κ' = κ ∧ Y = S.map .inl := by
  induction P generalizing X with
  | nil =>
    cases X with
    | nil => simp only [W, List.map_nil, List.nil_append, List.cons.injEq, Sum.inr.injEq] at h
             exact ⟨rfl, h.1.symm, h.2.symm⟩
    | cons x X =>
      simp only [W, List.map_nil, List.nil_append, List.cons_append, List.cons.injEq] at h
      have : (.inr κ' : Letter l k) ∈ S.map .inl := by rw [h.2]; simp
      simp at this
  | cons a P ih =>
    cases X with
    | nil => simp [W] at h
    | cons x X =>
      simp only [W, List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h2, h3⟩ := ih h.2
      exact ⟨by rw [← h.1]; rfl, h2, h3⟩

lemma step_inv {P S : List Sign} {κ : Car prog.length k} {z}
    (h : Step (rules k prog) (W P κ S) z) : ∃ P0 S0 l m l' κ' m', Rule k prog l κ m l' κ' m' ∧
      P = P0 ++ l ∧ S = m ++ S0 ∧ z = W (P0 ++ l') κ' (m' ++ S0) := by
  obtain ⟨u, v, x, y, hr, e, rfl⟩ := h
  obtain ⟨l, κ', m, l', κ₂, m', hr', e'⟩ := mem_rules.mp hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  obtain ⟨h1, rfl, h2⟩ := cut (X := x ++ l.map .inl) (Y := m.map .inl ++ y) (κ' := κ') P S
    (by rw [e]; simp [W])
  obtain ⟨P0, l0, rfl, rfl, h3⟩ := List.map_eq_append_iff.mp h1.symm
  obtain ⟨m0, S0, rfl, h4, rfl⟩ := List.map_eq_append_iff.mp h2.symm
  obtain rfl := List.map_injective_iff.mpr Sum.inl_injective h3
  obtain rfl := List.map_injective_iff.mpr Sum.inl_injective h4
  exact ⟨P0, S0, l0, m0, l', κ₂, m', hr', rfl, rfl, by simp [W]⟩

/-! ### Step 2: at most one step is possible

From a word with one carriage there is at most one step. There may be none, as for the word `[q_l]`.
Along the simulation of a line before the last a step exists. -/

lemma one_way {P S : List Sign} {κ : Car prog.length k} {y z}
    (h : Step (rules k prog) (W P κ S) y) (h' : Step (rules k prog) (W P κ S) z) : y = z := by
  obtain ⟨P0, S0, l, m, l', κ', m', hr, rfl, rfl, rfl⟩ := step_inv h
  obtain ⟨P1, S1, n, o, n', κ₂, o', hs, e1, e2, rfl⟩ := step_inv h'
  clear h h'
  cases hr <;> cases hs <;> simp_all [reg, W, Fin.ext_iff] <;> subst_vars <;>
    simp_all

/-- The blocks of the registers `c, …, c + d - 1`. -/
def blocks (s : ℕ → ℕ) (c : ℕ) : ℕ → List Sign
  | 0 => []
  | d + 1 => List.replicate (s c) one ++ hash :: blocks s (c + 1) d

/-- The word `[ q_i 1^{r₁} # ⋯ 1^{r_k} # ]`. -/
def word (k : ℕ) (prog : Prog) (i : Fin (prog.length + 1)) (s : ℕ → ℕ) :
    List (Letter prog.length k) := W [lb] (q i) (blocks s 0 k ++ [rb])

lemma blocks_add (s : ℕ → ℕ) (c d e : ℕ) :
    blocks s c (d + e) = blocks s c d ++ blocks s (c + d) e := by
  induction d generalizing c with
  | zero => simp [blocks]
  | succ d ih =>
    rw [show d + 1 + e = d + e + 1 by omega, blocks, blocks, ih,
      show c + 1 + d = c + (d + 1) by omega]
    simp

lemma blocks_update (s : ℕ → ℕ) (j v c d : ℕ) (h : j < c ∨ c + d ≤ j) :
    blocks (update s j v) c d = blocks s c d := by
  induction d generalizing c with
  | zero => rfl
  | succ d ih => rw [blocks, blocks, ih _ (by omega), update_of_ne (by omega)]

lemma blocks_mem (s : ℕ → ℕ) (c d : ℕ) : ∀ x ∈ blocks s c d, x = one ∨ x = hash := by
  induction d generalizing c with
  | zero => simp [blocks]
  | succ d ih =>
    intro x hx
    simp only [blocks, List.mem_append, List.mem_replicate, List.mem_cons] at hx
    rcases hx with hx | hx | hx
    exacts [.inl hx.2, .inr hx, ih _ x hx]

/-- The carriage `p_{i,c}` moves to the right as far as the block of `R_j`. -/
lemma right (i : Fin (prog.length + 1)) (l : Line) (hl : prog[i.val]? = some l) (s : ℕ → ℕ)
    (d : ℕ) (c c' : Fin k) (hc : c.val + d = reg l) (hc' : c'.val = reg l) (P S : List Sign) :
    Reach (rules k prog) (W P (p i c) (blocks s c d ++ S))
      (W (P ++ blocks s c d) (p i c') S) := by
  induction d generalizing c P with
  | zero =>
    obtain rfl : c = c' := Fin.ext (by omega)
    simp only [blocks, List.nil_append, List.append_nil]; exact .refl
  | succ d ih =>
    have ones : ∀ n P S, Reach (rules k prog) (W P (p i c) (List.replicate n one ++ S))
        (W (P ++ List.replicate n one) (p i c) S) := by
      intro n
      induction n with
      | zero => intro P S; simp only [List.replicate_zero, List.nil_append, List.append_nil]
                exact .refl
      | succ n ih =>
        intro P S
        have s := step_mk (.passOne i c l hl (by omega)) P (List.replicate n one ++ S)
        have := ih (P ++ [one]) S
        simp only [List.append_nil, List.nil_append, List.append_assoc] at s this
        exact .head s this
    have h1 := ones (s c) P (hash :: (blocks s (c + 1) d ++ S))
    have h2 := step_mk (k := k) (.passHash i c ⟨c + 1, by omega⟩ l hl (by omega) rfl)
      (P ++ List.replicate (s c) one) (blocks s (c + 1) d ++ S)
    have h3 := ih ⟨c + 1, by omega⟩ (by simp only; omega)
      (P ++ List.replicate (s c) one ++ [hash])
    simp only [List.append_nil, List.nil_append] at h2
    have := (h1.tail h2).trans h3
    simpa only [Reach, blocks, List.append_assoc, List.cons_append, List.nil_append] using this

/-- The carriage `b_a` moves to the left as far as `[` and becomes `q_a`. -/
lemma left (a : Fin (prog.length + 1)) (P S : List Sign) (hP : ∀ x ∈ P, x = one ∨ x = hash) :
    Reach (rules k prog) (W (lb :: P) (b a) S) (W [lb] (q a) (P ++ S)) := by
  induction P using List.reverseRecOn generalizing S with
  | nil => exact .single (step_mk (.turn a) [] S)
  | append_singleton P x ih =>
    have h := ih (x :: S) fun y hy => hP y (by simp [hy])
    have : Step (rules k prog) (W (lb :: (P ++ [x])) (b a) S) (W (lb :: P) (b a) (x :: S)) := by
      rcases hP x (by simp) with rfl | rfl
      · simpa using step_mk (.backOne a) (lb :: P) S
      · simpa using step_mk (.backHash a) (lb :: P) S
    simpa [Reach] using ReflTransGen.head this h

/-- One step of the machine: at least one step of the rewriting. -/
lemma simulate (hM : Machine k prog) (i : Fin (prog.length + 1)) (hi : i.val < prog.length)
    (s : ℕ → ℕ) : ∃ a : Fin (prog.length + 1), ∃ s', next prog (i, s) = (a.val, s') ∧
      TransGen (Step (rules k prog)) (word k prog i s) (word k prog a s') := by
  obtain ⟨l, hl⟩ : ∃ l, prog[i.val]? = some l := ⟨_, List.getElem?_eq_getElem hi⟩
  have hm := hM l (List.mem_of_getElem? hl)
  have hj : reg l < k := by cases l <;> exact hm.1
  have start := step_mk (k := k) (.start i ⟨0, by omega⟩ hi rfl) [lb] (blocks s 0 k ++ [rb])
  obtain ⟨e, he⟩ : ∃ e, k = reg l + (1 + e) := ⟨k - reg l - 1, by omega⟩
  have parts : ∀ s : ℕ → ℕ, blocks s 0 k = blocks s 0 (reg l) ++
      (List.replicate (s (reg l)) one ++ hash :: blocks s (reg l + 1) e) := by
    intro s
    conv_lhs => rw [he, blocks_add, blocks_add]
    simp [blocks]
  have go := right (k := k) i l hl s (reg l) ⟨0, by omega⟩ ⟨reg l, hj⟩ (by simp) rfl [lb]
    (List.replicate (s (reg l)) one ++ hash :: (blocks s (reg l + 1) e ++ [rb]))
  simp only [List.append_nil, List.nil_append] at start
  have first : TransGen (Step (rules k prog)) (word k prog i s)
      (W ([lb] ++ blocks s 0 (reg l)) (p i ⟨reg l, hj⟩)
        (List.replicate (s (reg l)) one ++ hash :: (blocks s (reg l + 1) e ++ [rb]))) := by
    refine .head' start ?_
    rw [parts s]
    simpa only [Reach, List.append_assoc, List.cons_append, List.nil_append] using go
  have back (a : Fin (prog.length + 1)) (v : ℕ) := left (k := k) a (blocks s 0 (reg l))
    (List.replicate v one ++ hash :: (blocks s (reg l + 1) e ++ [rb])) (blocks_mem _ _ _)
  have new (a : Fin (prog.length + 1)) (v : ℕ) : word k prog a (update s (reg l) v) =
      W [lb] (q a) (blocks s 0 (reg l) ++
        (List.replicate v one ++ hash :: (blocks s (reg l + 1) e ++ [rb]))) := by
    rw [word, parts, blocks_update _ _ _ _ _ (by omega), blocks_update _ _ _ _ _ (by omega),
      update_self]
    simp
  cases l with
  | inc j a =>
    refine ⟨⟨a, by have := hm.2; omega⟩, update s j (s j + 1), by simp [next, hl], ?_⟩
    have h := step_mk (k := k) (.add i ⟨j, hj⟩ ⟨a, by have := hm.2; omega⟩ hl)
      ([lb] ++ blocks s 0 j) (List.replicate (s j) one ++ hash :: (blocks s (j + 1) e ++ [rb]))
    simp only [List.append_nil, List.nil_append] at h
    have h' := back ⟨a, by have := hm.2; omega⟩ (s j + 1)
    rw [← new] at h'
    exact (first.tail h).trans_left h'
  | dec j a f =>
    have h' := back
    by_cases h0 : s j = 0
    · refine ⟨⟨f, by have := hm.2; omega⟩, s, by simp [next, hl, h0], ?_⟩
      have h := step_mk (k := k) (.zero i ⟨j, hj⟩ a ⟨f, by have := hm.2; omega⟩ hl)
        ([lb] ++ blocks s 0 j) (blocks s (j + 1) e ++ [rb])
      simp only [List.append_nil] at h
      have h' := back ⟨f, by have := hm.2; omega⟩ 0
      rw [← new, show update s (reg (.dec j a f)) 0 = s by
        rw [← h0]; exact update_eq_self j s] at h'
      simp only [reg, h0] at first h'
      exact (first.tail h).trans_left h'
    · refine ⟨⟨a, by have := hm.2; omega⟩, update s j (s j - 1), by simp [next, hl, h0], ?_⟩
      have h := step_mk (k := k) (.sub i ⟨j, hj⟩ ⟨a, by have := hm.2; omega⟩ f hl)
        ([lb] ++ blocks s 0 j)
        (List.replicate (s j - 1) one ++ hash :: (blocks s (j + 1) e ++ [rb]))
      simp only [List.append_nil, List.nil_append] at h
      have h' := back ⟨a, by have := hm.2; omega⟩ (s j - 1)
      rw [← new] at h'
      obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp only [reg, hv, List.replicate_succ, List.cons_append, Nat.succ_sub_one,
        List.nil_append, Nat.succ_eq_add_one] at first h h' ⊢
      exact (first.tail h).trans_left h'

/-! ### Step 3: the end -/

/-- The word `[ q_l ]`. -/
def goal (k : ℕ) (prog : Prog) : List (Letter prog.length k) := W [lb] (q (Fin.last _)) [rb]

/-- The last rules remove all letters between `q_l` and `]`. -/
lemma erase (P : List Sign) (hP : ∀ x ∈ P, x = one ∨ x = hash) :
    Reach (rules k prog) (W [lb] (q (Fin.last _)) (P ++ [rb])) (goal k prog) := by
  induction P with
  | nil => exact .refl
  | cons x P ih =>
    refine .head ?_ (ih fun y hy => hP y (by simp [hy]))
    rcases hP x (by simp) with rfl | rfl
    · exact step_mk (.endOne _ rfl) [lb] (P ++ [rb])
    · exact step_mk (.endHash _ rfl) [lb] (P ++ [rb])

lemma goal_final {z} : ¬ Step (rules k prog) (goal k prog) z := by
  intro h
  obtain ⟨P, S, l, m, l', κ', m', hr, e1, e2, -⟩ := step_inv h
  cases hr <;> simp_all

/-- If the machine stops, the word for its line and contents leads to `[ q_l ]`. -/
lemma forward (hM : Machine k prog) (t : ℕ) (i : Fin (prog.length + 1)) (s : ℕ → ℕ)
    (h : ((next prog)^[t] (i.val, s)).1 = prog.length) :
    Reach (rules k prog) (word k prog i s) (goal k prog) := by
  induction t generalizing i s with
  | zero =>
    obtain rfl : i = Fin.last _ := Fin.ext h
    exact erase _ (blocks_mem _ _ _)
  | succ t ih =>
    by_cases hi : i.val < prog.length
    · obtain ⟨a, s', e, r⟩ := simulate hM i hi s
      rw [iterate_succ_apply, e] at h
      exact r.to_reflTransGen.trans (ih a s' h)
    · obtain rfl : i = Fin.last _ := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
      exact erase _ (blocks_mem _ _ _)

/-- As only one step is possible at a time, a word that leads to `[ q_l ]` has no endless
sequence of steps. -/
lemma bounded {w} (h : Reach (rules k prog) w (goal k prog)) (P S : List Sign)
    (κ : Car prog.length k) (e : w = W P κ S) :
    Acc (fun y x => Step (rules k prog) x y) w := by
  induction h using ReflTransGen.head_induction_on generalizing P S κ with
  | refl => exact ⟨_, fun y hy => absurd hy goal_final⟩
  | head hs _ ih =>
    subst e
    refine ⟨_, fun y hy => ?_⟩
    rw [one_way hy hs]
    obtain ⟨P0, S0, l, m, l', κ', m', -, -, -, e⟩ := step_inv hs
    exact ih _ _ _ e

/-- If the machine does not stop, its sequence of situations gives an endless sequence. -/
lemma backward (hM : Machine k prog) (i : Fin (prog.length + 1)) (s : ℕ → ℕ)
    (h : Reach (rules k prog) (word k prog i s) (goal k prog)) :
    ∃ t, ((next prog)^[t] (i.val, s)).1 = prog.length := by
  have acc := (bounded h _ _ _ rfl).transGen
  generalize hw : word k prog i s = w at acc
  clear h
  induction acc generalizing i s with
  | intro w _ ih =>
    subst hw
    by_cases hi : i.val < prog.length
    · obtain ⟨a, s', e, r⟩ := simulate hM i hi s
      obtain ⟨t, ht⟩ := ih _ (transGen_swap.mpr r) a s' rfl
      exact ⟨t + 1, by rw [iterate_succ_apply, e, ht]⟩
    · exact ⟨0, by have := i.2; simp only [iterate_zero, id_eq]; omega⟩

/-- `w_x`: the first line, with `x` in the first register. -/
def input (k : ℕ) (prog : Prog) (x : ℕ) : List (Letter prog.length k) :=
  word k prog 0 (init fun _ : Fin 1 => x)

theorem translate (hM : Machine k prog) (x : ℕ) : Stops prog (init fun _ : Fin 1 => x) ↔
    Reach (rules k prog) (input k prog x) (goal k prog) :=
  ⟨fun ⟨t, ht⟩ => forward hM t 0 _ ht, fun h => backward hM 0 _ h⟩

noncomputable instance (l k : ℕ) : Primcodable (Car l k) :=
  Primcodable.ofEquiv _ (Fintype.equivFin _)
noncomputable instance : Primcodable Sign := Primcodable.ofEquiv _ (Fintype.equivFin _)

/-- The word `w_x` can be computed from `x`. -/
theorem input_computable (hk : 1 ≤ k) : Computable (input k prog) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h : Primrec fun x : ℕ => ([.inl lb, .inr (q 0)] : List (Letter prog.length (m + 1))) ++
      ((List.range x).map (fun _ => .inl one) ++
        (hash :: (blocks (fun _ => 0) 1 m ++ [rb])).map .inl) := by
    exact Primrec.list_append.comp (Primrec.const _) (Primrec.list_append.comp
      (Primrec.list_map Primrec.list_range (Primrec.const _).to₂) (Primrec.const _))
  refine h.to_comp.of_eq fun x => ?_
  have e : blocks (init fun _ : Fin 1 => x) 1 m = blocks (fun _ => 0) 1 m := by
    have : ∀ d c, 1 ≤ c → blocks (init fun _ : Fin 1 => x) c d = blocks (fun _ => 0) c d := by
      intro d
      induction d with
      | zero => intro c _; rfl
      | succ d ih =>
        intro c hc
        rw [blocks, blocks, ih _ (by omega), init, dite_eq_right (by omega)]
    exact this m 1 le_rfl
  simp [input, word, W, blocks, e, init, List.map_const']

/-- logic.diagonal.rewriting.proof. There are a finite alphabet, a finite list of rules with
nonempty sides and a nonempty word `z` such that no algorithm decides for every nonempty word `w`
whether `w ⇒ z`. -/
theorem cert : ∃ (A : Type) (_ : Fintype A) (_ : Primcodable A) (R : Tiles A) (z : List A),
    z ≠ [] ∧ (∀ p ∈ R, p.1 ≠ [] ∧ p.2 ≠ []) ∧
      ¬ ComputablePred fun w : List A => w ≠ [] ∧ Reach R w z := by
  obtain ⟨k, prog, hM, hk, h⟩ := RegisterMachine.cert.2 _ Undecidable.Listable.haltListed.1
  refine ⟨Letter prog.length k, inferInstance, inferInstance, rules k prog, goal k prog,
    by simp [goal, W], ?_, fun d => Undecidable.Halting.diagonal
      (pull (input k prog) (input_computable hk) (fun x => ?_) d)⟩
  · intro r hr
    obtain ⟨l, κ, m, l', κ', m', -, rfl⟩ := mem_rules.mp hr
    simp [W]
  · rw [← h x, translate hM x]
    simp [input, word, W]

end Arche.Lessons.MachinesAndEquations.Rewriting
