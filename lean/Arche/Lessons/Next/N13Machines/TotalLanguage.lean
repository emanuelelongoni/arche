import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-! Lists of functions that are computed as a whole, and the changed diagonal. -/
namespace Arche.Lessons.Next.N13Machines.TotalLanguage

/-- The changed diagonal `d(n) = F(n,n) + 1`, defined exactly if `F(n,n)` is. -/
def d (F : ℕ → ℕ →. ℕ) : ℕ →. ℕ := fun n => (F n n).map (· + 1)

lemma d_dom (F : ℕ → ℕ →. ℕ) (n : ℕ) : (d F n).Dom ↔ (F n n).Dom := Iff.rfl

/-- Step 1. If `F(e,e)` were defined, then `d(e)` would be `F(e,e) + 1` and `F(e,e)`. -/
lemma undefined {F : ℕ → ℕ →. ℕ} {e : ℕ} (h : d F = F e) : ¬ (F e e).Dom := by
  intro hd
  have h1 : (F e e).get hd + 1 ∈ d F e := Part.mem_map (· + 1) (Part.get_mem hd)
  rw [h] at h1
  have := Part.mem_unique h1 (Part.get_mem hd)
  omega

/-- Step 2, first half. -/
lemma total {F : ℕ → ℕ →. ℕ} (hF : ∀ e n, (F e n).Dom) :
    (∀ n, (d F n).Dom) ∧ ∀ e, d F ≠ F e :=
  ⟨fun n => (d_dom F n).mpr (hF n n), fun e h => undefined h (hF e e)⟩

/-- Step 2, second half: composition of `F`, `n ↦ (n,n)` and the addition of `1`. -/
lemma computable {F : ℕ → ℕ →. ℕ} (hF : Partrec₂ F) : Partrec (d F) :=
  (hF.comp Computable.id Computable.id).map (Computable.succ.comp Computable.snd).to₂

/-- logic.machines.total-language.proof. Parts (a), (b) and (c). -/
theorem main :
    (∀ F : ℕ → ℕ →. ℕ, (∀ e n, (F e n).Dom) → (∀ n, (d F n).Dom) ∧ ∀ e, d F ≠ F e) ∧
    (¬ ∃ F : ℕ → ℕ →. ℕ, Partrec₂ F ∧ (∀ e n, (F e n).Dom) ∧
      ∀ g : ℕ →. ℕ, Partrec g → (∀ n, (g n).Dom) → ∃ e, g = F e) ∧
    (∀ (F : ℕ → ℕ →. ℕ) (e : ℕ), d F = F e → ¬ (F e e).Dom) := by
  refine ⟨fun F => total, ?_, fun F e => undefined⟩
  rintro ⟨F, hc, ht, hall⟩
  obtain ⟨e, he⟩ := hall (d F) (computable hc) (total ht).1
  exact (total ht).2 e he

/-! ### The repaired lists -/

/-- The missing function of a total list. -/
def diag (F : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := F n n + 1

/-- The repaired list: `F'(0,n) = d(n)` and `F'(e+1,n) = F(e,n)`. -/
def repair (F : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => diag F n
  | e + 1, n => F e n

/-- The lists `F^(i)`. -/
def rep (F : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0 => F
  | i + 1 => repair (rep F i)

/-- The list `G` with `G(⟨i,e⟩,n) = F^(i)(e,n)`. -/
def G (F : ℕ → ℕ → ℕ) (p n : ℕ) : ℕ := rep F p.unpair.1 p.unpair.2 n

/-- Every total computable list misses its changed diagonal, a total computable function. This is
`main` for a list of total functions. -/
lemma misses {F : ℕ → ℕ → ℕ} (hF : Computable₂ F) :
    Computable (diag F) ∧ diag F ∉ Set.range F := by
  refine ⟨Computable.succ.comp (hF.comp Computable.id Computable.id), ?_⟩
  rintro ⟨e, he⟩
  refine (main.1 (fun e n => Part.some (F e n)) fun _ _ => trivial).2 e ?_
  funext n
  simp only [d, Part.map_some, he, diag]

/-- Step 1. Two cases with computable functions. -/
lemma repair_computable {F : ℕ → ℕ → ℕ} (hF : Computable₂ F) : Computable₂ (repair F) := by
  have h : Computable fun p : ℕ × ℕ =>
      (Nat.casesOn p.1 (diag F p.2) fun e => F e p.2 : ℕ) :=
    Computable.nat_casesOn Computable.fst ((misses hF).1.comp Computable.snd)
      (hF.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂
  exact h.of_eq fun ⟨e, n⟩ => by cases e <;> rfl

lemma repair_range (F : ℕ → ℕ → ℕ) : Set.range (repair F) = insert (diag F) (Set.range F) := by
  ext g
  constructor
  · rintro ⟨_ | e, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨e, rfl⟩
  · rintro (rfl | ⟨e, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨e + 1, rfl⟩

/-- One application of the rules, on a triple `(e, n, a)` that stands for the value at `(e,n)`
plus `a`. -/
def rule (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  Nat.casesOn t.1 (t.2.1, t.2.1, t.2.2 + 1) fun e => (e, t.2.1, t.2.2)

lemma rule_primrec : Primrec rule := by
  have hn : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have ha : Primrec fun t : ℕ × ℕ × ℕ => t.2.2 := Primrec.snd.comp Primrec.snd
  exact Primrec.nat_casesOn Primrec.fst (hn.pair (hn.pair (Primrec.succ.comp ha)))
    (Primrec.snd.pair ((hn.comp Primrec.fst).pair (ha.comp Primrec.fst))).to₂

/-- Each application lowers `i` by `1`, so one arrives at a value of `F` after `i` applications. -/
lemma rules (F : ℕ → ℕ → ℕ) (i : ℕ) : ∀ t : ℕ × ℕ × ℕ,
    rep F i t.1 t.2.1 + t.2.2 = F (rule^[i] t).1 (rule^[i] t).2.1 + (rule^[i] t).2.2 := by
  induction i with
  | zero => intro t; rfl
  | succ i ih =>
    rintro ⟨_ | e, n, a⟩ <;> rw [Function.iterate_succ_apply, ← ih]
    · change rep F i n n + 1 + a = rep F i n n + (a + 1)
      omega
    · rfl

/-- Step 2. One procedure for all `i`, `e` and `n`. -/
lemma G_computable {F : ℕ → ℕ → ℕ} (hF : Computable₂ F) : Computable₂ (G F) := by
  have hs : Primrec fun p : ℕ × ℕ => rule^[p.1.unpair.1] (p.1.unpair.2, p.2, 0) :=
    Primrec.nat_iterate (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
      ((Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).pair
        (Primrec.snd.pair (Primrec.const 0))) (rule_primrec.comp Primrec.snd).to₂
  have hn := (Primrec.fst.comp (Primrec.snd.comp hs)).to_comp
  have ha := (Primrec.snd.comp (Primrec.snd.comp hs)).to_comp
  exact (Primrec.nat_add.to_comp.comp (hF.comp (Primrec.fst.comp hs).to_comp hn) ha).of_eq
    fun p => (rules F p.1.unpair.1 (p.1.unpair.2, p.2, 0)).symm

lemma G_range (F : ℕ → ℕ → ℕ) : Set.range (G F) = ⋃ i, Set.range (rep F i) := by
  ext g
  simp only [Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, rfl⟩
  · rintro ⟨i, e, rfl⟩
    exact ⟨Nat.pair i e, by funext n; simp [G]⟩

/-- x.logic.machines.repair.solution. Both repaired lists exist, with exactly the functions asked
for, and both miss a total computable function. -/
theorem repaired {F : ℕ → ℕ → ℕ} (hF : Computable₂ F) :
    (Computable₂ (repair F) ∧ Set.range (repair F) = insert (diag F) (Set.range F) ∧
      ∃ g : ℕ → ℕ, Computable g ∧ g ∉ Set.range (repair F)) ∧
    ((∀ i e n, G F (Nat.pair i e) n = rep F i e n) ∧ Computable₂ (G F) ∧
      Set.range (G F) = ⋃ i, Set.range (rep F i) ∧
      Computable (fun n => G F n n + 1) ∧ (fun n => G F n n + 1) ∉ Set.range (G F)) :=
  ⟨⟨repair_computable hF, repair_range F, _, misses (repair_computable hF)⟩,
    fun i e n => by simp [G], G_computable hF, G_range F, misses (G_computable hF)⟩

end Arche.Lessons.Next.N13Machines.TotalLanguage
