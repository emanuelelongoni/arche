import Arche.Lessons.TableauxAndPaths.SchurDefinition
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Data.Fin.Tuple.Sort

/-! Schur polynomials are symmetric: the exchange of Bender and Knuth. Then one row and one column. -/

namespace Arche.Lessons.TableauxAndPaths.Schur
open MvPolynomial Finset SchurDefinition
open scoped Classical

section Exchange
variable {lam : YoungDiagram} (T : SemistandardYoungTableau lam) (t : ℕ)

/-- The box `(i, c)` contains `t` or `t+1`. -/
def Two (i c : ℕ) := T i c = t ∨ T i c = t+1

/-- The other one of the two numbers stands directly below or directly above. -/
def Bound (i c : ℕ) :=
  (T i c = t ∧ (i+1, c) ∈ lam ∧ T (i+1) c = t+1) ∨ (T i c = t+1 ∧ ∃ k, i = k+1 ∧ T k c = t)

def Free (i c : ℕ) := (i, c) ∈ lam ∧ Two T t i c ∧ ¬ Bound T t i c

variable {T t} {i c d k : ℕ}

/-- Step 1. In the column of a free entry the numbers above are smaller than `t`. -/
lemma above (h : Free T t i c) (lt : k < i) : T k c < t := by
  obtain ⟨hm, two, nb⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  have a := T.col_strict (show j < j+1 by omega) hm
  have b := T.col_weak (show k ≤ j by omega) (lam.up_left_mem (by omega) le_rfl hm)
  rcases two with e | e
  · omega
  · have : T j c ≠ t := fun g => nb (Or.inr ⟨e, j, rfl, g⟩)
    omega

/-- Step 1. The numbers below are greater than `t+1`. -/
lemma below (h : Free T t i c) (lt : i < k) (hk : (k, c) ∈ lam) : t+1 < T k c := by
  obtain ⟨hm, two, nb⟩ := h
  have hm' := lam.up_left_mem (show i+1 ≤ k by omega) le_rfl hk
  have a := T.col_strict (show i < i+1 by omega) hm'
  have b := T.col_weak (show i+1 ≤ k by omega) hk
  rcases two with e | e
  · have : T (i+1) c ≠ t+1 := fun g => nb (Or.inl ⟨e, hm', g⟩)
    omega
  · omega

/-- Step 1. An entry is free exactly when it is the only `t` or `t+1` of its column. -/
lemma free_iff : Free T t i c ↔
    (i, c) ∈ lam ∧ Two T t i c ∧ ∀ k, k ≠ i → (k, c) ∈ lam → ¬ Two T t k c := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, fun k ne hk two => ?_⟩
    unfold Two at two
    rcases lt_or_gt_of_ne ne with lt | lt
    · have := above h lt; omega
    · have := below h lt hk; omega
  · rintro ⟨hm, two, alone⟩
    refine ⟨hm, two, ?_⟩
    rintro (⟨_, hk, e⟩ | ⟨_, k, rfl, e⟩)
    · exact alone _ (by omega) hk (Or.inr e)
    · exact alone _ (by omega) (lam.up_left_mem (by omega) le_rfl hm) (Or.inl e)

/-- Step 1. If an entry `t` has a `t+1` below it, so has each earlier `t` of the row. -/
lemma bound_left (le : c ≤ d) (hc : T i c = t) (hd : T i d = t) (hb : Bound T t i d) :
    Bound T t i c := by
  rcases hb with ⟨_, hm, e⟩ | ⟨e, _⟩
  · have hm' := lam.up_left_mem le_rfl le hm
    have a := T.col_strict (show i < i+1 by omega) hm'
    have b := T.row_weak_of_le le hm
    exact Or.inl ⟨hc, hm', by omega⟩
  · omega

/-- Step 1. If an entry `t+1` has a `t` above it, so has each later `t+1` of the row. -/
lemma bound_right (le : c ≤ d) (hc : T i c = t+1) (hm : (i, d) ∈ lam) (hd : T i d = t+1)
    (hb : Bound T t i c) : Bound T t i d := by
  rcases hb with ⟨e, _⟩ | ⟨_, k, rfl, e⟩
  · omega
  · have a := T.col_strict (show k < k+1 by omega) hm
    have b := T.row_weak_of_le le (lam.up_left_mem (show k ≤ k+1 by omega) le_rfl hm)
    exact Or.inr ⟨hd, k, rfl, by omega⟩

/-- Step 1. The free entries of a row stand in neighbouring boxes. -/
lemma neighbours {e : ℕ} (hc : Free T t i c) (he : Free T t i e) (cd : c ≤ d) (de : d ≤ e) :
    Free T t i d := by
  have hd := lam.up_left_mem le_rfl de he.1
  have a := T.row_weak_of_le cd hd
  have b := T.row_weak_of_le de he.1
  have p := hc.2.1
  have q := he.2.1
  unfold Two at p q
  have two : Two T t i d := by unfold Two; omega
  refine ⟨hd, two, fun nb => ?_⟩
  rcases two with x | x
  · exact hc.2.2 (bound_left cd (by omega) x nb)
  · exact he.2.2 (bound_right de x he.1 (by omega) nb)

variable (T t)
noncomputable def first (i : ℕ) := sInf {c | Free T t i c}
noncomputable def last (i : ℕ) := sSup {c | Free T t i c}
/-- The place of a free entry, counted from the other end of the free entries of its row. -/
noncomputable def mirror (i c : ℕ) := first T t i + last T t i - c
variable {T t}

lemma ends (h : Free T t i c) : Free T t i (first T t i) ∧ Free T t i (last T t i) ∧
    first T t i ≤ c ∧ c ≤ last T t i := by
  have bd : BddAbove {c | Free T t i c} :=
    ⟨lam.rowLen i, fun c hc => (YoungDiagram.mem_iff_lt_rowLen.mp hc.1).le⟩
  have a : first T t i ∈ {c | Free T t i c} := Nat.sInf_mem ⟨c, h⟩
  have b : last T t i ∈ {c | Free T t i c} := Nat.sSup_mem ⟨c, h⟩ bd
  exact ⟨a, b, Nat.sInf_le h, le_csSup bd h⟩

lemma mirror_free (h : Free T t i c) : Free T t i (mirror T t i c) := by
  obtain ⟨a, b, x, y⟩ := ends h
  unfold mirror
  exact neighbours a b (by omega) (by omega)

lemma mirror_mirror (h : Free T t i c) : mirror T t i (mirror T t i c) = c := by
  obtain ⟨a, b, x, y⟩ := ends h
  unfold mirror
  omega

variable (t) in
/-- `t` and `t+1` are exchanged. -/
def other (x : ℕ) := if x = t then t+1 else if x = t+1 then t else x

lemma other_other (x : ℕ) : other t (other t x) = x := by unfold other; split_ifs <;> omega

variable (T t)
/-- Step 2. `a` free entries `t` and then `b` free entries `t+1` become `b` entries `t` and then `a`
entries `t+1`: read the free part from the other end and exchange the two numbers. -/
noncomputable def new (i c : ℕ) :=
  if Free T t i c then other t (T i (mirror T t i c)) else T i c
variable {T t}

lemma new_two (h : Free T t i c) : new T t i c = t ∨ new T t i c = t+1 := by
  have := (mirror_free h).2.1
  unfold Two at this
  rw [new, ite_eq_left h]
  unfold other
  split_ifs <;> omega

lemma new_mirror (h : Free T t i c) : new T t i (mirror T t i c) = other t (T i c) := by
  rw [new, ite_eq_left (mirror_free h), mirror_mirror h]

/-- Step 2. In each row the free part had `a` entries `t` and `b` entries `t+1`; afterwards it has
`b` entries `t` and `a` entries `t+1` (in this order, by `new_row`). -/
lemma free_counts (x : ℕ) :
    #{c ∈ range (lam.rowLen i) | Free T t i c ∧ new T t i c = other t x} =
      #{c ∈ range (lam.rowLen i) | Free T t i c ∧ T i c = x} := by
  have inside : ∀ {c}, Free T t i c → c ∈ range (lam.rowLen i) :=
    fun h => mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp h.1)
  refine card_bij' (fun c _ => mirror T t i c) (fun c _ => mirror T t i c) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨-, h, e⟩ := mem_filter.mp hc
    rw [new, ite_eq_left h] at e
    have := congrArg (other t) e
    rw [other_other, other_other] at this
    exact mem_filter.mpr ⟨inside (mirror_free h), mirror_free h, this⟩
  · intro c hc
    obtain ⟨-, h, e⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨inside (mirror_free h), mirror_free h, by rw [new_mirror h, e]⟩
  · intro c hc
    exact mirror_mirror (mem_filter.mp hc).2.1
  · intro c hc
    exact mirror_mirror (mem_filter.mp hc).2.1

/-- Step 2. The rows still do not decrease. -/
lemma new_row (lt : c < d) (hd : (i, d) ∈ lam) : new T t i c ≤ new T t i d := by
  have le := T.row_weak lt hd
  by_cases fc : Free T t i c <;> by_cases fd : Free T t i d
  · obtain ⟨-, -, x, y⟩ := ends fc
    obtain ⟨-, -, u, v⟩ := ends fd
    have r := T.row_weak_of_le (show mirror T t i d ≤ mirror T t i c by unfold mirror; omega)
      (mirror_free fc).1
    have p := (mirror_free fc).2.1
    have q := (mirror_free fd).2.1
    unfold Two at p q
    rw [new, new, ite_eq_left fc, ite_eq_left fd]
    unfold other
    split_ifs <;> omega
  · have n := new_two fc
    have p := fc.2.1
    unfold Two at p
    have : T i d ≠ t := fun e => fd ⟨hd, Or.inl e,
      fun nb => fc.2.2 (bound_left lt.le (by omega) e nb)⟩
    rw [show new T t i d = T i d from ite_eq_right fd]
    omega
  · have n := new_two fd
    have p := fd.2.1
    unfold Two at p
    have hc := lam.up_left_mem le_rfl lt.le hd
    have : T i c ≠ t+1 := fun e => fc ⟨hc, Or.inr e,
      fun nb => fd.2.2 (bound_right lt.le e hd (by omega) nb)⟩
    rw [show new T t i c = T i c from ite_eq_right fc]
    omega
  · rwa [new, new, ite_eq_right fc, ite_eq_right fd]

/-- Step 2. The columns stay strictly increasing. -/
lemma new_col (lt : i < k) (hk : (k, c) ∈ lam) : new T t i c < new T t k c := by
  by_cases fi : Free T t i c
  · have := below fi lt hk
    have fk : ¬ Free T t k c := fun h => by have := h.2.1; unfold Two at this; omega
    have := new_two fi
    rw [show new T t k c = T k c from ite_eq_right fk]
    omega
  · rw [show new T t i c = T i c from ite_eq_right fi]
    by_cases fk : Free T t k c
    · have := above fk lt
      have := new_two fk
      omega
    · rw [show new T t k c = T k c from ite_eq_right fk]
      exact T.col_strict lt hk

variable (T t)
noncomputable def exchange : SemistandardYoungTableau lam where
  entry := new T t
  row_weak' := new_row
  col_strict' := new_col
  zeros' h := by rw [new, ite_eq_right (fun f => h f.1)]; exact T.zeros h
variable {T t}

lemma exchange_apply : exchange T t i c = new T t i c := rfl

lemma two_iff : Two (exchange T t) t i c ↔ Two T t i c := by
  unfold Two
  rw [exchange_apply]
  by_cases h : Free T t i c
  · exact iff_of_true (new_two h) h.2.1
  · rw [show new T t i c = T i c from ite_eq_right h]

/-- Step 2. The same entries are free afterwards. -/
lemma free_exchange : Free (exchange T t) t i c ↔ Free T t i c := by
  simp only [free_iff, two_iff]

/-- Step 2. The same operation leads back. -/
lemma exchange_exchange : exchange (exchange T t) t = T := by
  ext i c
  have m : mirror (exchange T t) t i c = mirror T t i c := by
    simp only [mirror, first, last, free_exchange]
  rw [exchange_apply, new]
  by_cases h : Free T t i c
  · rw [ite_eq_left (free_exchange.mpr h), m, exchange_apply, new, ite_eq_left (mirror_free h),
      mirror_mirror h, other_other]
  · rw [ite_eq_right (mt free_exchange.mp h), exchange_apply, new, ite_eq_right h]

variable (T t)
/-- Free boxes are paired by `mirror`, bound boxes with their partner in the column. -/
noncomputable def partner (b : ℕ × ℕ) : ℕ × ℕ :=
  if Free T t b.1 b.2 then (b.1, mirror T t b.1 b.2)
  else if T b.1 b.2 = t ∧ Bound T t b.1 b.2 then (b.1+1, b.2)
  else if T b.1 b.2 = t+1 ∧ Bound T t b.1 b.2 then (b.1-1, b.2) else b
variable {T t}

/-- Step 2. The bound entries come in pairs. -/
lemma partner_spec {b : ℕ × ℕ} (hb : b ∈ lam) :
    partner T t b ∈ lam ∧ partner T t (partner T t b) = b ∧
      new T t b.1 b.2 = other t (T (partner T t b).1 (partner T t b).2) := by
  obtain ⟨i, c⟩ := b
  by_cases f : Free T t i c
  · have e : partner T t (i, c) = (i, mirror T t i c) := ite_eq_left f
    rw [e]
    refine ⟨(mirror_free f).1, ?_, ite_eq_left f⟩
    rw [show partner T t (i, mirror T t i c) = _ from ite_eq_left (mirror_free f),
      mirror_mirror f]
  have n : new T t i c = T i c := ite_eq_right f
  by_cases bd : Bound T t i c
  · rcases id bd with ⟨x, hm, y⟩ | ⟨x, k, rfl, y⟩
    · have bd' : Bound T t (i+1) c := Or.inr ⟨y, i, rfl, x⟩
      have f' : ¬ Free T t (i+1) c := fun h => h.2.2 bd'
      have e : partner T t (i, c) = (i+1, c) := by simp [partner, f, bd, x]
      rw [e]
      refine ⟨hm, by simp [partner, f', bd', y], ?_⟩
      simp [n, x, y, other]
    · have hm := lam.up_left_mem (show k ≤ k+1 by omega) le_rfl hb
      have bd' : Bound T t k c := Or.inl ⟨y, hb, x⟩
      have f' : ¬ Free T t k c := fun h => h.2.2 bd'
      have e : partner T t (k+1, c) = (k, c) := by simp [partner, f, bd, x]
      rw [e]
      refine ⟨hm, by simp [partner, f', bd', y], ?_⟩
      simp [n, x, y, other]
  · have e : partner T t (i, c) = (i, c) := by simp [partner, f, bd]
    have two : ¬ Two T t i c := fun h => f ⟨hb, h, bd⟩
    unfold Two at two
    rw [e]
    refine ⟨hb, e, ?_⟩
    simp only [n, other]
    split_ifs <;> omega

end Exchange

variable {lam : YoungDiagram} {m : ℕ}

/-- The exchange, for tableaux with entries in `{0, …, m-1}`. -/
noncomputable def swapTableau (t : ℕ) (ht : t+1 < m) (T : Tableau lam m) : Tableau lam m :=
  ⟨exchange T.val t, by
    intro i j h
    rw [exchange_apply]
    by_cases f : Free T.val t i j
    · have := new_two f; omega
    · rw [show new T.val t i j = _ from ite_eq_right f]; exact T.property i j h⟩

lemma swapTableau_involutive (t : ℕ) (ht : t+1 < m) :
    Function.Involutive (swapTableau (lam := lam) t ht) :=
  fun _ => Subtype.ext exchange_exchange

noncomputable def partnerCell (t : ℕ) (T : Tableau lam m) : Equiv.Perm lam.cells :=
  Function.Involutive.toPerm
    (fun b => ⟨partner T.val t b, (partner_spec b.property).1⟩)
    (fun b => Subtype.ext (partner_spec b.property).2.1)

lemma entry_swap (t : ℕ) (ht : t+1 < m) (T : Tableau lam m) (b : lam.cells) :
    (swapTableau t ht T).entry b =
      Equiv.swap ⟨t, by omega⟩ ⟨t+1, ht⟩ (T.entry (partnerCell t T b)) := by
  apply Fin.ext
  change new T.val t _ _ = _
  rw [(partner_spec b.property).2.2]
  change other t ((T.entry (partnerCell t T b) : Fin m) : ℕ) = _
  generalize T.entry (partnerCell t T b) = x
  simp only [other, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

/-- Step 2. The numbers of all entries `t` and `t+1` are exchanged. -/
lemma counts (t : ℕ) (ht : t+1 < m) (T : Tableau lam m) (x : Fin m) :
    #{b | (swapTableau t ht T).entry b = x} =
      #{b | T.entry b = Equiv.swap ⟨t, by omega⟩ ⟨t+1, ht⟩ x} := by
  apply card_equiv (partnerCell t T)
  intro b
  simp only [mem_filter, mem_univ, true_and, entry_swap]
  exact Equiv.swap_apply_eq_iff

lemma monomial_swap (R : Type*) [CommSemiring R] (t : ℕ) (ht : t+1 < m) (T : Tableau lam m) :
    monomialOf R (swapTableau t ht T) =
      rename (Equiv.swap ⟨t, by omega⟩ ⟨t+1, ht⟩) (monomialOf R T) := by
  simp only [monomialOf, map_prod, rename_X, entry_swap]
  exact Equiv.prod_comp (partnerCell t T)
    (fun b => (X (Equiv.swap (⟨t, by omega⟩ : Fin m) ⟨t+1, ht⟩ (T.entry b)) : MvPolynomial _ R))

/-- Step 2. `s_λ` is invariant under the exchange of two neighbouring variables. -/
lemma schur_swap (R : Type*) [CommSemiring R] (t : ℕ) (ht : t+1 < m) :
    rename (Equiv.swap ⟨t, by omega⟩ ⟨t+1, ht⟩) (schur R lam m) = schur R lam m := by
  simp only [schur, map_sum, ← monomial_swap]
  exact Equiv.sum_comp (swapTableau_involutive t ht).toPerm (monomialOf R)

/-- These exchanges generate all permutations of the variables. -/
theorem symmetric (R : Type*) [CommSemiring R] (lam : YoungDiagram) (m : ℕ) :
    (schur R lam m).IsSymmetric := by
  intro e
  cases m with
  | zero => rw [Subsingleton.elim e (Equiv.refl _)]; simp
  | succ m =>
    have he : e ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction he using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact schur_swap R i.val (by omega)
    | one => simp
    | mul x y _ _ hx hy =>
      rw [Equiv.Perm.coe_mul, ← rename_rename, hy, hx]

/-! One row and one column. -/

/-- The partition `(k)`. -/
def row (k : ℕ) : YoungDiagram where
  cells := {0} ×ˢ range k
  isLowerSet := by
    rintro ⟨i, c⟩ ⟨j, d⟩ ⟨a, b⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_singleton, mem_range] at h ⊢
    dsimp at a b
    omega

/-- A single column with `k` boxes. -/
def column (k : ℕ) : YoungDiagram where
  cells := range k ×ˢ {0}
  isLowerSet := by
    rintro ⟨i, c⟩ ⟨j, d⟩ ⟨a, b⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_singleton, mem_range] at h ⊢
    dsimp at a b
    omega

def rowCell (k : ℕ) : Fin k ≃ (row k).cells where
  toFun i := ⟨(0, i), by simp [row]⟩
  invFun b := ⟨b.val.2, by exact mem_range.mp (mem_product.mp b.property).2⟩
  left_inv _ := rfl
  right_inv b := Subtype.ext
    (Prod.ext (mem_singleton.mp (mem_product.mp b.property).1).symm rfl)

def columnCell (k : ℕ) : Fin k ≃ (column k).cells where
  toFun i := ⟨(i, 0), by simp [column]⟩
  invFun b := ⟨b.val.1, by exact mem_range.mp (mem_product.mp b.property).1⟩
  left_inv _ := rfl
  right_inv b := Subtype.ext
    (Prod.ext rfl (mem_singleton.mp (mem_product.mp b.property).2).symm)

variable {k : ℕ}

lemma row_monotone (T : Tableau (row k) m) : Monotone (T.entry ∘ rowCell k) := by
  intro i j h
  exact T.val.row_weak_of_le (i := 0) h ((YoungDiagram.mem_cells _).mp (rowCell k j).property)

lemma column_strictMono (T : Tableau (column k) m) : StrictMono (T.entry ∘ columnCell k) := by
  intro i j h
  exact T.val.col_strict (j := 0) h ((YoungDiagram.mem_cells _).mp (columnCell k j).property)

/-- A tableau with one row is a sequence that does not decrease. -/
noncomputable def rowEquiv (k m : ℕ) :
    Tableau (row k) m ≃ {f : Fin k → Fin m // Monotone f} :=
  Equiv.ofBijective (fun T => ⟨T.entry ∘ rowCell k, row_monotone T⟩) (by
    constructor
    · intro T S h
      apply Tableau.entry_injective
      exact (rowCell k).surjective.injective_comp_right (congrArg Subtype.val h)
    · rintro ⟨f, hf⟩
      refine ⟨Tableau.ofEntries (f ∘ (rowCell k).symm) ?_ ?_, Subtype.ext ?_⟩
      · intro i c d hc hd lt
        exact hf (show _ ≤ _ from lt.le)
      · intro i k c hi hk lt
        simp [row] at hi hk
        omega
      · funext i
        simp)

/-- A tableau with one column is a strictly increasing sequence. -/
noncomputable def columnEquiv (k m : ℕ) : Tableau (column k) m ≃ (Fin k ↪o Fin m) :=
  Equiv.ofBijective (fun T => OrderEmbedding.ofStrictMono _ (column_strictMono T)) (by
    constructor
    · intro T S h
      apply Tableau.entry_injective
      exact (columnCell k).surjective.injective_comp_right (congrArg (fun f : Fin k ↪o Fin m => ⇑f) h)
    · intro f
      refine ⟨Tableau.ofEntries (f ∘ (columnCell k).symm) ?_ ?_, ?_⟩
      · intro i c d hc hd lt
        simp [column] at hc hd
        omega
      · intro i k c hi hk lt
        exact f.strictMono (show _ < _ from lt)
      · ext i
        simp)

/-- Sequences that do not decrease are the monomials of degree `k`. -/
noncomputable def weakEquiv (k m : ℕ) : {f : Fin k → Fin m // Monotone f} ≃ Sym (Fin m) k :=
  Equiv.ofBijective (fun f => ⟨(List.ofFn f.val : Multiset _), by simp⟩) (by
    constructor
    · intro f g h
      have p := Multiset.coe_eq_coe.mp (congrArg Subtype.val h)
      exact Subtype.ext (List.ofFn_injective
        (p.eq_of_pairwise' f.property.sortedLE_ofFn.pairwise g.property.sortedLE_ofFn.pairwise))
    · rintro ⟨s, hs⟩
      have l : (s.sort (· ≤ ·)).length = k := by rw [Multiset.length_sort, hs]
      subst l
      refine ⟨⟨(s.sort (· ≤ ·)).get, ?_⟩, Subtype.ext ?_⟩
      · exact (s.pairwise_sort (· ≤ ·)).sortedLE.monotone_get
      · simp only [List.ofFn_get]
        exact s.sort_eq _)

/-- For `λ = (k)` the polynomial is the sum `h_k` of all monomials of degree `k`. -/
theorem one_row (R : Type*) [CommSemiring R] (k m : ℕ) :
    schur R (row k) m = hsymm (Fin m) R k := by
  rw [schur, hsymm]
  apply Fintype.sum_equiv ((rowEquiv k m).trans (weakEquiv k m))
  intro T
  rw [monomialOf, ← Equiv.prod_comp (rowCell k)]
  change _ = (Multiset.map X ((List.ofFn (T.entry ∘ rowCell k) : List (Fin m)) : Multiset (Fin m))).prod
  rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

/-- For a single column with `k` boxes it is the elementary symmetric polynomial `e_k`. -/
theorem one_column (R : Type*) [CommSemiring R] (k m : ℕ) :
    schur R (column k) m = esymm (Fin m) R k := by
  rw [schur, esymm, ← sum_coe_sort (powersetCard k univ)]
  apply Fintype.sum_equiv ((columnEquiv k m).trans (Set.powersetCard.ofFinEmbEquiv.trans
    (Equiv.subtypeEquivRight fun s => by simp [Set.powersetCard, mem_powersetCard])))
  intro T
  rw [monomialOf, ← Equiv.prod_comp (columnCell k)]
  exact (prod_map univ (columnEquiv k m T).toEmbedding X).symm

/-- comb.tableaux.schur.proof. `s_λ(x_1, …, x_m) = ∑_T x^T` is symmetric for every partition; for
one row of `k` boxes it is `h_k`, and for one column of `k` boxes it is `e_k`. -/
theorem certificate (R : Type*) [CommSemiring R] (m : ℕ) :
    (∀ lam : YoungDiagram, (schur R lam m).IsSymmetric) ∧
    (∀ k, schur R (row k) m = hsymm (Fin m) R k) ∧
    (∀ k, schur R (column k) m = esymm (Fin m) R k) :=
  ⟨fun lam => symmetric R lam m, fun k => one_row R k m, fun k => one_column R k m⟩

end Arche.Lessons.TableauxAndPaths.Schur
