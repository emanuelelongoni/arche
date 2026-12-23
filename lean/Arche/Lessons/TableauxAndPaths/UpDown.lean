import Mathlib
import Arche.Lessons.TableauxAndPaths.Tableaux

namespace Arche.Lessons.TableauxAndPaths.UpDown
open Arche.Lessons.TableauxAndPaths.Tableaux YoungDiagram Finset
variable {n : ℕ}

noncomputable section
open Classical
abbrev Upper (b c : Shape n) := {d : Shape (n+1) // Inc 1 b.val d.val ∧ Inc 1 c.val d.val}
abbrev Lower (b c : Shape n) := {a : Shape (n-1) // Inc 1 a.val b.val ∧ Inc 1 a.val c.val}
abbrev Inputs (b c : Shape n) := Lower b c ⊕ PLift (b = c)

section
variable {b c : Shape n}
def before : Inputs b c → Y
  | .inl a => a.val.val
  | .inr _ => b.val
def flag : Inputs b c → ℕ
  | .inl _ => 0
  | .inr _ => 1

lemma inputs (x : Inputs b c) :
    Edge (before x) b.val ∧ Edge (before x) c.val ∧
    flag x ≤ 1 ∧ (flag x = 1 → before x = b.val ∧ before x = c.val) := by
  cases x with
  | inl a => exact ⟨a.property.1.1,a.property.2.1,by simp [flag],by simp [flag]⟩
  | inr e =>
    obtain ⟨rfl⟩ := e
    exact ⟨same _,same _,le_rfl,fun _ => ⟨rfl,rfl⟩⟩

lemma upChoice (x : Inputs b c) : ∃ d : Upper b c,
    Cell (before x) b.val c.val d.val.val (flag x) := by
  obtain ⟨h,g,k,r⟩ := inputs x
  obtain ⟨d,t,l,u⟩ := forward h g _ k r
  have count := balance t
  have e : sz d = n+1 := by
    have hb := b.property
    have hc := c.property
    cases x with
    | inl a =>
      have := a.property.1.2
      simp only [before,flag] at count
      omega
    | inr z =>
      simp only [before,flag] at count
      omega
  exact ⟨⟨⟨d,e⟩,⟨l,by rw [e,b.property]⟩,u,by rw [e,c.property]⟩,t⟩

def up (x : Inputs b c) := (upChoice x).choose

lemma marked {a r s d : Y} {k : ℕ} (h : Cell a r s d k) :
    k = 0 ∨ (k = 1 ∧ a = r ∧ r = s) := by cases h <;> simp

lemma downChoice (d : Upper b c) : ∃ x : Inputs b c, up x = d := by
  obtain ⟨a,m,t,h,g⟩ := backward d.property.1.1 d.property.2.1
  have count := balance t
  have hd := d.val.property
  have hb := b.property
  have hc := c.property
  rcases marked t with rfl | ⟨rfl,rfl,e⟩
  · let x : Inputs b c := .inl ⟨⟨a,by omega⟩,⟨h,by change sz b.val = sz a + 1; omega⟩,g,by change sz c.val = sz a + 1; omega⟩
    exact ⟨x,Subtype.ext (Subtype.ext (det (upChoice x).choose_spec t))⟩
  · let x : Inputs b c := .inr ⟨Subtype.ext e⟩
    exact ⟨x,Subtype.ext (Subtype.ext (det (upChoice x).choose_spec t))⟩

lemma uniqueUp : Function.Injective (up (b := b) (c := c)) := by
  intro x y e
  have q : Cell (before x) b.val c.val (up x).val.val (flag x) := (upChoice x).choose_spec
  rw [e] at q
  obtain ⟨r,s⟩ := revDet q (upChoice y).choose_spec
  cases x <;> cases y <;> simp [flag,before] at r s ⊢
  exact Subtype.ext (Subtype.ext r)

  exact Subsingleton.elim _ _

end
variable {m : ℕ}
def entry (a : Shape m) (d : Shape n) : ℕ := if Inc 1 a.val d.val then 1 else 0

/-- A positive part is represented once, however often its length occurs. -/
abbrev Part (b : Shape n) := {p : ℕ // 0 < p ∧ ∃ i, b.val.rowLen i = p}

lemma endRow {b : Shape n} (a : Lower b b) : ∃ i, AddRow a.val.val b.val i := by
  apply strictRow a.property.1.1
  intro e
  have t := a.property.1.2
  rw [e] at t
  omega

lemma dropAt {a b : Y} {i : ℕ} (h : AddRow a b i) : b.rowLen (i+1) < b.rowLen i := by
  have := a.rowLen_anti i (i+1) (by omega)
  simp [(addFacts h).2.2]
  omega

def partOf {b : Shape n} (a : Lower b b) : Part b :=
  ⟨b.val.rowLen (endRow a).choose,by
    have := dropAt (endRow a).choose_spec
    omega,_,rfl⟩

lemma distinct {b : Shape n} : Function.Injective (partOf (b := b)) := by
  intro a c h
  have e : b.val.rowLen (endRow a).choose = b.val.rowLen (endRow c).choose :=
    congrArg Subtype.val h
  have q := (endRow a).choose_spec
  have r := (endRow c).choose_spec
  have sameRow : (endRow a).choose = (endRow c).choose := by
    rcases lt_trichotomy (endRow a).choose (endRow c).choose with l|l|l
    · exact (ne_of_lt (lt_of_le_of_lt (b.val.rowLen_anti _ _ l) (dropAt q)) e.symm).elim
    · exact l
    · exact (ne_of_lt (lt_of_le_of_lt (b.val.rowLen_anti _ _ l) (dropAt r)) e).elim
  rw [sameRow] at q
  exact Subtype.ext (Subtype.ext (prevUnique q r))

lemma allParts {b : Shape n} : Function.Surjective (partOf (b := b)) := by
  rintro ⟨p,hp,i,hi⟩
  have bound : ∀ k, b.val.rowLen k = p → k < n := by
    intro k e
    have h : (k,0) ∈ b.val.cells := mem_iff_lt_rowLen.mpr (by omega)
    exact mem_range.mp (mem_product.mp (bounded b.val b.property.le h)).1
  let rows := (range n).filter (fun k => b.val.rowLen k = p)
  have ne : rows.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (bound i hi),hi⟩⟩
  let j := rows.max' ne
  have hj : b.val.rowLen j = p := (mem_filter.mp (max'_mem rows ne)).2
  have drop : b.val.rowLen (j+1) < b.val.rowLen j := by
    have le := b.val.rowLen_anti j (j+1) (by omega)
    by_contra! h
    have e := (le.antisymm h).trans hj
    have : j+1 ≤ j := le_max' rows _ (mem_filter.mpr ⟨mem_range.mpr (bound _ e),e⟩)
    omega
  obtain ⟨a,t⟩ := shrink b.val j drop
  have count := (addFacts t).2.1
  have := b.property
  have inc : Inc 1 a b.val := ⟨addEdge t,count⟩
  let x : Lower b b := ⟨⟨a,by omega⟩,inc,inc⟩
  refine ⟨x,Subtype.ext ?_⟩
  change b.val.rowLen (endRow x).choose = p
  rw [rowUnique (endRow x).choose_spec t,hj]

def parts (b : Shape n) : Lower b b ≃ Part b :=
  Equiv.ofBijective partOf ⟨distinct,allParts⟩

-- Unequal endpoints force intersection and union. At equal endpoints the
-- last row of each block of equal positive parts is paired with the next
-- addable row. The first row accounts for the extra summand.
lemma commEntry (b c : Shape n) :
    ∑ d : Shape (n+1), entry b d * entry c d =
      (∑ a : Shape (n-1), entry a b * entry a c) + if b = c then 1 else 0 := by
  let e : Inputs b c ≃ Upper b c := Equiv.ofBijective up ⟨uniqueUp,downChoice⟩
  have count := (Fintype.card_congr e).symm
  unfold Inputs Upper Lower at count
  rw [Fintype.card_sum,Fintype.card_subtype,Fintype.card_subtype] at count
  have diag : Fintype.card (PLift (b = c)) = if b = c then 1 else 0 := by
    by_cases h : b = c
    · rw [ite_eq_left h,Fintype.card_eq_one_iff]; exact ⟨⟨h⟩,fun _ => Subsingleton.elim _ _⟩
    · rw [ite_eq_right h,Fintype.card_eq_zero_iff]; exact ⟨fun z => h z.down⟩
  rw [diag] at count
  by_cases sameShape : b = c
  · subst c
    let _ : Fintype (Part b) := Fintype.ofEquiv _ (parts b)
    have remove := Fintype.card_congr (parts b)
    unfold Lower at remove
    rw [Fintype.card_subtype] at remove
    have add := count.trans (congrArg (fun r => r + if b = b then 1 else 0) remove)
    simp only [entry,ite_mul,one_mul,zero_mul,← ite_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [add,remove]
    simp
  simp only [entry,ite_mul,one_mul,zero_mul,← ite_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact count

def U (x : Shape n → ℕ) (d : Shape (n+1)) := ∑ b, entry b d * x b
def D (x : Shape m → ℕ) (a : Shape n) := ∑ c, entry a c * x c

lemma commute (x : Shape n → ℕ) (b : Shape n) :
    D (U x) b = (∑ a : Shape (n-1), entry a b * D x a) + x b := by
  unfold D U
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,commEntry,add_mul,sum_mul]
  rw [sum_add_distrib,sum_comm (s := (univ : Finset (Shape n))) (t := (univ : Finset (Shape (n-1))))]
  simp

def power : (n : ℕ) → Shape n → ℕ
  | 0 => fun _ => 1
  | k+1 => U (power k)

lemma peel (b : Shape n) : D (power (n+1)) b = (n+1) * power n b := by
  induction n with
  | zero =>
    change D (U (power 0)) b = _
    rw [commute]
    have z (a : Shape 0) : entry a b = 0 := by
      have ne : ¬ Inc 1 a.val b.val := by
        intro h
        have := h.2
        rw [a.property,b.property] at this
        contradiction
      simp [entry,ne]
    simp [z]
  | succ k ih =>
    change D (U (power (k+1))) b = _
    rw [commute]
    change (∑ a : Shape k, entry a b * D (power (k+1)) a) + power (k+1) b = _
    simp_rw [ih,← mul_assoc,mul_comm _ (k+1),mul_assoc,← mul_sum]
    rw [add_mul (k+1) 1,one_mul]; rfl

lemma adjoint (x : Shape n → ℕ) (y : Shape (n+1) → ℕ) :
    ∑ d, U x d * y d = ∑ b, x b * D y b := by
  simp only [U,D,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

instance emptyShape : Unique (Shape 0) where
  default := ⟨⊥,rfl⟩
  uniq a := Subtype.ext (eqSz bot_le (show sz a.val ≤ 0 from a.property.le)).symm

lemma repeated (n : ℕ) : ∑ b, power n b * power n b = n.factorial := by
  induction n with
  | zero => simp [power]
  | succ k ih =>
    change ∑ d, U (power k) d * power (k+1) d = _
    rw [adjoint,Nat.factorial_succ,← ih,mul_sum]
    exact sum_congr rfl fun b _ => by rw [peel]; ring


abbrev Preds (d : Shape (n+1)) := {a : Shape n // Inc 1 a.val d.val}
abbrev Short (d : Shape (n+1)) := Σ a : Preds d, Tab a.val

variable {d : Shape (n+1)}
def append (p : Short d) : Tab d := by
  let x := fun i => if i ≤ n then p.2.val i else d.val
  refine ⟨x,⟨by simp [x,p.2.property.1.1],?_⟩,fun i hi => by simp [x,show ¬i ≤ n by omega]⟩
  intro i hi
  by_cases h : i < n
  · simpa only [x,ite_eq_left h.le,ite_eq_left (show i+1 ≤ n from h)] using p.2.property.1.2 i h
  have e : i = n := by omega
  subst i
  simp [x,p.2.property.2 n le_rfl,p.1.property]

lemma shortInj : Function.Injective (append (d := d)) := by
  rintro ⟨a,t⟩ ⟨b,u⟩ h
  have e : ∀ i ≤ n, t.val i = u.val i := by
    intro i hi
    simpa [append,hi] using congrArg (fun z : Tab d => z.val i) h
  have eq : a = b := Subtype.ext (Subtype.ext ((t.property.2 n le_rfl).symm.trans
    ((e n le_rfl).trans (u.property.2 n le_rfl))))
  subst b
  rw [tabExt e]

lemma shortSurj : Function.Surjective (append (d := d)) := by
  intro t
  have last := t.property.1.2 n (by omega)
  rw [t.property.2 _ le_rfl] at last
  let a : Preds d := ⟨⟨t.val n,sizeChain t.property.1 n (by omega)⟩,last⟩
  have chain : Chain n t.val := ⟨t.property.1.1,fun i hi => t.property.1.2 i (by omega)⟩
  let u := closeChain (a := a.val) _ chain rfl
  refine ⟨⟨a,u⟩,tabExt ?_⟩
  intro i hi
  by_cases l : i ≤ n
  · simp [append,u,closeChain,l]
  simp [append,l,t.property.2 i (by omega)]

lemma chains (a : Shape n) : power n a = f a := by
  induction n with
  | zero =>
    have u : Unique (Tab a) :=
      ⟨⟨⟨fun _ => a.val,⟨(eqSz bot_le (show sz a.val ≤ 0 from a.property.le)).symm,
        by omega⟩,fun _ _ => rfl⟩⟩,fun t => tabExt (fun i _ => t.property.2 i (by omega))⟩
    simp [power,f]
  | succ k ih =>
    let e : Short a ≃ Tab a := Equiv.ofBijective append ⟨shortInj,shortSurj⟩
    change U (power k) a = Fintype.card (Tab a)
    rw [← Fintype.card_congr e]
    unfold Short U
    rw [Fintype.card_sigma]
    simp only [ih,entry,ite_mul,one_mul,zero_mul,← sum_filter]
    exact sum_subtype _ (by simp) f

/-- comb.tableaux.square-sum.proof-by-up-and-down. On each grade use the
incidence matrix and its transpose, commute once, then iterate on the empty shape. -/
theorem squareSum (n : ℕ) : ∑ a : Shape n, f a ^ 2 = n.factorial := by
  have factorial := repeated n
  simpa only [chains,pow_two] using factorial

end
end Arche.Lessons.TableauxAndPaths.UpDown
