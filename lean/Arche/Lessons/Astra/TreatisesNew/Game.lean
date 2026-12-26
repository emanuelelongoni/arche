import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Sym.Sym2
import Mathlib.ModelTheory.Order
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.TreatisesNew.Game

open FirstOrder FirstOrder.Language

section
local instance : Language.order.Structure ℝ := orderStructure ℝ
local instance : Language.order.Structure ℚ := orderStructure ℚ
local instance : Language.order.OrderedStructure ℝ := ⟨fun _ => Iff.rfl⟩
local instance : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩

theorem realRat : ElementarilyEquivalent Language.order ℝ ℚ := by
  rw [ElementarilyEquivalent, ← dlo_isComplete.eq_complete_theory,
    ← dlo_isComplete.eq_complete_theory]
end

/- An arbitrary relational vocabulary, including relations of arity zero. -/
variable {R : Type} {ar : R → ℕ} {k n : ℕ}

structure World {R : Type} (ar : R → ℕ) where
  carrier : Type
  rel : ∀ r : R, (Fin (ar r) → carrier) → Prop

abbrev Atom {R : Type} (ar : R → ℕ) (k : ℕ) :=
  (Fin k × Fin k) ⊕ (Σ r : R, Fin (ar r) → Fin k)

def observe (M : World ar) (x : Fin k → M.carrier) : Atom ar k → Prop
  | .inl (i,j) => x i = x j
  | .inr ⟨r,t⟩ => M.rel r (x ∘ t)

/-- The first index bounds quantifier depth, the second is the number of variables.
Finite conjunction (including the empty conjunction), negation and existence suffice. -/
inductive Form {R : Type} (ar : R → ℕ) : ℕ → ℕ → Type
  | atom {n k : ℕ} : Atom ar k → Form ar n k
  | neg {n k : ℕ} : Form ar n k → Form ar n k
  | conj {n k : ℕ} (r : ℕ) : (Fin r → Form ar n k) → Form ar n k
  | ex {n k : ℕ} : Form ar n (k+1) → Form ar (n+1) k

def holds (M : World ar) : ∀ {n k}, Form ar n k → (Fin k → M.carrier) → Prop
  | _, _, .atom t, x => observe M x t
  | _, _, .neg p, x => ¬ holds M p x
  | _, _, .conj _ ps, x => ∀ i, holds M (ps i) x
  | _, _, .ex p, x => ∃ a : M.carrier, holds M p (Fin.cons a x)

def atomic (M N : World ar) (x : Fin k → M.carrier) (y : Fin k → N.carrier) :=
  ∀ t, observe M x t ↔ observe N y t

def win (M N : World ar) : ℕ → ∀ {k}, (Fin k → M.carrier) → (Fin k → N.carrier) → Prop
  | 0, _, x, y => atomic M N x y
  | n+1, _, x, y => atomic M N x y ∧
    (∀ a, ∃ b, win M N n (Fin.cons a x) (Fin.cons b y)) ∧
    (∀ b, ∃ a, win M N n (Fin.cons a x) (Fin.cons b y))

variable {M N : World ar} {x : Fin k → M.carrier} {y : Fin k → N.carrier}

theorem sound (p : Form ar n k) (h : win M N n x y) : holds M p x ↔ holds N p y := by
  induction p with
  | @atom d j t =>
    rw [holds, holds]
    cases d <;> simp only [win] at h
    · exact h t
    · exact h.1 t
  | neg p ih => rw [holds, holds, ih h]
  | conj r ps ih => rw [holds, holds]; exact forall_congr' fun i => ih i h
  | ex p ih =>
    rw [holds, holds]
    rw [win] at h
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := h.2.1 a
      exact ⟨b, (ih hb).mp ha⟩
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha⟩ := h.2.2 b
      exact ⟨a, (ih ha).mpr hb⟩

/-- A recursively constructed finite family of tests, uniform in the structures. -/
def Test {R : Type} (ar : R → ℕ) : ℕ → ℕ → Type
  | 0, k => Atom ar k
  | n+1, k => Atom ar k ⊕ Set (Test ar n (k+1))

instance testFinite (n k : ℕ) [Finite R] : Finite (Test ar n k) := by
  induction n generalizing k with
  | zero => rw [Test]; unfold Atom; infer_instance
  | succ n ih =>
    rw [Test]
    have := ih (k+1)
    unfold Atom
    infer_instance

noncomputable def describe {I : Type} [Finite I] (p : I → Form ar n k) (s : Set I) :
    Form ar n k := by
  classical
  letI := Fintype.ofFinite I
  exact .conj (Fintype.card I) fun j =>
    let i := (Fintype.equivFin I).symm j
    if i ∈ s then p i else .neg (p i)

theorem description {I : Type} [Finite I] (p : I → Form ar n k) (s : Set I) :
    holds M (describe p s) x ↔ ∀ i, holds M (p i) x ↔ i ∈ s := by
  classical
  let := Fintype.ofFinite I
  simp only [describe, holds]
  rw [← (Fintype.equivFin I).forall_congr_right]
  simp only [Equiv.symm_apply_apply]
  apply forall_congr'
  intro i
  split <;> simp_all [holds]

theorem finiteTests [Finite R] (n k : ℕ) :
    ∃ p : Test ar n k → Form ar n k, ∀ (M N : World ar)
      (x : Fin k → M.carrier) (y : Fin k → N.carrier),
      (∀ i, holds M (p i) x ↔ holds N (p i) y) → win M N n x y := by
  induction n generalizing k with
  | zero =>
    rw [Test]
    refine ⟨Form.atom, fun M N x y h => ?_⟩
    simpa [win, atomic, holds] using h
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (k+1)
    rw [Test]
    refine ⟨Sum.elim Form.atom (fun s => Form.ex (describe p s)), fun M N x y h => ?_⟩
    rw [win]
    refine ⟨fun t => ?_, fun a => ?_, fun b => ?_⟩
    · simpa [holds] using h (.inl t)
    · let s := {i | holds M (p i) (Fin.cons a x)}
      have e := h (.inr s)
      simp only [Sum.elim_inr, holds, description] at e
      obtain ⟨b, hb⟩ := e.mp ⟨a, fun _ => Iff.rfl⟩
      exact ⟨b, hp M N _ _ (fun i => (hb i).symm)⟩
    · let s := {i | holds N (p i) (Fin.cons b y)}
      have e := h (.inr s)
      simp only [Sum.elim_inr, holds, description] at e
      obtain ⟨a, ha⟩ := e.mpr ⟨b, fun _ => Iff.rfl⟩
      exact ⟨a, hp M N _ _ ha⟩

theorem gameIff [Finite R] : win M N n x y ↔
    ∀ p : Form ar n k, holds M p x ↔ holds N p y := by
  refine ⟨fun h p => sound p h, fun h => ?_⟩
  obtain ⟨p, hp⟩ := finiteTests (ar := ar) n k
  exact hp M N _ _ fun i => h (p i)

/- Coordinates for finite rows and for one or two consecutive infinite blocks. -/
abbrev Pt := ℤ ×ₗ ℤ
def pt (i j : ℤ) : Pt := toLex (i,j)
def shift (x : Pt) (d : ℤ) : Pt := pt (ofLex x).1 ((ofLex x).2 + d)

@[simp] lemma pt_le {i j u v : ℤ} : pt i j ≤ pt u v ↔ i < u ∨ i = u ∧ j ≤ v :=
  Prod.Lex.le_iff
@[simp] lemma pt_lt {i j u v : ℤ} : pt i j < pt u v ↔ i < u ∨ i = u ∧ j < v :=
  Prod.Lex.lt_iff
@[simp] lemma shift_pt (i j d : ℤ) : shift (pt i j) d = pt i (j+d) := rfl
@[simp] lemma shift_zero (p : Pt) : shift p 0 = p := by simp [shift,pt]
lemma rev (p q : Pt) (d : ℤ) : shift p d ≤ q ↔ ¬ shift q (1-d) ≤ p := by
  simp only [Prod.Lex.le_iff, shift, pt, ofLex_toLex]
  omega
lemma compare (p q : Pt) (d e : ℤ) : shift p d ≤ shift q e ↔ shift p (d-e) ≤ q := by
  simp only [Prod.Lex.le_iff, shift, pt, ofLex_toLex]
  omega
lemma step (p q : Pt) : shift p 1 ≤ q ↔ p < q := by
  rw [rev]
  simp
lemma selfShift (x y : Pt) (d : ℤ) : shift x d ≤ x ↔ shift y d ≤ y := by
  simp [Prod.Lex.le_iff, shift, pt]

def gap {ι : Type} (t : ℤ) (x y : ι → Pt) :=
  ∀ i j d, -t < d → d ≤ t → (shift (x i) d ≤ x j ↔ shift (y i) d ≤ y j)

theorem respond {ι : Type} [Finite ι] {t : ℤ} (ht : 0 < t)
    {x y : ι → Pt} (h : gap (2*t) x y) (a : Pt) (i₀ : ι) (hi : x i₀ ≤ a) :
    ∃ b : Pt, (∃ i d, b = shift (y i) d) ∧
      ∀ i d, -t < d → d ≤ t → (shift (x i) d ≤ a ↔ shift (y i) d ≤ b) := by
  let S : Set (ι × ℤ) := {z | -t < z.2 ∧ z.2 ≤ t ∧ shift (x z.1) z.2 ≤ a}
  have sf : S.Finite := (Set.finite_univ.prod (Set.finite_Ioc (-t) t)).subset
    (fun z hz => ⟨Set.mem_univ _, hz.1, hz.2.1⟩)
  have sne : S.Nonempty := ⟨(i₀,0), neg_neg_of_pos ht, ht.le, by simpa⟩
  obtain ⟨⟨j,e⟩, ⟨he,hE,hj⟩, hm⟩ :=
    Set.exists_max_image S (fun z => shift (y z.1) z.2) sf sne
  refine ⟨shift (y j) e, ⟨j,e,rfl⟩, fun i d hd hD => ⟨fun ha =>
    hm (i,d) ⟨hd,hD,ha⟩, fun hb => ?_⟩⟩
  change -t < e at he
  change e ≤ t at hE
  refine le_trans ?_ hj
  rw [compare] at hb ⊢
  exact (h i j _ (by omega) (by omega)).mpr hb


structure Row (bounded : Bool) where
  α : Type
  pos : α → Pt
  inj : Function.Injective pos
  stop : Pt
  positive : ∀ i, pt 0 0 < pos i
  below : bounded = true → ∀ i, pos i < stop
  enter : ∀ z, pt 0 0 < z → (bounded = true → z < stop) →
    (∃ x d, z = shift x d ∧ (x = pt 0 0 ∨ x = stop ∨ ∃ i, x = pos i)) →
      ∃ i, pos i = z

abbrev binary (_ : Unit) : ℕ := 2
variable {B : Bool}
abbrev line (A : Row B) : World binary :=
  ⟨A.α, fun _ t => A.pos (t 0) ≤ A.pos (t 1)⟩

abbrev Mark (k : ℕ) := Bool ⊕ Fin k
def loc (A : Row B) (x : Fin k → A.α) : Mark k → Pt
  | .inl false => pt 0 0
  | .inl true => A.stop
  | .inr i => A.pos (x i)

variable {A D : Row B} {u : Fin k → A.α} {v : Fin k → D.α}

lemma gap.flip {ι : Type} {t : ℤ} {x y : ι → Pt} (h : gap t x y) : gap t y x :=
  fun i j d hd hD => (h i j d hd hD).symm

lemma gapAtomic {t : ℤ} (ht : 0 < t) (h : gap t (loc A u) (loc D v)) :
    atomic (line A) (line D) u v := by
  have cmp (i j : Fin k) : A.pos (u i) ≤ A.pos (u j) ↔ D.pos (v i) ≤ D.pos (v j) := by
    simpa [loc] using h (.inr i) (.inr j) 0 (by omega) ht.le
  rintro (⟨i,j⟩|⟨_,r⟩)
  · change u i = u j ↔ v i = v j
    rw [← A.inj.eq_iff, ← D.inj.eq_iff, le_antisymm_iff, le_antisymm_iff, cmp, cmp]
  · exact cmp (r 0) (r 1)

def old : Mark k → Mark (k+1) := Sum.map id Fin.succ

@[simp] lemma old_loc (a : A.α) (i : Mark k) :
    loc A (Fin.cons a u) (old i) = loc A u i := by
  rcases i with (_|i)
  · cases ‹Bool› <;> rfl
  · simp [old,loc]

lemma mark_cases (i : Mark (k+1)) : i = .inr 0 ∨ ∃ j, i = old j := by
  rcases i with b|i
  · exact .inr ⟨.inl b, rfl⟩
  · cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ i => exact .inr ⟨.inr i,rfl⟩

lemma move {t : ℤ} (ht : 0 < t) (h : gap (2*t) (loc A u) (loc D v)) (a : A.α) :
    ∃ b : D.α, gap t (loc A (Fin.cons a u)) (loc D (Fin.cons b v)) := by
  obtain ⟨z,⟨j,e,hz⟩,resp⟩ := respond ht h (A.pos a) (.inl false) (A.positive a).le
  have hz0 : pt 0 0 < z := by
    rw [← step]
    exact (resp (.inl false) 1 (by omega) ht).mp ((step _ _).mpr (A.positive a))
  have hz1 (hb : B = true) : z < D.stop := by
    rw [← not_le]
    have r := resp (.inl true) 0 (by omega) ht.le
    simp only [shift_zero,loc] at r
    exact mt r.mpr (not_le.mpr (A.below hb a))
  obtain ⟨b,rfl⟩ := D.enter z hz0 hz1 ⟨loc D v j,e,hz, by
    rcases j with (_|i)
    · cases ‹Bool›
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨v i,rfl⟩)⟩
  refine ⟨b, fun i j d hd hD => ?_⟩
  rcases mark_cases i with rfl | ⟨i,rfl⟩ <;> rcases mark_cases j with rfl | ⟨j,rfl⟩
  · exact selfShift _ _ _
  · rw [old_loc,old_loc,rev,rev (loc D _ _)]
    exact not_congr (resp j _ (by omega) (by omega))
  · rw [old_loc, old_loc]
    exact resp i d hd hD
  · simp only [old_loc]
    exact h i j d (by omega) (by omega)

theorem gapWin (h : gap (2^n) (loc A u) (loc D v)) : win (line A) (line D) n u v := by
  induction n generalizing k with
  | zero => exact gapAtomic (by norm_num) h
  | succ n ih =>
    refine ⟨gapAtomic (by positivity) h, fun a => ?_, fun b => ?_⟩
    · rw [pow_succ'] at h
      obtain ⟨b,hb⟩ := move (by positivity) h a
      exact ⟨b, ih hb⟩
    · rw [pow_succ'] at h
      obtain ⟨a,ha⟩ := move (by positivity) h.flip b
      exact ⟨a, ih ha.flip⟩

def naturals : Row false where
  α := ℕ
  pos i := pt 0 (i+1)
  inj := by intro i j h; simp [pt] at h; exact h
  stop := pt 0 0
  positive := by intro i; simp
  below := by simp
  enter := by
    rintro z hz _ ⟨x,d,rfl, rfl|rfl|⟨i,rfl⟩⟩ <;>
      simp [pt,shift,Prod.Lex.lt_iff] at hz ⊢
    · exact ⟨(d-1).toNat, by omega⟩
    · exact ⟨(d-1).toNat, by omega⟩
    · exact ⟨((i : ℤ)+d).toNat, by omega⟩

def beyond : Row false where
  α := ℕ ⊕ ℤ
  pos := Sum.elim (fun i => pt 0 (i+1)) (fun z => pt 1 z)
  inj := by rintro (i|i) (j|j) <;> simp [pt]
  stop := pt 0 0
  positive := by rintro (i|i) <;> simp
  below := by simp
  enter := by
    rintro z hz _ ⟨x,d,rfl, rfl|rfl|⟨i|i,rfl⟩⟩ <;>
      simp [pt,shift,Prod.Lex.lt_iff] at hz ⊢
    · exact ⟨(d-1).toNat, by omega⟩
    · exact ⟨(d-1).toNat, by omega⟩
    · exact ⟨((i : ℤ)+d).toNat, by omega⟩

abbrev finiteRow (m : ℕ) : Row true where
  α := Fin m
  pos i := pt 0 (i.val+1)
  inj := by intro i j h; simp [pt] at h; exact Fin.ext h
  stop := pt 0 (m+1)
  positive := by intro i; simp
  below := by intro _ i; simp
  enter := by
    rintro z hz ht ⟨x,d,rfl, rfl|rfl|⟨i,rfl⟩⟩ <;>
      specialize ht rfl <;> simp [pt,shift,Prod.Lex.lt_iff] at hz ht ⊢
    · exact ⟨⟨(d-1).toNat, by omega⟩, by simp; omega⟩
    · exact ⟨⟨((m : ℤ)+d).toNat, by omega⟩, by simp; omega⟩
    · exact ⟨⟨((i.val : ℤ)+d).toNat, by omega⟩, by simp; omega⟩

theorem endless (p : Form binary n 0) :
    holds (line naturals) p Fin.elim0 ↔ holds (line beyond) p Fin.elim0 := by
  apply sound p
  apply gapWin
  rintro (a|a) (b|b) d _ _ <;> try exact a.elim0
  · cases a <;> cases b <;> exact Iff.rfl
  · exact b.elim0

theorem longRows {a b : ℕ} (ha : 2^n-1 ≤ a) (hb : 2^n-1 ≤ b) :
    win (line (finiteRow a)) (line (finiteRow b)) n Fin.elim0 Fin.elim0 := by
  apply gapWin
  have ha' : (2 : ℤ)^n ≤ a+1 := by exact_mod_cast (show 2^n ≤ a+1 by omega)
  have hb' : (2 : ℤ)^n ≤ b+1 := by exact_mod_cast (show 2^n ≤ b+1 by omega)
  rintro (i|i) (j|j) d h₁ h₂ <;> try exact i.elim0
  · cases i <;> cases j <;> simp [loc] <;> omega
  · exact j.elim0

theorem noParity (p : Form binary n 0) :
    ¬ ∀ a : ℕ, holds (line (finiteRow a)) p Fin.elim0 ↔ Even a := by
  intro h
  have e := sound p (longRows (n := n) (a := 2^n) (b := 2^n+1) (Nat.sub_le _ _) ((Nat.sub_le _ _).trans (Nat.le_succ _)))
  rw [h,h,Nat.even_add_one] at e
  tauto

lemma winAtomic (h : win M N n x y) : atomic M N x y := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

lemma swapWin (h : win M N n x y) : win N M n y x := by
  induction n generalizing k with
  | zero => exact fun t => (winAtomic h t).symm
  | succ n ih =>
    rw [win] at h ⊢
    exact ⟨fun t => (h.1 t).symm,
      fun b => (h.2.2 b).imp fun _ h' => ih h',
      fun a => (h.2.1 a).imp fun _ h' => ih h'⟩

def coord {a : ℕ} (u : Fin k → Fin a) : Mark k → ℕ
  | .inl false => 0
  | .inl true => a+1
  | .inr i => (u i).val+1

variable {a b : ℕ} {u₁ : Fin k → Fin a} {v₁ : Fin k → Fin b}
@[simp] lemma coord_old (z : Fin a) (i : Mark k) :
    coord (Fin.cons z u₁) (old i) = coord u₁ i := by
  rcases i with (_|i)
  · cases ‹Bool› <;> rfl
  · simp [old,coord]

lemma coord_bound (i : Mark k) : coord u₁ i ≤ a+1 := by
  rcases i with (_|i)
  · cases ‹Bool› <;> simp [coord]
  · simp [coord]

lemma strict (h : win (line (finiteRow a)) (line (finiteRow b)) n u₁ v₁)
    (i j : Mark k) (lt : coord u₁ i < coord u₁ j) : coord v₁ i < coord v₁ j := by
  have cmp (i j : Fin k) : (u₁ i).val ≤ (u₁ j).val ↔ (v₁ i).val ≤ (v₁ j).val := by
    have H := winAtomic h (.inr ⟨(), ![i,j]⟩)
    simpa [observe,line,finiteRow,Function.comp] using H
  rcases i with (_|i) <;> rcases j with (_|j)
  · rename_i r s
    cases r <;> cases s <;> simp [coord] at lt ⊢
  · cases ‹Bool› <;> simp [coord] at lt ⊢; omega
  · cases ‹Bool› <;> simp [coord] at lt ⊢
  · simp only [coord,Nat.add_lt_add_iff_right] at lt ⊢
    exact lt_of_not_ge (mt (cmp j i).mpr (not_le.mpr lt))

lemma preserve (h : win (line (finiteRow a)) (line (finiteRow b)) n u₁ v₁)
    (i j : Mark k) (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 2^n)
    (hl : coord u₁ i + d ≤ coord u₁ j) : coord v₁ i + d ≤ coord v₁ j := by
  induction n generalizing k d with
  | zero =>
    rw [pow_zero] at hd'
    have hlt := strict h i j (by omega)
    omega
  | succ n ih =>
    by_cases h1 : d = 1
    · have hlt := strict h i j (by omega)
      omega
    rw [pow_succ] at hd'
    let l := min (d-1) (2^n)
    have h₁ : 1 ≤ l := by unfold l; exact le_min (by omega) (by exact Nat.one_le_pow _ _ (by decide))
    have h₂ : l < d := by unfold l; omega
    have h₃ : d-l ≤ 2^n := by unfold l; omega
    let z : Fin a := ⟨coord u₁ i + l - 1, by have := coord_bound (u₁ := u₁) j; omega⟩
    have pos : z.val+1 = coord u₁ i + l := by unfold z; simp; omega
    obtain ⟨w, hw⟩ := h.2.1 z
    have e₁ := ih hw (old i) (.inr 0) l h₁ (min_le_right _ _) (by
      rw [coord_old]; simp [coord,pos])
    have e₂ := ih hw (.inr 0) (old j) (d-l) (by omega) h₃ (by
      rw [coord_old]; change z.val + 1 + (d-l) ≤ coord u₁ j; omega)
    rw [coord_old] at e₁ e₂
    omega

theorem finiteExact :
    win (line (finiteRow a)) (line (finiteRow b)) n Fin.elim0 Fin.elim0 ↔
      a = b ∨ (2^n-1 ≤ a ∧ 2^n-1 ≤ b) := by
  constructor
  · intro h
    have h₁ := preserve h (.inl false) (.inl true) (min (a+1) (2^n))
      (by exact le_min (by omega) (by exact Nat.one_le_pow _ _ (by decide))) (min_le_right _ _) (by simp [coord])
    have h₂ := preserve (swapWin h) (.inl false) (.inl true) (min (b+1) (2^n))
      (by exact le_min (by omega) (by exact Nat.one_le_pow _ _ (by decide))) (min_le_right _ _) (by simp [coord])
    simp only [coord,zero_add] at h₁ h₂
    omega
  · rintro (rfl|⟨ha,hb⟩)
    · exact gameIff.mpr fun _ => Iff.rfl
    · exact longRows ha hb


open Filter Topology
open scoped Classical
noncomputable section

abbrev Edge (N : ℕ) := {e : Sym2 (Fin N) // ¬ e.IsDiag}
abbrev Graph (N : ℕ) := Edge N → Bool
variable {L K m : ℕ}

def bit (G : Graph L) (i j : Fin L) : Bool :=
  if h : i = j then false else G ⟨s(i,j), mt Sym2.mk_isDiag_iff.mp h⟩

lemma bitSwap (G : Graph L) (i j : Fin L) : bit G i j = bit G j i := by
  by_cases h : i = j
  · rw [h]
  · simp only [bit, dite_eq_right h, dite_eq_right (Ne.symm h)]
    congr 1
    exact Subtype.ext (Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩))

abbrev graphWorld (G : Graph L) : World binary :=
  ⟨Fin L, fun _ t => bit G (t 0) (t 1) = true⟩

abbrev Outside (e : Fin m ↪ Fin L) := {a // a ∉ Set.range e}

def tr (G : Graph L) (e : Fin m ↪ Fin L) (a : Outside e) (j : Fin m) :=
  bit G a.val (e j)

def rich (n : ℕ) (G : Graph L) :=
  ∀ m : ℕ, m < n → ∀ e : Fin m ↪ Fin L, ∀ w : Fin m → Bool, ∃ a : Outside e, tr G e a = w

def matched (G : Graph L) (H : Graph K) (x : Fin k → Fin L) (y : Fin k → Fin K) :=
  (∀ i j, x i = x j ↔ y i = y j) ∧ (∀ i j, bit G (x i) (x j) = bit H (y i) (y j))

variable {G : Graph L} {H : Graph K} {r : Fin k → Fin L} {s : Fin k → Fin K}

lemma addPoint (h : matched G H r s) (a : Fin L) (b : Fin K)
    (eq : ∀ i, a = r i ↔ b = s i)
    (adj : ∀ i, bit G a (r i) = bit H b (s i)) :
    matched G H (Fin.cons a r) (Fin.cons b s) := by
  constructor
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact eq _
    · exact eq_comm.trans ((eq _).trans eq_comm)
    · exact h.1 _ _
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · simp [bit]
    · exact adj _
    · rw [bitSwap, bitSwap H]; exact adj _
    · exact h.2 _ _

lemma graphMove (h : matched G H r s) (hh : rich n H) (hk : k < n) (a : Fin L) :
    ∃ b, matched G H (Fin.cons a r) (Fin.cons b s) := by
  by_cases ha : a ∈ Set.range r
  · obtain ⟨i,rfl⟩ := ha
    exact ⟨s i, addPoint h _ _ (h.1 i) (h.2 i)⟩
  let m := Fintype.card (Set.range s)
  let u : Fin m ≃ Set.range s := (Fintype.equivFin _).symm
  let e : Fin m ↪ Fin K := u.toEmbedding.trans (Function.Embedding.subtype _)
  let back := Function.surjInv (Set.rangeFactorization_surjective (f := s))
  have eb (j : Fin m) : s (back (u j)) = e j :=
    congrArg Subtype.val (Function.surjInv_eq Set.rangeFactorization_surjective (u j))
  have hm : m ≤ k := by simpa [m] using Fintype.card_range_le s
  obtain ⟨b,hb⟩ := hh m (lt_of_le_of_lt hm hk) e (fun j => bit G a (r (back (u j))))
  have cover (i : Fin k) : ∃ j, e j = s i := by
    obtain ⟨j,hj⟩ := u.surjective (Set.rangeFactorization s i)
    exact ⟨j,congrArg Subtype.val hj⟩
  refine ⟨b.val, addPoint h _ _ (fun i => ?_) (fun i => ?_)⟩
  · obtain ⟨j,hj⟩ := cover i
    exact iff_of_false (fun h => ha ⟨i,h.symm⟩) (fun h => b.property ⟨j,hj.trans h.symm⟩)
  · obtain ⟨j,hj⟩ := cover i
    have eq := (h.1 _ _).mpr ((eb j).trans hj)
    have hbj := congrFun hb j
    simp only [tr,eq,hj] at hbj
    exact hbj.symm

lemma graphWin (hg : rich n G) (hh : rich n H) (h : matched G H r s) (hn : k+m ≤ n) :
    win (graphWorld G) (graphWorld H) m r s := by
  have atom {k} {r : Fin k → Fin L} {s : Fin k → Fin K} (h : matched G H r s) :
      atomic (graphWorld G) (graphWorld H) r s := by
      rintro (⟨i,j⟩ | ⟨_,t⟩)
      · exact h.1 i j
      · exact iff_of_eq (congrArg (· = true) (h.2 (t 0) (t 1)))
  induction m generalizing k with
  | zero => exact atom h
  | succ m ih =>
    refine ⟨atom h,fun a => ?_,fun b => ?_⟩
    · obtain ⟨b,hb⟩ := graphMove h hh (by omega) a
      exact ⟨b, ih hb (by omega)⟩
    · have h' : matched H G s r := ⟨fun i j => (h.1 i j).symm,fun i j => (h.2 i j).symm⟩
      obtain ⟨a,ha⟩ := graphMove h' hg (by omega) b
      exact ⟨a,ih ⟨fun i j => (ha.1 i j).symm,fun i j => (ha.2 i j).symm⟩ (by omega)⟩


def across (e : Fin m ↪ Fin L) : Outside e × Fin m ↪ Edge L where
  toFun z := ⟨s(z.1.val,e z.2), by
    rw [Sym2.mk_isDiag_iff]
    exact fun h => z.1.property ⟨_,h.symm⟩⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with h|h
    · exact Prod.ext (Subtype.ext h.1) (e.injective h.2)
    · exact (i.property ⟨l,h.1.symm⟩).elim

abbrev Miss (e : Fin m ↪ Fin L) (w : Fin m → Bool) :=
  {G : Graph L // ∀ a : Outside e, tr G e a ≠ w}

abbrev Rest (e : Fin m ↪ Fin L) := {z : Edge L // z ∉ Set.range (across e)}

def code (e : Fin m ↪ Fin L) (w : Fin m → Bool) (g : Miss e w) :
    (Outside e → {u : Fin m → Bool // u ≠ w}) × (Rest e → Bool) :=
  (fun a => ⟨tr g.val e a,g.property a⟩, fun z => g.val z.val)

lemma codeInj (e : Fin m ↪ Fin L) (w : Fin m → Bool) : Function.Injective (code e w) := by
  intro g h eq
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ Set.range (across e)
  · obtain ⟨⟨a,j⟩,rfl⟩ := hz
    have H := congrFun (congrArg Subtype.val (congrFun (congrArg Prod.fst eq) a)) j
    have ne : a.val ≠ e j := fun hh => a.property ⟨j,hh.symm⟩
    simp only [code,tr,bit,dite_eq_right ne] at H
    exact H
  · exact congrFun (congrArg Prod.snd eq) ⟨z,hz⟩


open Fintype
def q (m : ℕ) : ℝ := ((2:ℝ)^m-1) / 2^m

lemma missBound (e : Fin m ↪ Fin L) (w : Fin m → Bool) :
    (card (Miss e w) : ℝ) ≤ q m ^ (L-m) * card (Graph L) := by
  have hc := card_le_of_injective _ (codeInj e w)
  have out : card (Outside e) = L-m := by
    unfold Outside
    rw [card_subtype_compl, card_range, card_fin, card_fin]
  have rest : card (Rest e) + (L-m)*m = card (Edge L) := by
    unfold Rest
    rw [card_subtype_compl, card_range, card_prod, out, card_fin]
    have h := card_le_of_injective _ (across e).injective
    rw [card_prod, out, card_fin] at h
    omega
  have P : card {u : Fin m → Bool // u ≠ w} = 2^m - 1 := by
    rw [card_subtype_compl (· = w), card_subtype_eq, card_fun, card_bool, card_fin]
  rw [card_prod,card_fun,card_fun,P,out,card_bool] at hc
  refine le_trans (Nat.cast_le.mpr hc) ?_
  unfold Graph q
  rw [card_fun,card_bool,← rest,pow_add, mul_comm (L-m), pow_mul]
  have ho : 1 ≤ (2:ℕ)^m := Nat.one_le_pow _ _ (by decide)
  push_cast [Nat.cast_sub ho]
  rw [div_pow]
  field_simp
  exact le_of_eq (by ring)


abbrev Failure (m L : ℕ) :=
  {G : Graph L // ∃ (e : Fin m ↪ Fin L) (w : Fin m → Bool), ∀ a : Outside e, tr G e a ≠ w}
abbrev Bad (n L : ℕ) := {G : Graph L // ¬rich n G}

def risk (m L : ℕ) : ℝ := ((L : ℝ)^m * 2^m) * q m ^ (L-m)

lemma failureBound (m L : ℕ) : (card (Failure m L) : ℝ) ≤ risk m L * card (Graph L) := by
  let I := (Fin m ↪ Fin L) × (Fin m → Bool)
  let f : (Σ i : I, Miss i.1 i.2) → Failure m L :=
    fun z => ⟨z.2.val,z.1.1,z.1.2,z.2.property⟩
  have hf : Function.Surjective f := by
    rintro ⟨g,e,w,h⟩
    exact ⟨⟨(e,w),g,h⟩,rfl⟩
  have hI : card I ≤ L^m * 2^m := by
    have le := card_le_of_injective (fun e : Fin m ↪ Fin L => (e : Fin m → Fin L))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    rw [card_fun, card_fin, card_fin] at le
    unfold I
    rw [card_prod,card_fun,card_fin,card_bool]
    exact Nat.mul_le_mul_right _ le
  refine le_trans (Nat.cast_le.mpr (card_le_of_surjective f hf)) ?_
  rw [card_sigma, Nat.cast_sum]
  refine le_trans (Finset.sum_le_sum (fun i _ => missBound i.1 i.2)) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, risk, mul_assoc]
  have hi : (card I : ℝ) ≤ L^m * (2 : ℝ)^m := by exact_mod_cast hI
  have hq : 0 ≤ q m := div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
  exact mul_le_mul_of_nonneg_right hi (by positivity)

lemma badBound (n L : ℕ) :
    (card (Bad n L) : ℝ) ≤ (∑ i : Fin n, risk i L) * card (Graph L) := by
  let f : (Σ i : Fin n, Failure i L) → Bad n L :=
    fun z => ⟨z.2.val, by
      intro h
      obtain ⟨e,w,he⟩ := z.2.property
      obtain ⟨a,ha⟩ := h _ z.1.isLt e w
      exact he a ha⟩
  have hf : Function.Surjective f := by
    rintro ⟨g,hg⟩
    unfold rich at hg
    push Not at hg
    obtain ⟨m,hm,e,w,h⟩ := hg
    exact ⟨⟨⟨m,hm⟩,g,e,w,h⟩,rfl⟩
  refine le_trans (Nat.cast_le.mpr (card_le_of_surjective f hf)) ?_
  rw [card_sigma, Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => failureBound i L

lemma riskZero (m : ℕ) : Tendsto (risk m) atTop (𝓝 0) := by
  have hq : 0 ≤ q m := div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
  have hlt : q m < 1 := by unfold q; rw [div_lt_iff₀ (by positivity)]; linarith
  have hne : q m ^ m ≠ 0 := by
    cases m with
    | zero => simp
    | succ m =>
      have : 1 < (2 : ℝ) ^ (m+1) := one_lt_pow₀ (by norm_num) (by omega)
      exact pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr this.ne') (by positivity))
  have ht := ((tendsto_pow_const_mul_const_pow_of_lt_one m hq hlt).mul_const
    ((2:ℝ)^m)).div_const (q m ^ m)
  rw [zero_mul,zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop m] with l hl
  unfold risk
  rw [show q m ^ l = q m ^ (l-m) * q m ^ m by rw [← pow_add,Nat.sub_add_cancel hl] ]
  field_simp


def share (P : ∀ L, Graph L → Prop) (L : ℕ) : ℝ :=
  (card {G : Graph L // P L G} : ℝ) / card (Graph L)

lemma shareZero {P : ∀ L, Graph L → Prop}
    (h : ∀ L (g : Graph L), P L g → ¬rich n g) :
    Tendsto (share P) atTop (𝓝 0) := by
  have ht : Tendsto (fun L => ∑ i : Fin n, risk i L) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (f := fun i : Fin n => risk i) Finset.univ
      (fun i _ => riskZero i)
  apply Tendsto.squeeze tendsto_const_nhds ht
  · intro l
    unfold share
    exact div_nonneg (by positivity) (by positivity)
  · intro l
    have hc := Fintype.card_le_of_injective
      (fun z : {G : Graph l // P l G} => (⟨z.val,h l z.val z.property⟩ : Bad n l))
      (fun _ _ he => Subtype.ext (congrArg (fun z : Bad n l => z.val) he))
    exact (div_le_iff₀ (by exact_mod_cast (card_pos : 0 < card (Graph l)))).mpr
      (le_trans (Nat.cast_le.mpr hc) (badBound n l))

def satisfies (p : Form binary n 0) (L : ℕ) (g : Graph L) := holds (graphWorld g) p Fin.elim0

/-- Uniform counting on one Boolean choice for every unordered pair of distinct labels. -/
theorem zeroOne (p : Form binary n 0) :
    Tendsto (share (satisfies p)) atTop (𝓝 0) ∨
    Tendsto (share (satisfies p)) atTop (𝓝 1) := by
  by_cases h : ∃ (L : ℕ) (g : Graph L), rich n g ∧ satisfies p L g
  · right
    obtain ⟨L,g,hg,hp⟩ := h
    let P := satisfies p
    have hne : ∀ K (g' : Graph K), ¬P K g' → ¬rich n g' := by
      intro K g' h' hr
      have mat : matched g g' (k := 0) Fin.elim0 Fin.elim0 :=
        ⟨fun i => i.elim0,fun i => i.elim0⟩
      exact h' ((sound p (graphWin hg hr mat (by omega))).mp hp)
    have ht := (shareZero (P := fun K g' => ¬P K g') hne).const_sub 1
    rw [sub_zero] at ht
    apply ht.congr
    intro K
    change 1 - share (fun K g' => ¬P K g') K = share P K
    unfold share
    rw [card_subtype_compl, Nat.cast_sub (card_subtype_le _)]
    have hpos : 0 < (card (Graph K) : ℝ) := by exact_mod_cast card_pos
    field_simp
    ring
  · left
    exact shareZero (n := n) fun L g hp hg => h ⟨L,g,hg,hp⟩

end
end Arche.Lessons.Astra.TreatisesNew.Game
