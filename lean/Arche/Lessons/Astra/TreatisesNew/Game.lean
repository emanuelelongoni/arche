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
def line (A : Row B) : World binary :=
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
  positive := by intro i; simp; omega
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
  positive := by rintro (i|i) <;> simp <;> omega
  below := by simp
  enter := by
    rintro z hz _ ⟨x,d,rfl, rfl|rfl|⟨i|i,rfl⟩⟩ <;>
      simp [pt,shift,Prod.Lex.lt_iff] at hz ⊢
    · exact ⟨.inl (d-1).toNat, by simp; omega⟩
    · exact ⟨.inl (d-1).toNat, by simp; omega⟩
    · exact ⟨.inl ((i : ℤ)+d).toNat, by simp; omega⟩
    · exact ⟨.inr (i+d), rfl⟩

def finiteRow (m : ℕ) : Row true where
  α := Fin m
  pos i := pt 0 (i.val+1)
  inj := by intro i j h; simp [pt] at h; exact Fin.ext h
  stop := pt 0 (m+1)
  positive := by intro i; simp; omega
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
  · cases i <;> cases j <;> simp [loc,finiteRow] <;> omega
  · exact j.elim0

theorem noParity (p : Form binary n 0) :
    ¬ ∀ a : ℕ, holds (line (finiteRow a)) p Fin.elim0 ↔ Even a := by
  intro h
  have e := sound p (longRows (a := 2^n) (b := 2^n+1) (by omega) (by omega))
  rw [h,h,Nat.even_add_one] at e
  tauto
