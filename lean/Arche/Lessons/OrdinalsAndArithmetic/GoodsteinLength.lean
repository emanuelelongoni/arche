import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import Arche.Lessons.OrdinalSets.Goodstein

/-!
# How long Goodstein's sequences are

Ordinals below `ε₀` are Mathlib's normal forms `NONote`; `covers` shows that they are exactly
the ordinals below `ε₀`. The order is that of the ordinals which they denote.
-/

open Ordinal
open scoped Ordinal
noncomputable section
namespace Arche.Lessons.OrdinalsAndArithmetic.GoodsteinLength

open Arche.Lessons.OrdinalSets.Goodstein (Rep Replace Follows orderRep tailBound total)

abbrev T := NONote

/-- The greatest factor in the hereditary normal form. -/
def coef : ONote → ℕ
  | .zero => 0
  | .oadd e n a => max (coef e) (max n (coef a))

/-- Replace `ω` by `b`. -/
def value (b : ℕ) : ONote → ℕ
  | .zero => 0
  | .oadd e n a => b ^ value b e * n + value b a

def C (x : T) : ℕ := coef x.1
def v (b : ℕ) (x : T) : ℕ := value b x.1

lemma lt_repr {x y : T} : x < y ↔ x.repr < y.repr := Iff.rfl
lemma le_repr {x y : T} : x ≤ y ↔ x.repr ≤ y.repr := Iff.rfl
lemma repr_zero : (0 : T).repr = 0 := rfl
lemma eq_of_repr {x y : T} (h : x.repr = y.repr) : x = y :=
  le_antisymm (le_repr.2 h.le) (le_repr.2 h.ge)
lemma zero_le (x : T) : 0 ≤ x := le_repr.2 (by rw [repr_zero]; exact bot_le)
lemma pos_of_ne {x : T} (h : x ≠ 0) : 0 < x := lt_of_le_of_ne (zero_le x) h.symm

/-! ### Step 1: numbers and ordinals with small factors -/

lemma toRep {c : ℕ} (hc : 1 < c) : ∀ x : ONote, x.NF → coef x < c →
    Rep c (value c x) x.repr (value (c + 1) x)
  | .zero, _, _ => .zero
  | .oadd e n a, h, hx => by
    simp only [coef, max_lt_iff] at hx
    have he := toRep hc e h.fst hx.1
    have ha := toRep hc a h.snd hx.2.2
    exact .digit he ha n.pos hx.2.1 ((tailBound hc ha he).2 h.snd'.repr_lt) h.snd'.repr_lt

lemma ofRep {c n u : ℕ} {A : Ordinal} (h : Rep c n A u) :
    ∃ x : ONote, x.NF ∧ (0 < c → coef x < c) ∧ x.repr = A ∧ value c x = n ∧
      value (c + 1) x = u := by
  induction h with
  | zero => exact ⟨0, .zero, id, rfl, rfl, rfl⟩
  | @digit e r E R u v k _ _ hk kc _ hR ie ir =>
    obtain ⟨x, hx, cx, rfl, rfl, rfl⟩ := ie
    obtain ⟨y, hy, cy, rfl, rfl, rfl⟩ := ir
    refine ⟨.oadd x ⟨k, hk⟩ y, .oadd hx _ (ONote.NF.below_of_lt' hR hy), fun h => ?_, rfl, rfl, rfl⟩
    simp only [coef, max_lt_iff]
    exact ⟨cx h, kc, cy h⟩

/-- Step 1. `v c` preserves and reflects the order of the ordinals with factors below `c`. -/
lemma v_lt {c : ℕ} (hc : 1 < c) {x y : T} (hx : C x < c) (hy : C y < c) :
    v c x < v c y ↔ x < y :=
  orderRep hc (toRep hc x.1 x.2 hx) (toRep hc y.1 y.2 hy)

lemma v_inj {c : ℕ} (hc : 1 < c) {x y : T} (hx : C x < c) (hy : C y < c)
    (h : v c x = v c y) : x = y := by
  rcases lt_trichotomy x y with l | l | l
  · exact absurd ((v_lt hc hx hy).2 l) (by omega)
  · exact l
  · exact absurd ((v_lt hc hy hx).2 l) (by omega)

/-- Step 1. Every number is a value. -/
lemma v_surj {c : ℕ} (hc : 1 < c) (n : ℕ) : ∃ x : T, C x < c ∧ v c x = n := by
  obtain ⟨A, u, h⟩ := total hc n
  obtain ⟨x, hx, cx, _, e, _⟩ := ofRep h
  exact ⟨⟨x, hx⟩, cx (by omega), e⟩

lemma v_zero (b : ℕ) : v b 0 = 0 := rfl
lemma C_zero : C 0 = 0 := rfl

lemma value_mono {b c : ℕ} (hb : 0 < b) (h : b ≤ c) : ∀ x, value b x ≤ value c x
  | .zero => le_rfl
  | .oadd e n a => by
    have h1 : b ^ value b e ≤ c ^ value c e :=
      (Nat.pow_le_pow_right hb (value_mono hb h e)).trans (Nat.pow_le_pow_left h _)
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) (value_mono hb h a)

/-! ### Step 2: the greatest smaller ordinal with small factors -/

/-- `ω ^ x` -/
def pow (x : T) : T := ⟨.oadd x.1 1 0, .oadd x.2 1 .zero⟩

lemma repr_pow (x : T) : (pow x).repr = ω ^ x.repr := by
  simp [pow, NONote.repr, ONote.repr]

/-- The towers `1, ω, ω ^ ω, …`. -/
def tow : ℕ → T
  | 0 => pow 0
  | j + 1 => pow (tow j)

lemma C_tow : ∀ j, C (tow j) = 1
  | 0 => rfl
  | j + 1 => by
    have := C_tow j
    simp only [C] at this
    simp [C, tow, pow, coef, this]

lemma lt_tow (x : T) : ∃ j, x < tow j := by
  obtain ⟨x, hx⟩ := x
  induction x with
  | zero => exact ⟨0, lt_repr.2 (by rw [tow, repr_pow]; exact opow_pos _ omega0_pos)⟩
  | oadd e n a ih _ =>
    obtain ⟨j, hj⟩ := ih hx.fst
    refine ⟨j + 1, lt_repr.2 ?_⟩
    rw [tow, repr_pow]
    exact (hx.below_of_lt hj).repr_lt

lemma tow_mono {i j : ℕ} (h : i ≤ j) : tow i ≤ tow j := by
  refine monotone_nat_of_le_succ (f := tow) (fun n => ?_) h
  rw [le_repr, tow, repr_pow]
  exact right_le_opow _ one_lt_omega0

/-- The members with factors at most `b` below `α`. -/
def small (b : ℕ) (α : T) : Set T := {β | β < α ∧ C β ≤ b}

lemma small_finite (b : ℕ) (α : T) : (small b α).Finite := by
  obtain ⟨j, hj⟩ := lt_tow α
  have ht : C (tow j) < b + 2 := by rw [C_tow]; omega
  refine Set.Finite.of_finite_image (f := v (b + 2)) ((Set.finite_Iio (v (b + 2) (tow j))).subset ?_) ?_
  · rintro _ ⟨β, ⟨hβ, hC⟩, rfl⟩
    exact (v_lt (by omega) (by omega) ht).2 (hβ.trans hj)
  · intro x hx y hy h
    exact v_inj (by omega) (by have := hx.2; omega) (by have := hy.2; omega) h

lemma greatest (b : ℕ) (α : T) : ∃ β, 0 < α → IsGreatest (small b α) β := by
  by_cases h : 0 < α
  · obtain ⟨β, hβ, m⟩ := Set.exists_max_image (small b α) id (small_finite b α)
      ⟨0, h, by rw [C_zero]; omega⟩
    exact ⟨β, fun _ => ⟨hβ, m⟩⟩
  · exact ⟨0, fun h' => absurd h' h⟩

/-- `P_b(α)` -/
def P (b : ℕ) (α : T) : T := (greatest b α).choose

lemma P_spec (b : ℕ) {α : T} (h : 0 < α) : IsGreatest (small b α) (P b α) :=
  (greatest b α).choose_spec h
lemma P_lt (b : ℕ) {α : T} (h : 0 < α) : P b α < α := (P_spec b h).1.1
lemma C_P (b : ℕ) {α : T} (h : 0 < α) : C (P b α) ≤ b := (P_spec b h).1.2
lemma le_P {b : ℕ} {α β : T} (h : β < α) (c : C β ≤ b) : β ≤ P b α :=
  (P_spec b ((zero_le β).trans_lt h)).2 ⟨h, c⟩

/-- The base at which the sequence ends. -/
def E (α : T) (b : ℕ) : ℕ := if h : 0 < α then E (P b α) (b + 1) else b
termination_by α
decreasing_by exact P_lt b h

lemma E_zero (b : ℕ) : E 0 b = b := by rw [E, dite_eq_right (lt_irrefl _)]
lemma E_pos {α : T} (h : 0 < α) (b : ℕ) : E α b = E (P b α) (b + 1) := by rw [E, dite_eq_left h]

/-! ### Step 4: monotonicity -/

lemma le_E (α : T) : ∀ b, b ≤ E α b := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro b
    rcases eq_or_ne α 0 with rfl | h
    · rw [E_zero]
    · rw [E_pos (pos_of_ne h)]
      exact (Nat.le_succ b).trans (ih _ (P_lt b (pos_of_ne h)) _)

lemma E_mono {β α : T} (h : β ≤ α) (b : ℕ) : E β b ≤ E α b := by
  induction α using WellFoundedLT.induction generalizing β b with
  | ind α ih =>
    rcases eq_or_ne β 0 with rfl | hβ
    · rw [E_zero]; exact le_E α b
    · have pβ := pos_of_ne hβ
      have pα := pβ.trans_le h
      rw [E_pos pβ, E_pos pα]
      exact ih _ (P_lt b pα) (le_P ((P_lt b pβ).trans_le h) (C_P b pβ)) _

lemma E_lt_succ (α : T) : ∀ b, E α b < E α (b + 1) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro b
    rcases eq_or_ne α 0 with rfl | h
    · rw [E_zero, E_zero]; omega
    · have p := pos_of_ne h
      rw [E_pos p, E_pos p]
      exact (ih _ (P_lt b p) _).trans_le
        (E_mono (le_P (P_lt b p) ((C_P b p).trans (Nat.le_succ b))) _)

lemma E_strictMono (α : T) : StrictMono (E α) := strictMono_nat_of_lt_succ (E_lt_succ α)

lemma E_drop {β α : T} (h : β < α) {b : ℕ} (c : C β ≤ b) : E β (b + 1) ≤ E α b := by
  rw [E_pos ((zero_le β).trans_lt h)]
  exact E_mono (le_P h c) _

/-! ### Step 5: sums -/

/-- The exponents of the normal form. -/
def exps : ONote → List ONote
  | .zero => []
  | .oadd e _ a => e :: exps a

/-- Each exponent of `β` is at least as large as each exponent of `α`. -/
def Dominates (β α : T) : Prop := ∀ e ∈ exps β.1, ∀ f ∈ exps α.1, f.repr ≤ e.repr

/-- The same condition, as a bound for `α`. -/
def Below (β : ONote) (α : ONote) : Prop := ∀ e ∈ exps β, α.repr < ω ^ (Order.succ e.repr)

lemma below_of_dominates {β α : T} (h : Dominates β α) : Below β.1 α.1 := by
  intro e he
  obtain ⟨α, hα⟩ := α
  cases α with
  | zero => exact opow_pos _ omega0_pos
  | oadd f n a =>
    exact (hα.below_of_lt (Order.lt_succ_of_le (h e he f List.mem_cons_self))).repr_lt

/-- The factors of `β + α'` are at most `b` if those of `β + α` are and `α' ≤ α`. -/
lemma coef_add {b : ℕ} (α α' : ONote) (hα : α.NF) (hα' : α'.NF) (le : α'.repr ≤ α.repr)
    (c' : coef α' ≤ b) : ∀ β : ONote, β.NF → Below β α → coef (β + α) ≤ b →
    coef (β + α') ≤ b
  | .zero, _, _, _ => c'
  | .oadd e n a, h, B, c => by
    have Be : α.repr < ω ^ Order.succ e.repr := B e List.mem_cons_self
    have := h.fst; have := h.snd
    change coef (ONote.addAux e n (a + α)) ≤ b at c
    change coef (ONote.addAux e n (a + α')) ≤ b
    have key : coef (a + α) ≤ b → coef (a + α') ≤ b :=
      coef_add α α' hα hα' le c' a h.snd fun f hf => B f (List.mem_cons_of_mem _ hf)
    -- every sum that occurs is below `ω ^ (e + 1)`
    have bnd : ∀ γ : ONote, γ.NF → γ.repr ≤ α.repr → ∀ f m d, a + γ = .oadd f m d →
        f.repr ≤ e.repr ∧ (f.repr = e.repr → a = 0) := by
      intro γ hγ hle f m d hs
      have hr : (a + γ).repr = a.repr + γ.repr := ONote.repr_add a γ
      have hf : ω ^ f.repr ≤ a.repr + γ.repr := by
        rw [← hr, hs]; exact ONote.omega0_le_oadd f m d
      have ha := h.snd'.repr_lt
      constructor
      · refine Order.lt_succ_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 (hf.trans_lt ?_))
        exact (isPrincipal_add_omega0_opow _) (ha.trans
          ((opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_succ _))) (hle.trans_lt Be)
      · intro hfe
        cases a with
        | zero => rfl
        | oadd g k t =>
          exfalso
          have ge : g.repr < e.repr := h.snd'.lt
          have : γ.repr < ω ^ e.repr :=
            (hle.trans_lt (B g (by simp [exps]))).trans_le
              (opow_le_opow_right omega0_pos (Order.succ_le_of_lt ge))
          rw [hfe] at hf
          exact (isPrincipal_add_omega0_opow _ ha this).not_ge hf
    have n_le : ∀ s : ONote, s.NF → coef (ONote.addAux e n s) ≤ b →
        (∀ f m d, s = .oadd f m d → f.repr ≤ e.repr) →
        coef e ≤ b ∧ (n : ℕ) ≤ b := by
      intro s hs hc hh
      cases s with
      | zero =>
        simp only [ONote.addAux, coef, max_le_iff] at hc
        exact ⟨hc.1, hc.2.1⟩
      | oadd f m d =>
        have := hs.fst
        have cc := ONote.cmp_compares e f
        have := hh f m d rfl
        cases hcmp : ONote.cmp e f <;> rw [hcmp] at cc
        · exact absurd (show e.repr < f.repr from cc) this.not_gt
        · simp only [ONote.addAux, hcmp, coef, max_le_iff, PNat.add_coe] at hc
          exact ⟨hc.1, by omega⟩
        · simp only [ONote.addAux, hcmp, coef, max_le_iff] at hc
          exact ⟨hc.1, hc.2.1⟩
    have nf := ONote.add_nf a α
    have nf' := ONote.add_nf a α'
    obtain ⟨ce, cn⟩ := n_le _ nf c fun f m d hs => (bnd α hα le_rfl f m d hs).1
    rcases hs' : a + α' with _ | ⟨f', m', d'⟩
    · simp [ONote.addAux, coef]; exact ⟨ce, cn⟩
    · rw [hs'] at nf' key
      have := nf'.fst
      obtain ⟨b1, b2⟩ := bnd α' hα' le f' m' d' hs'
      have cc' := ONote.cmp_compares e f'
      cases hcmp' : ONote.cmp e f' <;> rw [hcmp'] at cc'
      · exact absurd (show e.repr < f'.repr from cc') b1.not_gt
      · -- the first exponent of `α'` is the last one of `β`, so the factors are added
        have cc' : e = f' := cc'
        subst cc'
        obtain rfl := b2 rfl
        have e1 : (0 : ONote) + α' = α' := rfl
        have e2 : (0 : ONote) + α = α := rfl
        rw [e1] at hs'
        rw [e2] at c nf
        subst hs'
        cases α with
        | zero =>
          exact absurd ((ONote.omega0_le_oadd e m' d').trans le) (opow_pos _ omega0_pos).not_ge
        | oadd f m d =>
          have q1 : f.repr ≤ e.repr := (bnd _ hα le_rfl f m d e2).1
          have q2 : e.repr ≤ f.repr := by
            by_contra! hlt
            have := (hα.below_of_lt hlt).repr_lt
            exact ((ONote.omega0_le_oadd e m' d').trans le).not_gt this
          have := hα.fst
          obtain rfl : f = e := ONote.repr_inj.1 (le_antisymm q1 q2)
          have mm : m' ≤ m := by
            by_contra! hlt
            exact (show ONote.repr _ < ONote.repr _ from
              ONote.oadd_lt_oadd_2 hα (n₂ := m') (o₂ := d')
                (by exact_mod_cast hlt)).not_ge le
          simp only [ONote.addAux, hcmp', coef, max_le_iff, PNat.add_coe] at c c' ⊢
          have : (m' : ℕ) ≤ m := mm
          exact ⟨ce, by omega, c'.2.2⟩
      · -- otherwise the forms are only put together
        simp only [ONote.addAux, hcmp', coef, max_le_iff] at key ⊢
        refine ⟨ce, cn, key ?_⟩
        rcases hs : a + α with _ | ⟨f, m, d⟩
        · simp [coef]
        · rw [hs] at c nf
          have := nf.fst
          have cc := ONote.cmp_compares e f
          cases hcmp : ONote.cmp e f <;> rw [hcmp] at cc
          · exact absurd (show e.repr < f.repr from cc) (bnd α hα le_rfl f m d hs).1.not_gt
          · simp only [ONote.addAux, hcmp, coef, max_le_iff, PNat.add_coe] at c ⊢
            have cc : e = f := cc
            subst cc
            exact ⟨ce, by omega, c.2.2⟩
          · simp only [ONote.addAux, hcmp, coef, max_le_iff] at c ⊢
            exact c.2.2

lemma E_add_below {β : T} (α : T) : ∀ b, Below β.1 α.1 → C (β + α) ≤ b →
    E β (E α b) ≤ E (β + α) b := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro b B c
    rcases eq_or_ne α 0 with rfl | h
    · have : β + 0 = β := eq_of_repr (by rw [NONote.repr_add, repr_zero, add_zero])
      rw [this, E_zero]
    · have p := pos_of_ne h
      have c' : C (β + P b α) ≤ b :=
        coef_add α.1 _ α.2 (P b α).2 (P_lt b p).le (C_P b p) β.1 β.2 B c
      have lt : β + P b α < β + α := by
        rw [lt_repr, NONote.repr_add, NONote.repr_add]
        exact (add_lt_add_iff_left _).2 (P_lt b p)
      rw [E_pos p]
      exact (ih _ (P_lt b p) (b + 1) (fun e he => (lt_repr.1 (P_lt b p)).trans (B e he))
        (by omega)).trans (E_drop lt c')

/-! ### Step 6: a lower bound -/

lemma E_ge {α : T} (h : 0 < α) : ∀ {b : ℕ}, 0 < b → C α ≤ b → b + v (b + 1) α ≤ E α b := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro b hb c
    have cp := C_P b h
    -- by the first step the number of `P_b(α)` is one less
    have pred : v (b + 1) α = v (b + 1) (P b α) + 1 := by
      have l := (v_lt (c := b + 1) (by omega) (by omega) (by omega)).2 (P_lt b h)
      by_contra ne
      obtain ⟨x, cx, hx⟩ := v_surj (c := b + 1) (by omega) (v (b + 1) (P b α) + 1)
      have x1 : x < α := (v_lt (c := b + 1) (by omega) cx (by omega)).1 (by omega)
      have x2 : P b α < x := (v_lt (c := b + 1) (by omega) (by omega) cx).1 (by omega)
      exact (le_P x1 (by omega)).not_gt x2
    rw [E_pos h, pred]
    rcases eq_or_ne (P b α) 0 with e | ne
    · rw [e, E_zero, v_zero]
    · have := ih _ (P_lt b h) (pos_of_ne ne) (b := b + 1) (by omega) (by omega)
      have m : v (b + 1) (P b α) ≤ v (b + 1 + 1) (P b α) := value_mono (by omega) (by omega) _
      omega

lemma E_ge' {α : T} {b : ℕ} (hb : 2 ≤ b) (c : C α < b) : b + v b α ≤ E α b := by
  rcases eq_or_ne α 0 with rfl | h
  · rw [E_zero, v_zero]; rfl
  · exact (Nat.add_le_add_left (value_mono (by omega) (by omega) _) _).trans
      (E_ge (pos_of_ne h) (by omega) c.le)

/-! ### Step 3: the sequences -/

/-- `o(n)`: replace `2` by `ω` in the hereditary expression of `n`. -/
def o (n : ℕ) : T := (v_surj (c := 2) (by omega) n).choose
lemma C_o (n : ℕ) : C (o n) < 2 := (v_surj (c := 2) (by omega) n).choose_spec.1
lemma v_o (n : ℕ) : v 2 (o n) = n := (v_surj (c := 2) (by omega) n).choose_spec.2

lemma replace_value {b n m : ℕ} (hb : 1 < b) (h : Replace b n m) {α : T} (c : C α < b)
    (hv : v b α = n) : v (b + 1) α = m := by
  obtain ⟨A, r⟩ := Arche.Lessons.OrdinalSets.Goodstein.annotate hb h
  obtain ⟨x, hx, cx, _, e1, e2⟩ := ofRep r
  have : (⟨x, hx⟩ : T) = α := v_inj hb (cx (by omega)) c (e1.trans hv.symm)
  rw [← this]; exact e2

/-- Step 3. The member with the index `k` belongs to an ordinal `α_k`, and `E` does not change. -/
lemma track {a : ℕ → ℕ} (f : Follows a) : ∀ k, (∀ i < k, a i ≠ 0) →
    ∃ α : T, C α < k + 2 ∧ v (k + 2) α = a k ∧ E α (k + 2) = E (o (a 0)) 2
  | 0, _ => ⟨o (a 0), C_o _, v_o _, rfl⟩
  | k + 1, h => by
    obtain ⟨α, c, hv, e⟩ := track f k fun i hi => h i (by omega)
    have pk : 0 < a k := Nat.pos_of_ne_zero (h k (by omega))
    obtain ⟨u, r, hu⟩ := f k pk
    have hv' := replace_value (by omega) r c hv
    have pα : 0 < α := pos_of_ne (by rintro rfl; rw [v_zero] at hv; omega)
    have cp := C_P (k + 2) pα
    refine ⟨P (k + 2) α, by omega, ?_, by rw [← e, E_pos pα]⟩
    obtain ⟨x, cx, hx⟩ := v_surj (c := k + 1 + 2) (by omega) (a (k + 1))
    have up : 0 < u := by
      rw [← hv', ← v_zero (k + 2 + 1)]
      exact (v_lt (by omega) (by rw [C_zero]; omega) (by omega)).2 pα
    have hv'' : v (k + 1 + 2) α = u := hv'
    have x1 : x < α := (v_lt (c := k + 1 + 2) (by omega) cx (by omega)).1 (by omega)
    have x2 := le_P x1 (b := k + 2) (by omega)
    have x3 := (v_lt (c := k + 1 + 2) (by omega) (by omega) (by omega)).2 (P_lt (k + 2) pα)
    rcases x2.lt_or_eq with l | rfl
    · have := (v_lt (c := k + 1 + 2) (by omega) cx (by omega)).2 l
      omega
    · exact hx

/-- Part (b): the first member that is `0` has the index `E(o(n), 2) - 2`. -/
lemma length {a : ℕ → ℕ} (f : Follows a) {k : ℕ} (h : ∀ i < k, a i ≠ 0) (z : a k = 0) :
    k = E (o (a 0)) 2 - 2 := by
  obtain ⟨α, c, hv, e⟩ := track f k h
  have : α = 0 := v_inj (c := k + 2) (by omega) c (by rw [C_zero]; omega) (by rw [hv, z, v_zero])
  rw [← e, this, E_zero]; omega

lemma first_zero {a : ℕ → ℕ} (f : Follows a) :
    a (E (o (a 0)) 2 - 2) = 0 ∧ ∀ i < E (o (a 0)) 2 - 2, a i ≠ 0 := by
  classical
  have ex : ∃ k, a k = 0 := Arche.Lessons.OrdinalSets.Goodstein.ends a f
  have h : ∀ i < Nat.find ex, a i ≠ 0 := fun i hi => Nat.find_min ex hi
  rw [← length f h (Nat.find_spec ex)]
  exact ⟨Nat.find_spec ex, h⟩

/-! ### Step 7: long sequences -/

lemma tow_values (j : ℕ) : v 2 (tow (j + 1)) = 2 ^ v 2 (tow j) ∧
    v 3 (tow (j + 1)) = 3 ^ v 3 (tow j) := by
  simp [v, tow, pow, value]

lemma two_le_t : ∀ j, 2 ≤ v 2 (tow (j + 1))
  | 0 => by decide
  | j + 1 => by
    rw [(tow_values (j + 1)).1]
    exact (two_le_t j).trans (Nat.lt_two_pow_self).le

lemma twice {t : ℕ} (h : 2 ≤ t) : 2 * 2 ^ t ≤ 3 ^ t := by
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t _ ih => rw [pow_succ, pow_succ]; omega

lemma u_ge : ∀ j, v 2 (tow (j + 3)) + v 2 (tow (j + 2)) ≤ v 3 (tow (j + 2))
  | 0 => by decide
  | j + 1 => by
    have ih := u_ge j
    have a := (tow_values (j + 2)).2
    have b := (tow_values (j + 3)).1
    have m : (3 : ℕ) ^ v 2 (tow (j + 3)) ≤ 3 ^ v 3 (tow (j + 2)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have t := twice (two_le_t (j + 2))
    have g : v 2 (tow (j + 3)) < 2 ^ v 2 (tow (j + 3)) := Nat.lt_two_pow_self
    change v 2 (tow (j + 3 + 1)) + v 2 (tow (j + 3)) ≤ v 3 (tow (j + 2 + 1))
    rw [a, b]
    change 2 * 2 ^ v 2 (tow (j + 3)) ≤ 3 ^ v 2 (tow (j + 3)) at t
    omega

/-- The starting numbers `t_{j+1} + t_j` with `j ≥ 2`. -/
def start (j : ℕ) : ℕ := v 2 (tow (j + 3)) + v 2 (tow (j + 2))

lemma lt_start (j : ℕ) : j < start j := by
  have : ∀ j, j < v 2 (tow (j + 2)) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      have := (tow_values (j + 2)).1
      have g : v 2 (tow (j + 2)) < 2 ^ v 2 (tow (j + 2)) := Nat.lt_two_pow_self
      change _ < v 2 (tow (j + 2 + 1))
      omega
  have := this j
  unfold start; omega

/-- `τ_{j+1} + τ_j` as one normal form. -/
lemma o_start (j : ℕ) : o (start j) = tow (j + 3) + tow (j + 2) ∧
    C (tow (j + 3) + tow (j + 2)) ≤ 2 := by
  have lt : (tow (j + 1)).1.repr < (tow (j + 2)).1.repr := by
    have := (v_lt (c := 2) (by omega) (by rw [C_tow]; omega) (by rw [C_tow]; omega)).1
      (show v 2 (tow (j + 1)) < v 2 (tow (j + 2)) by
        rw [show j + 2 = j + 1 + 1 from rfl, (tow_values (j + 1)).1]
        exact Nat.lt_two_pow_self)
    exact this
  have nf : (ONote.oadd (tow (j + 2)).1 1 (tow (j + 2)).1).NF := by
    refine .oadd (tow (j + 2)).2 1 (ONote.NF.below_of_lt' ?_ (tow (j + 2)).2)
    change (tow (j + 1 + 1)).repr < _
    rw [tow, repr_pow]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 lt
  have eq : (⟨_, nf⟩ : T) = tow (j + 3) + tow (j + 2) := by
    refine eq_of_repr ?_
    rw [NONote.repr_add, show tow (j + 3) = pow (tow (j + 2)) from rfl, repr_pow]
    simp [NONote.repr, ONote.repr]
  have c1 : coef (tow (j + 2)).1 = 1 := C_tow (j + 2)
  have c : C (⟨_, nf⟩ : T) = 1 := by simp [C, coef, c1]
  rw [← eq]
  refine ⟨v_inj (c := 2) (by omega) (C_o _) (by omega) ?_, by omega⟩
  rw [v_o]
  change _ = 2 ^ value 2 (tow (j + 2)).1 * ((1 : ℕ+) : ℕ) + value 2 (tow (j + 2)).1
  have := (tow_values (j + 2)).1
  simp only [v] at this
  simp [start, v, this]

lemma long (β : T) {j : ℕ} (h : β < tow (j + 3)) (c : C β ≤ start j) :
    E β (start j) + 3 ≤ E (o (start j)) 2 := by
  obtain ⟨eo, co⟩ := o_start j
  have one : start j + 2 ≤ E (tow (j + 2)) 2 := by
    have := E_ge (α := tow (j + 2)) ((zero_le _).trans_lt
      ((v_lt (c := 2) (x := 0) (by omega) (by rw [C_zero]; omega) (by rw [C_tow]; omega)).1
        (by rw [v_zero]; have := two_le_t (j + 1); exact lt_of_lt_of_le (by omega) this)))
      (b := 2) (by omega) (by rw [C_tow]; omega)
    have g := u_ge j
    unfold start
    change 2 + v 3 _ ≤ _ at this
    omega
  have B : Below (tow (j + 3)).1 (tow (j + 2)).1 := by
    intro e he
    change e ∈ [(tow (j + 2)).1] at he
    rw [List.mem_singleton] at he
    subst he
    exact (right_le_opow _ one_lt_omega0).trans_lt
      ((opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_succ _))
  have s1 := E_add_below (β := tow (j + 3)) (tow (j + 2)) 2 B co
  have s2 := (E_strictMono (tow (j + 3))).monotone one
  have s3 := E_drop h (b := start j + 2) (by omega)
  have s4 : E β (start j) + 3 ≤ E β (start j + 3) := by
    have a1 := E_lt_succ β (start j)
    have a2 := E_lt_succ β (start j + 1)
    have a3 := E_lt_succ β (start j + 2)
    change _ < E β (start j + 2) at a2
    change _ < E β (start j + 3) at a3
    omega
  rw [eo]
  exact s4.trans (s3.trans (s2.trans s1))

/-! ### The ordinals below `ε₀` -/

lemma covers (a : Ordinal.{0}) : a < ε₀ ↔ ∃ x : T, x.repr = a := by
  constructor
  · intro h
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      rcases eq_or_ne a 0 with rfl | ne
      · exact ⟨0, rfl⟩
      have low := opow_log_le_self ω ne
      have ea : log ω a < a := by
        refine lt_of_le_of_ne ((right_le_opow _ one_lt_omega0).trans low) fun e => ?_
        rw [e] at low
        exact (epsilon_zero_le_of_omega0_opow_le low).not_gt h
      have pp := opow_pos (log ω a) omega0_pos
      have rem := mod_lt a pp.ne'
      obtain ⟨⟨e, he⟩, re⟩ := ih _ ea (ea.trans h)
      obtain ⟨⟨r, hr⟩, rr⟩ := ih _ (rem.trans_le low) ((rem.trans_le low).trans h)
      obtain ⟨n, hn⟩ := lt_omega0.1 (div_opow_log_lt a one_lt_omega0)
      have np : 0 < n := by
        have := (Ordinal.div_pos pp.ne').2 low
        rw [hn] at this; exact_mod_cast this
      change e.repr = _ at re
      change r.repr = _ at rr
      refine ⟨⟨.oadd e ⟨n, np⟩ r, .oadd he _ (ONote.NF.below_of_lt' (by rwa [rr, re]) hr)⟩, ?_⟩
      change ω ^ e.repr * ((n : ℕ) : Ordinal) + r.repr = a
      rw [re, rr, ← hn, Ordinal.div_add_mod]
  · rintro ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := lt_tow x
    refine (lt_repr.1 hj).trans ?_
    clear hj
    induction j with
    | zero => rw [tow, repr_pow, repr_zero, opow_zero]; exact one_lt_omega0.trans (omega0_lt_epsilon 0)
    | succ j ih =>
      rw [tow, repr_pow]
      exact ((opow_lt_opow_iff_right one_lt_omega0).2 ih).trans_eq (omega0_opow_epsilon 0)

/-- `logic.sets.goodstein-length.proof`, parts (a) to (e). -/
theorem goodsteinLength :
    -- (a)
    (∀ b, 1 ≤ b → ∀ α : T, 0 < α → IsGreatest {β | β < α ∧ C β ≤ b} (P b α)) ∧
    ((∀ b, 1 ≤ b → E 0 b = b) ∧ (∀ b, 1 ≤ b → ∀ α, 0 < α → E α b = E (P b α) (b + 1)) ∧
      ∀ E' : T → ℕ → ℕ, (∀ b, 1 ≤ b → E' 0 b = b) →
        (∀ b, 1 ≤ b → ∀ α, 0 < α → E' α b = E' (P b α) (b + 1)) →
        ∀ α b, 1 ≤ b → E' α b = E α b) ∧
    -- (b)
    (∀ n, C (o n) < 2 ∧ (∃ u, Rep 2 n (o n).repr u) ∧ ∀ a : ℕ → ℕ, a 0 = n → Follows a →
      a (E (o n) 2 - 2) = 0 ∧ ∀ i < E (o n) 2 - 2, a i ≠ 0) ∧
    -- (c)
    (∀ α β b, E α b < E α (b + 1) ∧ (β ≤ α → E β b ≤ E α b) ∧
      (β < α → C β ≤ b → E β (b + 1) ≤ E α b)) ∧
    -- (d)
    (∀ β α : T, Dominates β α → ∀ b, C (β + α) ≤ b → E β (E α b) ≤ E (β + α) b) ∧
    -- (e)
    (∀ β : T, {n | ∀ a : ℕ → ℕ, a 0 = n → Follows a → ∀ k, a k = 0 → E β n < k}.Infinite) := by
  refine ⟨fun b _ α h => P_spec b h, ⟨fun b _ => E_zero b, fun b _ α h => E_pos h b, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro E' z s α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro b hb
      rcases eq_or_ne α 0 with rfl | h
      · rw [z b hb, E_zero]
      · have p := pos_of_ne h
        rw [s b hb α p, E_pos p, ih _ (P_lt b p) _ (by omega)]
  · intro n
    refine ⟨C_o n, ⟨value 3 (o n).1, ?_⟩, fun a h f => ?_⟩
    · have := toRep (c := 2) (by omega) (o n).1 (o n).2 (C_o n)
      rwa [show value 2 (o n).1 = n from v_o n] at this
    · subst h; exact first_zero f
  · exact fun α β b => ⟨E_lt_succ α b, fun h => E_mono h b, fun h c => E_drop h c⟩
  · exact fun β α h b c => E_add_below α b (below_of_dominates h) c
  · intro β
    rw [Set.infinite_iff_exists_gt]
    intro M
    obtain ⟨i, hi⟩ := lt_tow β
    let j := max M (max i (C β))
    have hj : β < tow (j + 3) := hi.trans_le (tow_mono (by omega))
    have ls := lt_start j
    refine ⟨start j, ?_, by omega⟩
    intro a h f k hk
    have big := long β hj (by omega)
    have := (first_zero f).2
    rw [h] at this
    by_contra! hle
    exact this k (by omega) hk

end Arche.Lessons.OrdinalsAndArithmetic.GoodsteinLength
