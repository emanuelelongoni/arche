import Arche.Lessons.GeoCoordinates.Finite
import Arche.Lessons.Designs.FalseParameters

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.geo.affine.coordinates.nine-players`, stated in the section
"What a picture says about calculation".

That there is no affine plane with 36 points is reduced to the lesson on Steiner systems, which
excludes a system of blocks of six on 36 points by the argument of Bruck and Ryser. For this one
needs that every line of an affine plane with 36 points has 6 points; it is shown first.
-/

namespace Arche.Developments.NinePlayers.Claim8
open Arche.Lessons.GeoCoordinates.Plane Arche.Lessons.GeoCoordinates.Plane.AffinePlane

section
variable {P : Type*} {A : AffinePlane P} {l m k : Set P}

/-- The parallels to `k` project `l` to `m`, one to one, if `k` is parallel to neither. -/
lemma project (hl : l ∈ A.lines) (hm : m ∈ A.lines) (hk : k ∈ A.lines) (kl : ¬ Par k l)
    (km : ¬ Par k m) : ∃ f : l → m, Function.Injective f := by
  have ex : ∀ x : l, ∃ y : m, y.1 ∈ A.pl k x.1 := fun x => by
    obtain ⟨y, a, b⟩ := meet (l := A.pl k x.1) (m := m) fun h =>
      km (par_trans hk (pl_line hk _) hm (pl_par hk _).symm h)
    exact ⟨⟨y, b⟩, a⟩
  choose f hf using ex
  refine ⟨f, fun x y e => Subtype.ext ?_⟩
  have h1 := hf x
  have h2 := hf y
  rw [← e] at h2
  have same : A.pl k x.1 = A.pl k y.1 := (pl_same hk h1).symm.trans (pl_same hk h2)
  refine one (pl_line hk x.1) hl (fun h => kl ?_) (pl_mem hk _) x.2 (same.symm ▸ pl_mem hk _) y.2
  exact h ▸ (pl_par hk x.1).symm

/-- All lines of an affine plane have the same number of points. -/
lemma card_line [Finite P] (hl : l ∈ A.lines) (hm : m ∈ A.lines) : Nat.card l = Nat.card m := by
  by_cases e : l = m
  · rw [e]
  have pick : ∀ {l m : Set P}, l ∈ A.lines → m ∈ A.lines → l ≠ m → ∃ x ∈ l, x ∉ m := by
    intro l m hl hm e
    obtain ⟨p, hp, q, hq, pq⟩ := two_points hl
    by_contra h; push Not at h
    exact pq (one hl hm e hp (h p hp) hq (h q hq))
  obtain ⟨a, al, am⟩ := pick hl hm e
  obtain ⟨b, bm, bl⟩ := pick hm hl (Ne.symm e)
  have ab : a ≠ b := ne_of al bl
  have kl : ¬ Par (A.ln a b) l := cross hl al bl
  have km : ¬ Par (A.ln a b) m := by rw [ln_comm]; exact cross hm bm am
  obtain ⟨f, hf⟩ := project hl hm (ln_line ab) kl km
  obtain ⟨g, hg⟩ := project hm hl (ln_line ab) km kl
  exact le_antisymm (Nat.card_le_card_of_injective f hf) (Nat.card_le_card_of_injective g hg)

/-- A plane in which a line has `n` points has `n ^ 2` points. -/
lemma card_plane [Finite P] (hl : l ∈ A.lines) : Nat.card P = Nat.card l ^ 2 := by
  obtain ⟨o, ho, -⟩ := two_points hl
  obtain ⟨r, hr⟩ := off (A := A) hl
  have or' := ne_of ho hr
  have hm := ln_line (A := A) or'
  have n : ¬ Par (A.ln o r) l := cross hl ho hr
  have two : Nat.card l ^ 2 = Nat.card (A.ln o r : Set P) * Nat.card l := by
    rw [sq, card_line hl hm]
  rw [two]
  -- every point is given by its two projections, to `l` and to `m`
  have ex : ∀ x : Prod (A.ln o r : Set P) l, ∃ p, p ∈ A.pl l x.1.1 ∧ p ∈ A.pl (A.ln o r) x.2.1 :=
    fun x => meet fun h => n (par_trans hm (pl_line hm _) hl (pl_par hm _).symm
      (par_trans (pl_line hm _) (pl_line hl _) hl h.symm (pl_par hl _)))
  choose f hf using ex
  have np : ∀ x y, ¬ Par (A.pl l x) (A.pl (A.ln o r) y) := fun x y h =>
    n (par_trans hm (pl_line hm _) hl (pl_par hm _).symm
      (par_trans (pl_line hm _) (pl_line hl _) hl h.symm (pl_par hl _)))
  have bij : Function.Bijective f := by
    constructor
    · rintro x y e
      have h1 := hf x
      have h2 := hf y
      rw [← e] at h2
      have s1 : A.pl l x.1.1 = A.pl l y.1.1 := (pl_same hl h1.1).symm.trans (pl_same hl h2.1)
      have s2 : A.pl (A.ln o r) x.2.1 = A.pl (A.ln o r) y.2.1 :=
        (pl_same hm h1.2).symm.trans (pl_same hm h2.2)
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · exact one (pl_line hl x.1.1) hm (fun h => n (h ▸ pl_par hl x.1.1)) (pl_mem hl _)
          x.1.2 (s1.symm ▸ pl_mem hl _) y.1.2
      · exact one (pl_line hm x.2.1) hl (fun h => n (h ▸ (pl_par hm x.2.1).symm)) (pl_mem hm _)
          x.2.2 (s2.symm ▸ pl_mem hm _) y.2.2
    · intro p
      obtain ⟨u, u1, u2⟩ := meet (l := A.pl l p) (m := A.ln o r) fun h =>
        n (par_trans hm (pl_line hl _) hl h.symm (pl_par hl _))
      obtain ⟨v, v1, v2⟩ := meet (l := A.pl (A.ln o r) p) (m := l) fun h =>
        n (par_trans hm (pl_line hm _) hl (pl_par hm _).symm h)
      refine ⟨(⟨u, u2⟩, ⟨v, v2⟩), ?_⟩
      have h := hf (⟨u, u2⟩, ⟨v, v2⟩)
      have s1 : A.pl l u = A.pl l p := pl_same hl u1
      have s2 : A.pl (A.ln o r) v = A.pl (A.ln o r) p := pl_same hm v1
      have h1 := h.1
      have h2 := h.2
      rw [show A.pl l (⟨u, u2⟩ : (A.ln o r : Set P)).1 = A.pl l p from s1] at h1
      rw [show A.pl (A.ln o r) (⟨v, v2⟩ : l).1 = A.pl (A.ln o r) p from s2] at h2
      exact one (pl_line hl p) (pl_line hm p) (fun e => np p p (Or.inl e)) h1 h2 (pl_mem hl p)
        (pl_mem hm p)
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod]

open Finset in
/-- There is no affine plane with 36 points. -/
lemma no_thirty_six (A : AffinePlane P) : Nat.card P ≠ 36 := by
  classical
  intro c
  have : Finite P := Nat.finite_of_card_ne_zero (by omega)
  let e : P ≃ Fin 36 := Finite.equivFinOfCardEq c
  -- the blocks are the lines, as sets of names in `Fin 36`
  let J : Type := {s : Finset (Fin 36) // ∃ l ∈ A.lines, ∀ x, x ∈ s ↔ e.symm x ∈ l}
  have six : ∀ l ∈ A.lines, Nat.card l = 6 := fun l hl => by
    have h := card_plane hl
    rw [c] at h
    nlinarith [sq_nonneg (Nat.card l - 6 : ℤ)]
  let : Fintype J := Fintype.ofFinite J
  refine (Arche.Lessons.Designs.FalseParameters.witness (X := Fin 36) (J := J)
    (Fintype.card_fin 36)).2.2.false
    { block := fun j => j.1
      lower := by norm_num
      middle := by norm_num
      upper := by rw [Fintype.card_fin]; norm_num
      positive := le_rfl
      size := ?_
      cover := ?_ }
  · rintro ⟨s, l, hl, h⟩
    rw [← six l hl, ← Nat.card_congr (e.symm.subtypeEquiv h), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  · intro T hT
    obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp hT
    obtain ⟨l, ⟨hl, xl, yl⟩, u⟩ := A.join (e.symm x) (e.symm y) (e.symm.injective.ne xy)
    refine card_eq_one.mpr ⟨⟨univ.filter fun z => e.symm z ∈ l, l, hl, by simp⟩, ?_⟩
    ext ⟨s, m, hm, h⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton, insert_subset_iff,
      singleton_subset_iff]
    constructor
    · rintro ⟨a, b⟩
      have := u m ⟨hm, (h x).mp a, (h y).mp b⟩
      refine Subtype.ext (Finset.ext fun z => ?_)
      rw [h z, this]; simp
    · intro q
      rw [show s = _ from congrArg Subtype.val q]
      simp [xl, yl]

end

/-- The theorem of Wedderburn, and the number of elements of a finite field. -/
lemma finite_ring (K : Type*) [DivisionRing K] [Finite K] : (∀ x y : K, x * y = y * x) ∧
    IsPrimePow (Nat.card K) ∧ Nat.card (K × K) = Nat.card K ^ 2 := by
  have comm := Arche.Lessons.NoncommutativeRings.WedderburnLittle.commutative K
  refine ⟨comm, ?_, by rw [Nat.card_prod, sq]⟩
  let : Field K := { (inferInstance : DivisionRing K) with mul_comm := comm }
  let : Fintype K := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.isPrimePow_card K

/-- The claim `m8`. -/
theorem certificate :
    -- a finite division ring `K` is commutative, its number of elements is a power `q` of a prime
    -- number, and `K × K` has `q ^ 2` points
    (∀ (K : Type*) [DivisionRing K] [Finite K], (∀ x y : K, x * y = y * x) ∧
      IsPrimePow (Nat.card K) ∧ Nat.card (K × K) = Nat.card K ^ 2) ∧
    -- 6 and 10 are not powers of a prime number
    ¬ IsPrimePow 6 ∧ ¬ IsPrimePow 10 ∧
    -- so no plane `K × K` has 36 or 100 points
    (∀ (K : Type*) [DivisionRing K], Nat.card (K × K) ≠ 6 ^ 2 ∧ Nat.card (K × K) ≠ 10 ^ 2) ∧
    -- there is no affine plane at all with 36 points
    ∀ (P : Type*), AffinePlane P → Nat.card P ≠ 36 := by
  have six : ¬ IsPrimePow 6 := by
    rw [isPrimePow_nat_iff_bounded]; decide
  have ten : ¬ IsPrimePow 10 := by
    rw [isPrimePow_nat_iff_bounded]; decide
  refine ⟨finite_ring, six, ten, fun K _ => ?_, fun P A => no_thirty_six A⟩
  have go : ∀ n, 0 < n → ¬ IsPrimePow n → Nat.card (K × K) ≠ n ^ 2 := fun n n0 h e => by
    rw [Nat.card_prod, ← sq] at e
    have k : Nat.card K = n := Nat.pow_left_injective (n := 2) (by norm_num) e
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    exact h (k ▸ (finite_ring K).2.1)
  exact ⟨go 6 (by norm_num) six, go 10 (by norm_num) ten⟩

end Arche.Developments.NinePlayers.Claim8
