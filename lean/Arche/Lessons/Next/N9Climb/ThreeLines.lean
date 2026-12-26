import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# An ideal covered by three smaller ones

Certificate for `ring.climb.eg-three-lines`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.ThreeLines

open MvPolynomial

/-- The ideal `(x², xy, y²)` of `𝔽₂[x, y]`. -/
noncomputable def J : Ideal (MvPolynomial (Fin 2) (ZMod 2)) := Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}

/-- The ring `𝔽₂[x, y] / (x², xy, y²)`. -/
abbrev R : Type := MvPolynomial (Fin 2) (ZMod 2) ⧸ J

/-- The class of `x`. -/
noncomputable def x : R := Ideal.Quotient.mk J (X 0)
/-- The class of `y`. -/
noncomputable def y : R := Ideal.Quotient.mk J (X 1)
/-- The class of a constant. -/
noncomputable def k (c : ZMod 2) : R := Ideal.Quotient.mk J (C c)

theorem xx : x * x = 0 := by
  rw [x, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← sq]
  exact Ideal.subset_span (by simp)

theorem xy : x * y = 0 := by
  rw [x, y, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

theorem yy : y * y = 0 := by
  rw [y, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← sq]
  exact Ideal.subset_span (by simp)

theorem k_zero : k 0 = 0 := by simp [k]
theorem k_one : k 1 = 1 := by simp [k]
theorem k_add (c d : ZMod 2) : k (c + d) = k c + k d := by simp [k]
theorem k_mul (c d : ZMod 2) : k (c * d) = k c * k d := by simp [k]

/-- The elements `c + dx + ey`. -/
noncomputable def el (p : ZMod 2 × ZMod 2 × ZMod 2) : R := k p.1 + k p.2.1 * x + k p.2.2 * y

/-- Every element of the ring is `c + dx + ey`. -/
theorem el_surjective : Function.Surjective el := by
  intro r
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨(c, 0, 0), by simp [el, k]⟩
  | add f g hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    refine ⟨p + q, ?_⟩
    rw [map_add, ← hp, ← hq]
    simp only [el, Prod.fst_add, Prod.snd_add, k_add]
    ring
  | mul_X f i hf =>
    obtain ⟨p, hp⟩ := hf
    rw [map_mul, ← hp]
    fin_cases i
    · refine ⟨(0, p.1, 0), ?_⟩
      change _ = el p * x
      simp only [el, k_zero]
      linear_combination -(k p.2.1) * xx - k p.2.2 * xy
    · refine ⟨(0, 0, p.1), ?_⟩
      change _ = el p * y
      simp only [el, k_zero]
      linear_combination -(k p.2.1) * xy - k p.2.2 * yy

/-- The triples `(c, (d, e))` with `(d, e)(d', e') = 0`, a ring in which `x` and `y` are visible. -/
abbrev Model : Type := TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)

/-- The polynomials act on the model by `x ↦ (1, 0)` and `y ↦ (0, 1)`. -/
noncomputable def toModel : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] Model :=
  aeval ![TrivSqZeroExt.inr (1, 0), TrivSqZeroExt.inr (0, 1)]

theorem J_le : J ≤ RingHom.ker toModel.toRingHom := by
  refine Ideal.span_le.mpr ?_
  rintro f (rfl | rfl | rfl) <;>
    simp [toModel, RingHom.mem_ker, sq]

/-- The map from the quotient to the model. -/
noncomputable def model : R →+* Model := Ideal.Quotient.lift J toModel.toRingHom J_le

theorem model_el (p : ZMod 2 × ZMod 2 × ZMod 2) : model (el p) =
    TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr (p.2.1, p.2.2) := by
  have hx : model x = TrivSqZeroExt.inr (1, 0) := by simp [model, x, toModel]
  have hy : model y = TrivSqZeroExt.inr (0, 1) := by simp [model, y, toModel]
  have hk : ∀ c, model (k c) = TrivSqZeroExt.inl c := fun c => by
    simp [model, k, toModel, TrivSqZeroExt.algebraMap_eq_inl]
  rw [el, map_add, map_add, map_mul, map_mul, hx, hy, hk, hk, hk]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp
  · simp

/-- The elements `c + dx + ey` are different from one another. -/
theorem el_injective : Function.Injective el := by
  intro p q h
  have := congrArg model h
  rw [model_el, model_el] at this
  have h1 := congrArg TrivSqZeroExt.fst this
  have h2 := congrArg TrivSqZeroExt.snd this
  exact Prod.ext (by simpa using h1) (by simpa using h2)

/-- The ring has eight elements. -/
theorem card_R : Nat.card R = 8 := by
  rw [← Nat.card_congr (Equiv.ofBijective el ⟨el_injective, el_surjective⟩)]
  simp

/-- The ideal `(x, y)`. -/
noncomputable def M : Ideal R := Ideal.span {x, y}

/-- If `x` and `y` kill `m`, then `(c + dx + ey) m = cm`, which is `0` or `m`. -/
theorem el_mul {m : R} (hx : x * m = 0) (hy : y * m = 0) (r : R) : r * m = 0 ∨ r * m = m := by
  obtain ⟨⟨c, d, e⟩, rfl⟩ := el_surjective r
  have h : el (c, d, e) * m = k c * m := by
    simp only [el]
    linear_combination k d * hx + k e * hy
  rw [h]
  have two : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases two c with rfl | rfl
  · left; rw [k_zero, zero_mul]
  · right; rw [k_one, one_mul]

/-- `M` consists of `0, x, y, x + y`. -/
theorem M_eq : (M : Set R) = {0, x, y, x + y} := by
  ext m
  constructor
  · intro hm
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hm
    have hx := el_mul (m := x) xx (by rw [mul_comm]; exact xy) a
    have hy := el_mul (m := y) xy yy b
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> simp
  · have hx : x ∈ M := Ideal.subset_span (by simp)
    have hy : y ∈ M := Ideal.subset_span (by simp)
    rintro (rfl | rfl | rfl | rfl)
    exacts [M.zero_mem, hx, hy, M.add_mem hx hy]

/-- The product of any two elements of `M` is `0`. -/
theorem M_mul {m n : R} (hm : m ∈ M) (hn : n ∈ M) : m * n = 0 := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hm
  obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hn
  linear_combination a * c * xx + (a * d + b * c) * xy + b * d * yy

/-- For `m ∈ M` the multiples of `m` are `0` and `m`. -/
theorem line {m : R} (hm : m ∈ M) : (Ideal.span {m} : Set R) = {0, m} := by
  ext r
  rw [SetLike.mem_coe, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    exact el_mul (M_mul (Ideal.subset_span (by simp)) hm) (M_mul (Ideal.subset_span (by simp)) hm) a
  · rintro (rfl | rfl)
    exacts [⟨0, zero_mul _⟩, ⟨1, one_mul _⟩]

theorem x_mem : x ∈ M := Ideal.subset_span (by simp)
theorem y_mem : y ∈ M := Ideal.subset_span (by simp)

theorem el_x : el (0, 1, 0) = x := by simp [el, k_zero, k_one]
theorem el_y : el (0, 0, 1) = y := by simp [el, k_zero, k_one]
theorem el_xy : el (0, 1, 1) = x + y := by simp [el, k_zero, k_one]
theorem el_0 : el (0, 0, 0) = 0 := by simp [el, k_zero]

theorem x_ne : x ≠ 0 := by rw [← el_x, ← el_0]; exact el_injective.ne (by decide)
theorem y_ne : y ≠ 0 := by rw [← el_y, ← el_0]; exact el_injective.ne (by decide)
theorem x_ne_y : x ≠ y := by rw [← el_x, ← el_y]; exact el_injective.ne (by decide)

/-- `x` is not in `{0, y}`. -/
theorem x_notMem_y : x ∉ Ideal.span {y} := by
  rw [← SetLike.mem_coe, line y_mem]
  rintro (h | h)
  exacts [x_ne h, x_ne_y h]

theorem y_notMem_x : y ∉ Ideal.span {x} := by
  rw [← SetLike.mem_coe, line x_mem]
  rintro (h | h)
  exacts [y_ne h, x_ne_y h.symm]

theorem x_notMem_xy : x ∉ Ideal.span {x + y} := by
  rw [← SetLike.mem_coe, line (M.add_mem x_mem y_mem)]
  rintro (h | h)
  exacts [x_ne h, y_ne (left_eq_add.mp h)]

/-- An ideal without an element of `M` is not prime, because the square of the element is `0`.  So
every prime ideal contains `M`. -/
theorem M_le_of_prime {P : Ideal R} (hP : P.IsPrime) : M ≤ P := fun m hm => by
  have : m * m ∈ P := (M_mul hm hm).symm ▸ P.zero_mem
  exact (hP.mem_or_mem this).elim id id

/-- The elements outside `M` are the `1 + dx + ey`, which are units. -/
theorem isUnit_of_notMem {r : R} (hr : r ∉ M) : IsUnit r := by
  obtain ⟨⟨c, d, e⟩, rfl⟩ := el_surjective r
  have hn : k d * x + k e * y ∈ M :=
    M.add_mem (M.mul_mem_left _ x_mem) (M.mul_mem_left _ y_mem)
  have two : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases two c with rfl | rfl
  · refine absurd ?_ hr
    simpa [el, k_zero] using hn
  · refine IsUnit.of_mul_eq_one (1 - (k d * x + k e * y)) ?_
    simp only [el, k_one]
    linear_combination -(M_mul hn hn)

theorem one_notMem : (1 : R) ∉ M := fun h => by
  have := M_mul h x_mem
  rw [one_mul] at this
  exact x_ne this

/-- `M` is the only prime ideal. -/
theorem prime_iff (P : Ideal R) : P.IsPrime ↔ P = M := by
  constructor
  · intro hP
    refine le_antisymm (fun r hr => ?_) (M_le_of_prime hP)
    by_contra h
    exact hP.ne_top (P.eq_top_of_isUnit_mem hr (isUnit_of_notMem h))
  · rintro rfl
    refine ⟨(Ideal.ne_top_iff_one M).mpr one_notMem, fun {a b} hab => ?_⟩
    by_contra h
    push Not at h
    obtain ⟨u, hu⟩ := (isUnit_of_notMem h.1).mul (isUnit_of_notMem h.2)
    exact one_notMem ((Ideal.eq_top_iff_one M).mp (M.eq_top_of_isUnit_mem hab ⟨u, hu⟩))

/-- With two ideals this cannot happen, in any ring. -/
theorem two_ideals {S : Type*} [Ring S] {N A B : Ideal S} (h : (N : Set S) ⊆ A ∪ B) :
    N ≤ A ∨ N ≤ B := by
  by_contra no
  push Not at no
  obtain ⟨a, haN, haA⟩ := not_le_iff_exists_mem_notMem.mp no.1
  obtain ⟨b, hbN, hbB⟩ := not_le_iff_exists_mem_notMem.mp no.2
  have ha : a ∈ B := (h haN).resolve_left haA
  have hb : b ∈ A := (h hbN).resolve_right hbB
  rcases h (N.add_mem haN hbN) with hs | hs
  · exact haA ((A.add_mem_iff_left hb).mp hs)
  · exact hbB ((B.add_mem_iff_right ha).mp hs)

universe u

/-- Certificate for `ring.climb.eg-three-lines`. -/
theorem three_lines :
    -- the eight elements `c + dx + ey`
    (Function.Bijective fun p : ZMod 2 × ZMod 2 × ZMod 2 => k p.1 + k p.2.1 * x + k p.2.2 * y) ∧
    Nat.card R = 8 ∧
    -- the ideal `M = (x, y)`
    (M : Set R) = {0, x, y, x + y} ∧
    (∀ m ∈ M, ∀ n ∈ M, m * n = 0) ∧
    -- the three ideals
    (∀ m ∈ M, (Ideal.span {m} : Set R) = {0, m}) ∧
    (M : Set R) = (Ideal.span {x} : Set R) ∪ (Ideal.span {y} : Set R) ∪ (Ideal.span {x + y} : Set R) ∧
    (∀ m : R, m ∈ ({x, y, x + y} : Set R) → ¬ M ≤ Ideal.span {m} ∧ ¬ (Ideal.span {m}).IsPrime) ∧
    (x ^ 2 = 0 ∧ x ∉ Ideal.span {y}) ∧
    -- the only prime ideal
    (∀ P : Ideal R, P.IsPrime ↔ P = M) ∧
    -- two ideals
    (∀ (S : Type u) [CommRing S] (N A B : Ideal S), (N : Set S) ⊆ A ∪ B → N ≤ A ∨ N ≤ B) := by
  have lines : ∀ m : R, m ∈ ({x, y, x + y} : Set R) → ¬ M ≤ Ideal.span {m} := by
    rintro m (rfl | rfl | rfl) h
    · exact y_notMem_x (h y_mem)
    · exact x_notMem_y (h x_mem)
    · exact x_notMem_xy (h x_mem)
  refine ⟨⟨el_injective, el_surjective⟩, card_R, M_eq, fun m hm n hn => M_mul hm hn,
    fun m => line, ?_, fun m hm => ⟨lines m hm, fun hP => lines m hm (M_le_of_prime hP)⟩,
    ⟨by rw [sq, xx], x_notMem_y⟩, prime_iff, fun S _ N A B => two_ideals⟩
  rw [line x_mem, line y_mem, line (M.add_mem x_mem y_mem), M_eq]
  ext r
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end Arche.Lessons.Next.N9Climb.ThreeLines
