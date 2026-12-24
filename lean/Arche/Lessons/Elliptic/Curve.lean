import Arche.Lessons.Elliptic.Shared
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open PeriodPair Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Elliptic.Curve

open Shared
variable (L : PeriodPair)

/-- The affine cubic. -/
def Affine (p : ℂ × ℂ) : Prop := p.2^2 = 4*p.1^3 - L.g₂*p.1 - L.g₃

/-- The set `E`: the points of the affine cubic and one further point `none`. -/
abbrev E := Option {p : ℂ × ℂ // Affine L p}

/-- The values lie in the affine cubic, by the differential equation. -/
lemma onCurve {z : ℂ} (hz : z ∉ L.lattice) : Affine L (℘[L] z, ℘'[L] z) :=
  L.derivWeierstrassP_sq z hz

open Classical in
def point (z : ℂ) : E L :=
  if hz : z ∈ L.lattice then none else some ⟨(℘[L] z, ℘'[L] z), onCurve L hz⟩

lemma point_of_mem {z : ℂ} (hz : z ∈ L.lattice) : point L z = none := by simp [point, hz]

lemma point_of_notMem {z : ℂ} (hz : z ∉ L.lattice) :
    point L z = some ⟨(℘[L] z, ℘'[L] z), onCurve L hz⟩ := by simp [point, hz]

/-- The point depends only on the class of the parameter. -/
lemma periodic {z w : ℂ} (h : z - w ∈ L.lattice) : point L z = point L w := by
  have e : w + (⟨z - w, h⟩ : L.lattice) = z := by simp
  have he : z ∈ L.lattice ↔ w ∈ L.lattice := by
    rw [← e]; exact shift_iff h
  by_cases hw : w ∈ L.lattice
  · rw [point_of_mem L hw, point_of_mem L (he.2 hw)]
  · rw [point_of_notMem L hw, point_of_notMem L (mt he.1 hw)]
    have h1 := L.weierstrassP_add_coe w ⟨z - w, h⟩
    have h2 := L.derivWeierstrassP_add_coe w ⟨z - w, h⟩
    rw [e] at h1 h2
    simp only [h1, h2]

/-- The map from the classes modulo the lattice to `E`. -/
def map : (ℂ ⧸ L.lattice) → E L :=
  Quotient.lift (point L) fun _ _ h => periodic L ((Submodule.quotientRel_def _).1 h)

lemma map_mk (z : ℂ) : map L (Submodule.Quotient.mk z) = point L z := rfl

/-- `℘` takes every value: `℘ - x` has two zeros in the parallelogram. -/
lemma value (x : ℂ) : ∃ z ∉ L.lattice, ℘[L] z = x := by
  have hP := poleP L x
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < (zeros L _).card by rw [hP.card]; simp)
  obtain ⟨h1, h2, -⟩ := hP.mem_zeros hz
  exact ⟨z, h1, sub_eq_zero.1 h2⟩

/-- Every point of `E` is reached: solve the first equation, then choose the sign. -/
lemma onto : Function.Surjective (map L) := by
  rintro (_ | ⟨⟨x, y⟩, he⟩)
  · exact ⟨Submodule.Quotient.mk 0, by rw [map_mk, point_of_mem L (zero_mem _)]⟩
  · obtain ⟨z, hz, rfl⟩ := value L x
    have hs : ℘'[L] z ^ 2 = y^2 := (onCurve L hz).trans (Eq.symm he)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · subst h
      exact ⟨Submodule.Quotient.mk z, by rw [map_mk, point_of_notMem L hz]⟩
    · have hn : -z ∉ L.lattice := by simpa using hz
      refine ⟨Submodule.Quotient.mk (-z), ?_⟩
      rw [map_mk, point_of_notMem L hn]
      simp [L.derivWeierstrassP_neg, h]

/-- The three half periods are zeros of `℘'`, which has the order three. So every zero is
equivalent to a half period, and opposite zeros are equivalent. -/
lemma zeroHalf {z : ℂ} (hz : z ∉ L.lattice) (h : ℘'[L] z = 0) : z + z ∈ L.lattice := by
  classical
  have hf : PoleAt L ℘'[L] 3 := by simpa using poleLine L 0 0
  have half (α β : ℚ) : (α : ℂ) * L.ω₁ + β * L.ω₂ ∈ L.lattice ↔ α.den = 1 ∧ β.den = 1 :=
    L.mul_ω₁_add_mul_ω₂_mem_lattice
  have n₁ : L.ω₁/2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have n₂ : L.ω₂/2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have n₃ : (L.ω₁+L.ω₂)/2 ∉ L.lattice := by
    rw [show (L.ω₁+L.ω₂)/2 = ((1/2 : ℚ) : ℂ)*L.ω₁ + ((1/2 : ℚ) : ℂ)*L.ω₂ by push_cast; ring, half]
    norm_num
  have d₁₂ : L.ω₁/2 - L.ω₂/2 ∉ L.lattice := by
    rw [show L.ω₁/2 - L.ω₂/2 = ((1/2 : ℚ) : ℂ)*L.ω₁ + ((-1/2 : ℚ) : ℂ)*L.ω₂ by push_cast; ring, half]
    norm_num
  have d₁₃ : L.ω₁/2 - (L.ω₁+L.ω₂)/2 ∉ L.lattice := fun h => n₂ (by
    convert L.lattice.neg_mem h using 1; ring)
  have d₂₃ : L.ω₂/2 - (L.ω₁+L.ω₂)/2 ∉ L.lattice := fun h => n₁ (by
    convert L.lattice.neg_mem h using 1; ring)
  have s₁ : L.ω₁/2 + L.ω₁/2 ∈ L.lattice := by simpa using L.ω₁_mem_lattice
  have s₂ : L.ω₂/2 + L.ω₂/2 ∈ L.lattice := by simpa using L.ω₂_mem_lattice
  have s₃ : (L.ω₁+L.ω₂)/2 + (L.ω₁+L.ω₂)/2 ∈ L.lattice := by
    simpa using add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  have hs : ({rep L (L.ω₁/2), rep L (L.ω₂/2), rep L ((L.ω₁+L.ω₂)/2)} : Multiset ℂ)
      ≤ zeros L ℘'[L] := by
    rw [← rep_eq_iff] at d₁₂ d₁₃ d₂₃
    rw [Multiset.le_iff_subset (by simp [d₁₂, d₁₃, d₂₃])]
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [(hf.mem_iff n₁).2 (halfZero L s₁), (hf.mem_iff n₂).2 (halfZero L s₂),
      (hf.mem_iff n₃).2 (halfZero L s₃)]
  have he := Multiset.eq_of_le_of_card_le hs (by rw [hf.card]; simp)
  have hm := (hf.mem_iff hz).2 h
  rw [← he] at hm
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
    rep_eq_iff] at hm
  have double {η : ℂ} (hη : η + η ∈ L.lattice) (e : z - η ∈ L.lattice) : z + z ∈ L.lattice := by
    convert add_mem (add_mem e e) hη using 1
    ring
  rcases hm with e | e | e
  exacts [double s₁ e, double s₂ e, double s₃ e]

/-- Parameters with the same image are equivalent. -/
lemma oneToOne : Function.Injective (map L) := by
  rintro ⟨z⟩ ⟨w⟩ h
  change point L z = point L w at h
  apply (Submodule.Quotient.eq L.lattice).2
  by_cases hz : z ∈ L.lattice <;> by_cases hw : w ∈ L.lattice
  · exact sub_mem hz hw
  · simp [point_of_mem L hz, point_of_notMem L hw] at h
  · simp [point_of_notMem L hz, point_of_mem L hw] at h
  · rw [point_of_notMem L hz, point_of_notMem L hw] at h
    simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rcases sameP L hz hw h1 with e | e
    · exact e
    · -- `z` is equivalent to `-w`, so `℘' z = -℘' w = -℘' z`
      have h3 := L.derivWeierstrassP_add_coe (-w) ⟨_, e⟩
      change ℘'[L] (-w + (z + w)) = _ at h3
      rw [show -w + (z + w) = z by ring, L.derivWeierstrassP_neg, ← h2] at h3
      have := zeroHalf L hz (CharZero.eq_neg_self_iff.mp h3)
      convert sub_mem this e using 1
      ring

/-- Three points with a common line `y = Ax + B` are collinear. -/
lemma onLine {A B : ℂ} {p q r : ℂ × ℂ} (hp : p.2 = A * p.1 + B) (hq : q.2 = A * q.1 + B)
    (hr : r.2 = A * r.1 + B) : Collinear ℂ ({p, q, r} : Set (ℂ × ℂ)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(0, B), (1, A), ?_⟩
  have key (s : ℂ × ℂ) (hs : s.2 = A * s.1 + B) : ∃ t : ℂ, s = t • ((1, A) : ℂ × ℂ) +ᵥ ((0, B) : ℂ × ℂ) :=
    ⟨s.1, Prod.ext (by simp [vadd_eq_add]) (by simp [vadd_eq_add, hs, mul_comm])⟩
  rintro s (rfl | rfl | rfl)
  exacts [key _ hp, key _ hq, key _ hr]

/-- Collinear points have a common first coordinate or a common line `y = Ax + B`. -/
lemma lines {p q r : ℂ × ℂ} (h : Collinear ℂ ({p, q, r} : Set (ℂ × ℂ))) :
    (p.1 = q.1 ∧ p.1 = r.1) ∨ ∃ A B, p.2 = A * p.1 + B ∧ q.2 = A * q.1 + B ∧ r.2 = A * r.1 + B := by
  obtain ⟨o, d, hd⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 h
  obtain ⟨a, rfl⟩ := hd p (by simp)
  obtain ⟨b, rfl⟩ := hd q (by simp)
  obtain ⟨c, rfl⟩ := hd r (by simp)
  by_cases h0 : d.1 = 0
  · left; simp [h0]
  · right
    refine ⟨d.2/d.1, o.2 - d.2/d.1*o.1, ?_, ?_, ?_⟩ <;>
    · simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring

/-- ana.elliptic.curve.proof, step 2. Lines through three inequivalent points. -/
theorem collinear (u v w : ℂ) (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) (hw : w ∉ L.lattice)
    (huv : u - v ∉ L.lattice) (huw : u - w ∉ L.lattice) (hvw : v - w ∉ L.lattice) :
    Collinear ℂ ({(℘[L] u, ℘'[L] u), (℘[L] v, ℘'[L] v), (℘[L] w, ℘'[L] w)} : Set (ℂ × ℂ)) ↔
      u + v + w ∈ L.lattice := by
  constructor
  · intro h
    rcases lines h with ⟨h1, h2⟩ | ⟨A, B, h1, h2, h3⟩
    · -- a line `x = c` contains at most two of the points
      exfalso
      have e1 := (sameP L hu hv h1).resolve_left huv
      have e2 := (sameP L hu hw h2).resolve_left huw
      exact hvw (by convert sub_mem e1 e2 using 1; ring)
    · have hf := poleLine L A B
      have z1 : ℘'[L] u - A * ℘[L] u - B = 0 := by simp only at h1; linear_combination h1
      have z2 : ℘'[L] v - A * ℘[L] v - B = 0 := by simp only at h2; linear_combination h2
      have z3 : ℘'[L] w - A * ℘[L] w - B = 0 := by simp only at h3; linear_combination h3
      obtain ⟨t, hz, -, -, ht, hs⟩ := hf.three hu hv huv z1 z2
      have hm := (hf.mem_iff hw).2 z3
      rw [hz, ← ht] at hm
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        rep_eq_iff] at hm
      have e : w - t ∈ L.lattice := by
        rcases hm with e | e | e
        · exact absurd (by simpa using L.lattice.neg_mem e) huw
        · exact absurd (by simpa using L.lattice.neg_mem e) hvw
        · exact e
      convert add_mem hs e using 1
      ring
  · intro h
    have hp : u + v ∉ L.lattice := fun e => hw (by simpa using L.lattice.sub_mem h e)
    have hd : ℘[L] u - ℘[L] v ≠ 0 :=
      sub_ne_zero.mpr fun e => (sameP L hu hv e).elim huv hp
    obtain ⟨A, hA⟩ : ∃ A, A = (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v) := ⟨_, rfl⟩
    have hA' : A * (℘[L] u - ℘[L] v) = ℘'[L] u - ℘'[L] v := by rw [hA, div_mul_cancel₀ _ hd]
    have hf := poleLine L A (℘'[L] u - A * ℘[L] u)
    have z1 : ℘'[L] u - A * ℘[L] u - (℘'[L] u - A * ℘[L] u) = 0 := by ring
    have z2 : ℘'[L] v - A * ℘[L] v - (℘'[L] u - A * ℘[L] u) = 0 := by linear_combination hA'
    obtain ⟨t, -, -, ft, -, hs⟩ := hf.three hu hv huv z1 z2
    -- the third zero is equivalent to `-u-v`, so to `w`
    have e : w - t ∈ L.lattice := by convert sub_mem h hs using 1; ring
    have z3 := (hf.ell.periodic _ e t).trans ft
    rw [add_sub_cancel] at z3
    refine onLine (A := A) (B := ℘'[L] u - A * ℘[L] u) ?_ ?_ ?_
    · simp only; ring
    · simp only; linear_combination z2
    · simp only; linear_combination z3

/-- ana.elliptic.curve.proof. Part (a): the map that sends the class of `z ∉ Λ` to `(℘ z, ℘' z)`
and the class of zero to the further point is a bijection of `ℂ/Λ` with `E`. Part (b): three
points with inequivalent parameters lie on one line exactly if the parameters add up to a
point of the lattice. -/
theorem curve :
    (∃ φ : (ℂ ⧸ L.lattice) → E L, Function.Bijective φ ∧ φ 0 = none ∧
      ∀ z, ∀ hz : z ∉ L.lattice,
        φ (Submodule.Quotient.mk z) = some ⟨(℘[L] z, ℘'[L] z), onCurve L hz⟩) ∧
    ∀ u v w : ℂ, u ∉ L.lattice → v ∉ L.lattice → w ∉ L.lattice →
      u - v ∉ L.lattice → u - w ∉ L.lattice → v - w ∉ L.lattice →
      (Collinear ℂ ({(℘[L] u, ℘'[L] u), (℘[L] v, ℘'[L] v), (℘[L] w, ℘'[L] w)} : Set (ℂ × ℂ)) ↔
        u + v + w ∈ L.lattice) :=
  ⟨⟨map L, ⟨oneToOne L, onto L⟩, point_of_mem L (zero_mem _), fun _ hz => point_of_notMem L hz⟩,
    collinear L⟩

end Arche.Lessons.Elliptic.Curve
