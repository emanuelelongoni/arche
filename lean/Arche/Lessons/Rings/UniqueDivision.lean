import Arche.Lessons.Rings.SideDivisors

namespace Arche.Division
variable {R : Type*} [CommRing R] [IsDomain R] {d : R → ℕ}
structure Pair (d : R → ℕ) : Prop where
  lower : ∀ {a b}, a ∣ b → b ≠ 0 → d a ≤ d b
  divide : ∀ a b, a ≠ 0 → ∃ q r, b = q*a+r ∧ (r = 0 ∨ d r < d a)

def UniqueDiv (d : R → ℕ) := ∀ a q t r s, a ≠ 0 → q*a+r = t*a+s →
  (r = 0 ∨ d r < d a) → (s = 0 ∨ d s < d a) → q = t ∧ r = s

def Bound (d : R → ℕ) := ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → d (x+y) ≤ max (d x) (d y)

theorem simultaneous {a q t r s : R} (ha : a ≠ 0) (e : q*a+r=t*a+s) :
    q=t ↔ r=s := by
  have diff : (q-t)*a = s-r := by linear_combination e
  constructor
  · intro h
    rw [h,sub_self,zero_mul] at diff
    exact (sub_eq_zero.mp diff.symm).symm
  · intro h
    rw [h,sub_self] at diff
    exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right ha)

def UniqueEntry (d : R → ℕ) (entry : R → R → R) :=
  ∀ a q t r s, a ≠ 0 → q*a+r = t*a+s →
    (r = 0 ∨ d r < d a) → (s = 0 ∨ d s < d a) → entry q r = entry t s

theorem matching (d : R → ℕ) :
    (∀ a q t r s : R, a ≠ 0 → q*a+r = t*a+s → (q = t ↔ r = s)) ∧
    (UniqueEntry d (fun q _ => q) ∨ UniqueEntry d (fun _ r => r) → UniqueDiv d) := by
  refine ⟨fun _ _ _ _ _ ha e => simultaneous ha e, ?_⟩
  intro h a q t r s ha e hr hs
  rcases h with hq | hr'
  · have eq : q = t := hq a q t r s ha e hr hs
    exact ⟨eq,(simultaneous ha e).mp eq⟩
  · have eq : r = s := hr' a q t r s ha e hr hs
    exact ⟨(simultaneous ha e).mpr eq,eq⟩

variable (D : Pair d)
include D

omit [IsDomain R] in
theorem neg {x : R} (h : x ≠ 0) : d (-x) = d x :=
  le_antisymm (D.lower (by simp) h) (D.lower (by simp) (neg_ne_zero.mpr h))

theorem strict {x z : R} (hx : x ≠ 0) (hz : z ≠ 0) (h : ¬ IsUnit z) : d x < d (x*z) := by
  obtain ⟨q,r,e,k⟩ := D.divide (x*z) x (mul_ne_zero hx hz)
  have dvd : x ∣ r := ⟨1-q*z,by linear_combination -e⟩
  rcases k with rfl|lt
  · exfalso
    apply h
    apply IsUnit.of_mul_eq_one q
    apply mul_left_cancel₀ hx
    linear_combination -e
  · exact lt_of_le_of_lt (D.lower dvd (fun eq => by
      apply h
      apply IsUnit.of_mul_eq_one q
      apply mul_left_cancel₀ hx
      rw [eq] at e
      linear_combination -e)) lt

theorem unitTest {x : R} (hx : x ≠ 0) : IsUnit x ↔ d x ≤ d 1 := by
  constructor
  · intro u; exact D.lower (isUnit_iff_dvd_one.mp u) one_ne_zero
  · intro le
    by_contra n
    have := strict D one_ne_zero hx n
    rw [one_mul] at this
    exact this.not_ge le

omit [IsDomain R] in
theorem least {z : R} (hz : z ≠ 0) (hu : ¬ IsUnit z)
    (lo : ∀ r : R, r ≠ 0 → ¬ IsUnit r → d z ≤ d r) : Side z := by
  refine ⟨hz,hu,fun a => ?_⟩
  obtain ⟨q,r,e,h⟩ := D.divide z a hz
  refine ⟨q,r,e,?_⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  exact Or.inr (by_contra fun n => (h.resolve_left hr).not_ge (lo r hr n))

/-- Least nonzero nonunits are side divisors, and the set of minimisers
is nonempty whenever this Euclidean domain is not a field. -/
theorem leastAndExists :
    (∀ z : R, z ≠ 0 → ¬ IsUnit z →
      (∀ r : R, r ≠ 0 → ¬ IsUnit r → d z ≤ d r) → Side z) ∧
    (¬ IsField R → ∃ z : R, Side z ∧ ∀ r : R, r ≠ 0 → ¬ IsUnit r → d z ≤ d r) := by
  refine ⟨fun _ hz hu h => least D hz hu h, ?_⟩
  intro nf
  classical
  have ex : ∃ n, ∃ z : R, z ≠ 0 ∧ ¬ IsUnit z ∧ d z = n := by
    by_contra h
    apply nf
    refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
    intro x hx
    have u : IsUnit x := by_contra fun nu => h ⟨d x,x,hx,nu,rfl⟩
    exact isUnit_iff_dvd_one.mp u |>.imp fun y hy => hy.symm
  obtain ⟨z,hz,n,e⟩ := Nat.find_spec ex
  have lo : ∀ r : R, r ≠ 0 → ¬ IsUnit r → d z ≤ d r := fun r hr nr =>
    e ▸ Nat.find_min' ex ⟨r,hr,nr,rfl⟩
  exact ⟨z,least D hz n lo,lo⟩

theorem existsSide (nf : ¬ IsField R) : ∃ z : R, Side z := by
  obtain ⟨z,hz,_⟩ := (leastAndExists D).2 nf
  exact ⟨z,hz⟩

theorem criterion : UniqueDiv d ↔ Bound d := by
  constructor
  · intro U x y hx hy hs
    by_contra! h
    have h1 := (max_lt_iff.mp h)
    have := U (x+y) 0 1 x (-y) hs (by ring) (Or.inr h1.1) (Or.inr (by rw [neg D hy];exact h1.2))
    exact zero_ne_one this.1
  · intro B a q t r s ha e hr hs
    suffices h : r=s from ⟨(simultaneous ha e).mpr h,h⟩
    by_contra h
    have n : r + -s ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr h
    have lo := D.lower (show a ∣ r + -s from ⟨t-q,by linear_combination e⟩) n
    by_cases h0 : s = 0
    · rw [h0,neg_zero,add_zero] at n lo
      exact (hr.resolve_left n).not_ge lo
    by_cases h1 : r = 0
    · rw [h1,zero_add,neg D h0] at lo
      exact (hs.resolve_left h0).not_ge lo
    have top := B r (-s) h1 (neg_ne_zero.mpr h0) n
    rw [neg D h0] at top
    exact (max_lt (hr.resolve_left h1) (hs.resolve_left h0)).not_ge (lo.trans top)

theorem coefficients (U : UniqueDiv d) :
    ∃ K : Subring R, IsField K ∧ ∀ x : R, x ∈ K ↔ Small x := by
  let K : Subring R := {
    carrier := {x | Small x}
    zero_mem' := Or.inl rfl
    one_mem' := Or.inr isUnit_one
    neg_mem' := by
      rintro x (rfl|u)
      · exact Or.inl neg_zero
      exact Or.inr u.neg
    mul_mem' := by
      rintro x y (rfl|u) (rfl|v) <;> simp [Small, *]
    add_mem' := by
      intro x y hx hy
      change Small x at hx
      change Small y at hy
      by_cases n : x+y = 0
      · exact Or.inl n
      rcases hx with rfl|u
      · simpa using hy
      rcases hy with rfl|v
      · simpa using (show Small x from Or.inr u)
      exact Or.inr ((unitTest D n).mpr (((criterion D).mp U x y u.ne_zero v.ne_zero n).trans
        (max_le ((unitTest D u.ne_zero).mp u) ((unitTest D v.ne_zero).mp v)))) }
  refine ⟨K,⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩,fun _ => Iff.rfl⟩
  intro x hx
  have h : (x:R) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨u,hu⟩ := (show Small (x:R) from x.property).resolve_left h
  exact ⟨⟨↑u⁻¹,Or.inr u⁻¹.isUnit⟩,Subtype.ext (show (x:R) * ↑u⁻¹ = 1 by rw [← hu];simp)⟩

end Arche.Division
