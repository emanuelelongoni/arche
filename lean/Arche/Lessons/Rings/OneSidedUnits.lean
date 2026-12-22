import Mathlib

namespace Arche.OneSidedUnits
variable {R : Type*} [Ring R] {a b : R}

theorem products (h : IsUnit (a*b)) : (∃ r, a*r = 1) ∧ ∃ l, l*b = 1 := by
  obtain ⟨v,hv,hw⟩ := isUnit_iff_exists.mp h
  exact ⟨⟨b*v, (mul_assoc ..).symm.trans hv⟩, ⟨v*a, (mul_assoc ..).trans hw⟩⟩

theorem commutative {S : Type*} [CommRing S] (x y : S) :
    IsUnit (x*y) ↔ IsUnit x ∧ IsUnit y := by
  constructor
  · intro h
    obtain ⟨⟨r, hr⟩, ⟨l, hl⟩⟩ := products h
    exact ⟨isUnit_iff_exists.mpr ⟨r, hr, (mul_comm ..).trans hr⟩,
      isUnit_iff_exists.mpr ⟨l, (mul_comm ..).trans hl, hl⟩⟩
  · exact fun h => h.1.mul h.2

theorem mixed (u : IsUnit a) (n : ¬ IsUnit b) : ¬ IsUnit (a*b) ∧ ¬ IsUnit (b*a) := by
  obtain ⟨v, h, k⟩ := isUnit_iff_exists.mp u
  have iv := isUnit_iff_exists.mpr ⟨a,k,h⟩
  constructor
  · intro p
    apply n
    simpa [← mul_assoc, k] using iv.mul p
  · intro p
    apply n
    simpa [mul_assoc, h] using p.mul iv

theorem groupOfUnits (S : Type*) [Ring S] :
    IsUnit (1 : S) ∧ (∀ x y : S, IsUnit x → IsUnit y → IsUnit (x*y)) ∧
    (∀ x : S, IsUnit x → ∃ y, IsUnit y ∧ x*y = 1 ∧ y*x = 1) ∧
    ((∀ x : ZMod 6, IsUnit x ↔ x = 1 ∨ x = 5) ∧ (5 : ZMod 6)^2 = 1) ∧
    ∃ _G : Group Sˣ, ∀ u v : Sˣ, ((u*v : Sˣ) : S) = (u : S) * (v : S) := by
  refine ⟨isUnit_one, ?_, ?_, ?_, inferInstance, fun _ _ => rfl⟩
  · intro x y h k
    obtain ⟨a,ha,ha'⟩ := isUnit_iff_exists.mp h
    obtain ⟨b,hb,hb'⟩ := isUnit_iff_exists.mp k
    apply isUnit_iff_exists.mpr
    refine ⟨b*a, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc y, hb, one_mul, ha]
    · rw [mul_assoc, ← mul_assoc a, ha', one_mul, hb']
  · rintro _ ⟨u, rfl⟩
    exact ⟨↑u⁻¹, u⁻¹.isUnit, u.mul_inv, u.inv_mul⟩
  · constructor
    · intro x
      rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
      have h := ZMod.val_lt x
      interval_cases x.val <;> decide
    · decide

def many (a : R) := ∃ r s, a*r = 1 ∧ a*s = 1 ∧ r ≠ s
def divisor (a : R) := a ≠ 0 ∧ ∃ x, x ≠ 0 ∧ a*x = 0

theorem difference {r s : R} (hr : a*r = 1) (hs : a*s = 1) (ne : r ≠ s) :
    a ≠ 0 ∧ r-s ≠ 0 ∧ a*(r-s) = 0 := by
  refine ⟨?_,sub_ne_zero.mpr ne,by rw [mul_sub,hr,hs,sub_self]⟩
  intro ha
  rw [ha,zero_mul] at hr
  exact ne (by calc
    r = 1*r := (one_mul _).symm
    _ = 1*s := by rw [← hr,zero_mul,zero_mul]
    _ = s := one_mul _)

theorem leftDivisor (h : many a) : divisor a := by
  obtain ⟨r,s,hr,hs,ne⟩ := h
  obtain ⟨ha,hx,hax⟩ := difference hr hs ne
  exact ⟨ha,r-s,hx,hax⟩

theorem noLeft (h : divisor a) : ∀ y, y*a ≠ 1 := by
  obtain ⟨_,x,hx,hax⟩ := h
  intro y hy
  exact hx (by simpa [← mul_assoc,hy] using congrArg (y * ·) hax)

theorem nonunit (h : divisor a) : ¬ IsUnit a := by
  intro u
  obtain ⟨y,_,hy⟩ := isUnit_iff_exists.mp u
  exact noLeft h y hy

theorem correction (h : a*b = 1) (n : ¬ IsUnit a) :
    a*(b*a-1+b) = 1 ∧ b*a-1+b ≠ b := by
  have q : a*(b*a-1+b) = 1 := by rw [mul_add,mul_sub,← mul_assoc,h,one_mul,mul_one,sub_self,zero_add]
  refine ⟨q,fun e => n (isUnit_iff_exists.mpr ⟨b,h,?_⟩)⟩
  exact sub_eq_zero.mp (add_right_cancel (e.trans (zero_add b).symm))

theorem another (h : a*b = 1) (n : ¬ IsUnit a) : many a :=
  ⟨b*a-1+b,b,(correction h n).1,h,(correction h n).2⟩

theorem cycle (h : a*b = 1) :
    (many a ↔ divisor a) ∧ (divisor a ↔ ¬IsUnit a) ∧ (¬IsUnit a ↔ many a) :=
  ⟨⟨leftDivisor, fun d => another h (nonunit d)⟩, ⟨nonunit,fun n => leftDivisor (another h n)⟩,
    ⟨another h,fun m => nonunit (leftDivisor m)⟩⟩

noncomputable section
abbrev Seq := ℕ → ℝ
def left : Module.End ℝ Seq where
  toFun x i := x (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def right : Module.End ℝ Seq where
  toFun x i := Nat.casesOn i 0 x
  map_add' x y := by ext i; cases i <;> simp
  map_smul' r x := by ext i; cases i <;> simp

theorem shifts :
    left * right = 1 ∧ IsUnit (left * right) ∧ ¬IsUnit left ∧ ¬IsUnit right ∧
    right * left ≠ left * right ∧
    (∃ f g : Seq → Seq, f ∘ (g+g) ≠ f ∘ g + f ∘ g) ∧
    ∀ T : Module.End ℝ Seq, IsUnit T ↔ Function.Bijective T := by
  have h : left * right = 1 := rfl
  let z : Seq := fun i => Nat.casesOn i 1 (fun _ => 0)
  have miss (x : Seq) : right x ≠ z := fun e => zero_ne_one (congrFun e 0 : (0 : ℝ) = 1)
  refine ⟨h, h.symm ▸ isUnit_one, ?_, ?_, ?_, ?_, Module.End.isUnit_iff⟩
  · intro u
    have e : z = 0 := ((Module.End.isUnit_iff _).mp u).1 (show left z = left 0 from rfl)
    exact one_ne_zero (congrFun e 0 : (1 : ℝ) = 0)
  · intro u
    obtain ⟨x,hx⟩ := ((Module.End.isUnit_iff _).mp u).2 z
    exact miss x hx
  · intro q
    exact miss (left z) (DFunLike.congr_fun q z)
  · refine ⟨fun _ => z, 0, fun he => ?_⟩
    have q : (1 : ℝ) = 1 + 1 := congrFun (congrFun he z) 0
    norm_num at q
end

theorem sums :
    ((1 : ZMod 7) + 2 = 3 ∧ (3 : ZMod 7) + 4 = 0 ∧
      IsUnit ((1 : ℕ) : ZMod 7) ∧ IsUnit ((2 : ℕ) : ZMod 7) ∧ IsUnit ((3 : ℕ) : ZMod 7) ∧
      IsUnit ((4 : ℕ) : ZMod 7) ∧ ¬ IsUnit ((0 : ℕ) : ZMod 7)) ∧
    ((2 : ZMod 6) + 3 = 5 ∧ (4 : ZMod 6) + 4 = 2 ∧ (1 : ZMod 6) + 4 = 5 ∧
      (1 : ZMod 6) + 2 = 3 ∧ IsUnit ((1 : ℕ) : ZMod 6) ∧ IsUnit ((5 : ℕ) : ZMod 6) ∧
      ¬ IsUnit ((0 : ℕ) : ZMod 6) ∧ ¬ IsUnit ((2 : ℕ) : ZMod 6) ∧ ¬ IsUnit ((3 : ℕ) : ZMod 6) ∧ ¬ IsUnit ((4 : ℕ) : ZMod 6)) := by
  simp only [ZMod.isUnit_iff_coprime]
  decide
theorem problemA {r s : R} (hr : a*r = 1) (hs : a*s = 1) (ne : r ≠ s) :
    divisor a ∧ a ≠ 0 ∧ r-s ≠ 0 ∧ a*(r-s) = 0 :=
  ⟨(cycle hr).1.mp ⟨r,s,hr,hs,ne⟩, difference hr hs ne⟩

theorem problemB (h : a*b = 1) (d : divisor a) : ¬ IsUnit a ∧ ∀ y, y*a ≠ 1 :=
  ⟨(cycle h).2.1.mp d, noLeft d⟩

theorem problemC (h : a*b = 1) (n : ¬IsUnit a) :
    many a ∧ a*(b*a-1+b) = 1 ∧ b*a-1+b ≠ b :=
  ⟨(cycle h).2.2.mp n, correction h n⟩
end Arche.OneSidedUnits
