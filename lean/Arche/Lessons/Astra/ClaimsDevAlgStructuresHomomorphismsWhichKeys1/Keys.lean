import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAlgStructuresHomomorphismsWhichKeys1.Keys

inductive Made (a b : ℕ) (one sub : Bool) : ℤ → Prop
  | left : Made a b one sub a
  | right : Made a b one sub b
  | unit : one = true → Made a b one sub 1
  | add {x y} : Made a b one sub x → Made a b one sub y → Made a b one sub (x+y)
  | minus {x y} : sub = true → Made a b one sub x → Made a b one sub y → Made a b one sub (x-y)

theorem positive (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∀ x : ℤ, Made a b false false x ↔ 0 < x ∧
      x.toNat ∈ AddSubmonoid.closure ({a,b} : Set ℕ)) ∧
    (∀ x : ℤ, Made a b true false x ↔ 0 < x) := by
  have closed {n : ℕ} (hn : n ∈ AddSubmonoid.closure ({a,b} : Set ℕ)) :
      n = 0 ∨ Made a b false false n := by
    induction hn using AddSubmonoid.closure_induction with
    | mem i hi =>
      rcases (show i = a ∨ i = b by simpa using hi) with rfl | rfl
      · exact Or.inr .left
      · exact Or.inr .right
    | zero => exact Or.inl rfl
    | add i j _ _ hi hj =>
      rcases hi with rfl | hi
      · simpa using hj
      rcases hj with rfl | hj
      · exact Or.inr (by simpa using hi)
      · rw [Nat.cast_add]
        exact Or.inr (.add hi hj)
  constructor
  · intro x
    constructor
    · intro h
      induction h with
      | left => exact ⟨by omega, AddSubmonoid.subset_closure (by simp)⟩
      | right => exact ⟨by omega, AddSubmonoid.subset_closure (by simp)⟩
      | unit h => contradiction
      | minus h => contradiction
      | @add x y _ _ hx hy =>
        rw [show (x+y).toNat = x.toNat + y.toNat by omega]
        exact ⟨add_pos hx.1 hy.1, add_mem hx.2 hy.2⟩
    · rintro ⟨hx, hm⟩
      simpa [Int.toNat_of_nonneg hx.le] using (closed hm).resolve_left (by omega)
  · intro x
    constructor
    · intro h
      induction h with
      | left | right | unit => omega
      | minus h => contradiction
      | add _ _ hx hy => exact add_pos hx hy
    · intro hx
      have h : ∀ n : ℕ, Made a b true false ((n:ℤ)+1) := by
        intro n
        induction n with
        | zero => simpa using (Made.unit (a := a) (b := b) (sub := false) rfl)
        | succ n ih => simpa using ih.add (.unit rfl)
      convert h (x.toNat - 1) using 1
      omega


private lemma times {a b : ℕ} {one : Bool} {x : ℤ} (hx : Made a b one true x) (k : ℤ) :
    Made a b one true (x * k) := by
  have zero : Made a b one true 0 := by simpa using Made.minus rfl hx hx
  have pos (n : ℕ) : Made a b one true (x * n) := by
    induction n with
    | zero => simpa using zero
    | succ n ih => simpa [mul_add] using Made.add ih hx
  cases k with
  | ofNat n => exact pos n
  | negSucc n => simpa only [Int.negSucc_eq, Nat.cast_succ, zero_sub, mul_neg] using Made.minus rfl zero (pos (n+1))

theorem signed (a b : ℕ) :
    (∀ x : ℤ, Made a b false true x ↔ (Nat.gcd a b : ℤ) ∣ x) ∧
    (∀ x : ℤ, Made a b true true x) := by
  constructor
  · intro x
    constructor
    · intro hx
      induction hx with
      | left => exact_mod_cast Nat.gcd_dvd_left a b
      | right => exact_mod_cast Nat.gcd_dvd_right a b
      | unit h => cases h
      | add _ _ h k => exact dvd_add h k
      | minus _ _ _ h k => exact dvd_sub h k
    · rintro ⟨k, rfl⟩
      apply times
      rw [Nat.gcd_eq_gcd_ab]
      exact Made.add (times Made.left _) (times Made.right _)
  · intro x
    simpa using times (a := a) (b := b) (one := true) (Made.unit rfl) x


lemma scaled (d u v k : ℕ) (hd : 0 < d) :
    d*k ∈ AddSubmonoid.closure ({d*u,d*v} : Set ℕ) ↔
    k ∈ AddSubmonoid.closure ({u,v} : Set ℕ) := by
  simp only [AddSubmonoid.mem_closure_pair,smul_eq_mul]
  refine exists_congr fun x => exists_congr fun y => ?_
  rw [show x*(d*u) + y*(d*v) = d*(x*u+y*v) by ring]
  exact ⟨Nat.mul_left_cancel hd,congrArg (d * ·)⟩

lemma reduce (a b : ℕ) (ha : 0 < a) (h : ¬ a ∣ b) : 1 < a / a.gcd b := by
  have e := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  by_contra! le
  interval_cases a / a.gcd b
  · simp_all
  · rw [one_mul] at e
    exact h (e ▸ Nat.gcd_dvd_right a b)

def absent (a b : ℕ) := {k : ℕ | 0 < k ∧ a.gcd b ∣ k ∧
    k ∉ AddSubmonoid.closure ({a,b} : Set ℕ)}

lemma largest (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : ¬ a ∣ b) (g : ¬ b ∣ a) :
    IsGreatest (absent a b) (a*b / a.gcd b - a - b) := by
  let d := a.gcd b
  let u := a / d
  let v := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  have eu : d*u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ev : d*v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hu : 1 < u := reduce _ _ ha h
  have hv : 1 < v := by simpa [v,d,Nat.gcd_comm] using reduce _ _ hb g
  have f := frobeniusNumber_pair (Nat.coprime_div_gcd_div_gcd hd) hu hv
  have pos : 0 < u*v-u-v := Nat.pos_of_ne_zero (fun e =>
    f.1 (show u*v-u-v ∈ AddSubmonoid.closure ({u,v} : Set ℕ) by rw [e]; exact zero_mem _))
  have r (k : ℕ) := scaled d u v k hd
  simp only [eu,ev] at r
  have e : a*b/d-a-b = d*(u*v-u-v) := by
    rw [show a*b = d*(d*(u*v)) by rw [←eu,←ev]; ring, Nat.mul_div_cancel_left _ hd,
      Nat.mul_sub, Nat.mul_sub,eu,ev]
  rw [e]
  refine ⟨⟨Nat.mul_pos hd pos,dvd_mul_right _ _,fun hm => f.1 ((r _).mp hm)⟩,?_⟩
  rintro k ⟨_,⟨l,rfl⟩,hx⟩
  exact Nat.mul_le_mul_left d (f.2 (show l ∉ AddSubmonoid.closure ({u,v} : Set ℕ) from
    fun hm => hx ((r _).mpr hm)))

def missing (a b : ℕ) := {k : ℕ | 0 < k ∧ a.gcd b ∣ k ∧ ¬ Made a b false false k}

theorem certificate (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∀ x : ℤ, Made a b false false x → 0 < x ∧ (Nat.gcd a b : ℤ) ∣ x) ∧
    ((¬ a ∣ b) → (¬ b ∣ a) → (missing a b).Finite ∧
      IsGreatest (missing a b) (a*b/a.gcd b-a-b)) ∧
    (a ∣ b ∨ b ∣ a → missing a b = ∅) ∧
    (∀ x : ℤ, Made a b false true x ↔ (Nat.gcd a b : ℤ) ∣ x) ∧
    (∀ x : ℤ, Made a b true false x ↔ 0 < x) ∧
    (∀ x : ℤ, Made a b true true x) := by
  obtain ⟨p,q⟩ := positive a b ha hb
  obtain ⟨s,t⟩ := signed a b
  have eq : missing a b = absent a b := by
    ext k
    simp [missing,absent,p]
    tauto
  rw [eq]
  refine ⟨?_,?_,?_,s,q,t⟩
  · intro x hx
    refine ⟨((p x).mp hx).1,?_⟩
    induction hx with
    | left => exact_mod_cast Nat.gcd_dvd_left a b
    | right => exact_mod_cast Nat.gcd_dvd_right a b
    | unit h => cases h
    | minus h => cases h
    | add _ _ h k => exact dvd_add h k
  · intro h g
    have hg := largest a b ha hb h g
    exact ⟨(Set.finite_Iic _).subset hg.2,hg⟩
  · intro h
    apply Set.eq_empty_of_forall_notMem
    rintro k ⟨_,⟨l,rfl⟩,hx⟩
    apply hx
    rcases h with h|h
    · rw [Nat.gcd_eq_left h,mul_comm]
      exact nsmul_mem (AddSubmonoid.subset_closure (by simp)) l
    · rw [Nat.gcd_eq_right h,mul_comm]
      exact nsmul_mem (AddSubmonoid.subset_closure (by simp)) l

example : IsGreatest (missing 4 6) 2 :=
  (certificate 4 6 (by decide) (by decide)).2.1 (by decide) (by decide) |>.2

end Arche.Lessons.Astra.ClaimsDevAlgStructuresHomomorphismsWhichKeys1.Keys
