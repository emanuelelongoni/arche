import Arche.Lessons.OrdinalSets.Goodstein

/-!
Cichoń's count of the steps of a Goodstein sequence by the Hardy function.

The fundamental sequence, the Hardy function and the predecessor `P_x` are given by their graphs,
as inductive relations, following the recursions of the atom. The normal form `γ + ω ^ β` of the
atom, with `γ` followed by the last term `ω ^ β`, is expressed by `ω ^ β ∣ γ`.
-/

open Ordinal Order
noncomputable section
namespace Arche.Lessons.LogicTwo.GoodsteinHardy
open Arche.Lessons.OrdinalSets.Goodstein

/-- `FS α x α'` says `α[x] = α'`, for a limit `α = γ + ω ^ β` in normal form. -/
inductive FS : O → ℕ → O → Prop
  | succ {γ δ : O} (x : ℕ) : ω ^ (δ + 1) ∣ γ → FS (γ + ω ^ (δ + 1)) x (γ + ω ^ δ * x)
  | lim {γ β β' : O} {x : ℕ} : ω ^ β ∣ γ → IsSuccLimit β → FS β x β' →
      FS (γ + ω ^ β) x (γ + ω ^ β')

/-- `Hardy α x y` says `H_α(x) = y`. -/
inductive Hardy : O → ℕ → ℕ → Prop
  | zero (x : ℕ) : Hardy 0 x x
  | succ {α : O} {x y : ℕ} : Hardy α (x + 1) y → Hardy (α + 1) x y
  | lim {α α' : O} {x y : ℕ} : FS α x α' → Hardy α' x y → Hardy α x y

/-- `Pre x α π` says `P_x(α) = π`. -/
inductive Pre (x : ℕ) : O → O → Prop
  | succ (α : O) : Pre x (α + 1) α
  | lim {α α' π : O} : FS α x α' → Pre x α' π → Pre x α π

lemma limitTerm {γ β : O} (h : β ≠ 0) : IsSuccLimit (γ + ω ^ β) :=
  isSuccLimit_add γ (isSuccLimit_opow_left isSuccLimit_omega0 h)

lemma fsLimit {α a : O} {x : ℕ} (h : FS α x a) : IsSuccLimit α := by
  cases h with
  | succ => exact limitTerm (by simp)
  | lim _ l _ => exact limitTerm l.ne_bot

lemma notSucc {α a π : O} {x : ℕ} (h : FS α x a) : α ≠ π + 1 := by
  rintro rfl
  rw [← Order.succ_eq_add_one] at h
  exact not_isSuccLimit_succ _ (fsLimit h)

lemma succNe (π : O) : π + 1 ≠ 0 := by
  rw [← Order.succ_eq_add_one]; exact (Order.bot_lt_succ π).ne'

lemma notZero {a : O} {x : ℕ} (h : FS 0 x a) : False := (fsLimit h).ne_bot rfl

/-- The fundamental sequence goes down: `α[x] < α`. -/
lemma fsLt {α a : O} {x : ℕ} (h : FS α x a) : a < α := by
  induction h with
  | succ x _ =>
    rw [add_lt_add_iff_left]
    simpa using opow_mul_add_lt_opow (natCast_lt_omega0 x) (opow_pos _ omega0_pos)
      (lt_add_one _)
  | lim _ _ _ ih =>
    rw [add_lt_add_iff_left]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr ih

lemma noDvd {β c : O} : ¬ ω ^ (β + 1) ∣ ω ^ β * (c + 1) := by
  rintro ⟨d, hd⟩
  rw [opow_add, opow_one, mul_assoc] at hd
  have := mul_left_cancel₀ (opow_ne_zero _ omega0_ne_zero) hd
  rcases eq_or_ne d 0 with rfl | hd0
  · simp at this
  · have l := isSuccLimit_mul_left isSuccLimit_omega0 (pos_iff_ne_zero.mpr hd0)
    rw [← this, ← Order.succ_eq_add_one] at l
    exact not_isSuccLimit_succ _ l

/-- The last term of a normal form is determined. -/
lemma decomp {γ γ' β β' : O} (h : ω ^ β ∣ γ) (h' : ω ^ β' ∣ γ')
    (e : γ + ω ^ β = γ' + ω ^ β') : β = β' ∧ γ = γ' := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨c', rfl⟩ := h'
  rw [← mul_add_one, ← mul_add_one] at e
  have hb : β = β' := by
    rcases lt_trichotomy β β' with l | l | l
    · exact (noDvd (Dvd.dvd.trans (opow_dvd_opow ω (add_one_le_of_lt l))
        (Dvd.intro _ e.symm))).elim
    · exact l
    · exact (noDvd (Dvd.dvd.trans (opow_dvd_opow ω (add_one_le_of_lt l))
        (Dvd.intro _ e))).elim
  subst hb
  have := mul_left_cancel₀ (opow_ne_zero _ omega0_ne_zero) e
  rw [add_one_inj] at this
  exact ⟨rfl, by rw [this]⟩

lemma fsFun {α α' a b : O} {x : ℕ} (h : FS α x a) (k : FS α' x b) (e : α = α') : a = b := by
  induction h generalizing α' b with
  | succ x d =>
    cases k with
    | succ _ d' =>
      obtain ⟨h1, rfl⟩ := decomp d d' e
      rw [add_one_inj] at h1
      rw [h1]
    | lim d' l _ =>
      obtain ⟨rfl, -⟩ := decomp d d' e
      rw [← Order.succ_eq_add_one] at l
      exact (not_isSuccLimit_succ _ l).elim
  | lim d l _ ih =>
    cases k with
    | succ _ d' =>
      obtain ⟨rfl, -⟩ := decomp d d' e
      rw [← Order.succ_eq_add_one] at l
      exact (not_isSuccLimit_succ _ l).elim
    | lim d' _ k =>
      obtain ⟨rfl, rfl⟩ := decomp d d' e
      rw [ih k rfl]

/-- The Hardy function is a function. -/
lemma hardyFun {α α' : O} {x x' y y' : ℕ} (h : Hardy α x y) (k : Hardy α' x' y')
    (e : α = α') (ex : x = x') : y = y' := by
  induction h generalizing α' x' y' with
  | zero x =>
    cases k with
    | zero => exact ex
    | succ _ => exact (succNe _ e.symm).elim
    | lim f _ => exact (notZero (e ▸ f)).elim
  | succ _ ih =>
    cases k with
    | zero => exact (succNe _ e).elim
    | succ k => exact ih k (add_one_inj.mp e) (by rw [ex])
    | lim f _ => exact (notSucc f e.symm).elim
  | lim f _ ih =>
    cases k with
    | zero => exact (notZero (e ▸ f)).elim
    | succ _ => exact (notSucc f e).elim
    | lim f' k =>
      subst ex
      exact ih k (fsFun f f' e) rfl

/-! Step 1. -/

lemma fsAdd {e γ δ δ' : O} {x : ℕ} (hc : ω ^ e ∣ γ) (hd : δ < ω ^ (e + 1)) (h : FS δ x δ') :
    FS (γ + δ) x (γ + δ') := by
  have lift : ∀ {β γ₀ : O}, ω ^ β ∣ γ₀ → ω ^ β ≤ δ → ω ^ β ∣ γ + γ₀ := by
    intro β γ₀ d l
    have : β ≤ e := le_of_lt_add_one ((opow_lt_opow_iff_right one_lt_omega0).mp (l.trans_lt hd))
    exact dvd_add ((opow_dvd_opow ω this).trans hc) d
  cases h with
  | succ x d =>
    rw [← add_assoc, ← add_assoc]
    exact FS.succ x (lift d le_add_self)
  | lim d l k =>
    rw [← add_assoc, ← add_assoc]
    exact FS.lim (lift d le_add_self) l k

/-- Step 1: `P_x(γ + δ) = γ + P_x(δ)` when `γ` is followed by the terms of `δ`. -/
lemma step1 {e γ δ π : O} {x : ℕ} (hc : ω ^ e ∣ γ) (h : Pre x δ π) (hd : δ < ω ^ (e + 1)) :
    Pre x (γ + δ) (γ + π) := by
  induction h with
  | succ α => rw [← add_assoc]; exact Pre.succ _
  | lim f _ ih => exact Pre.lim (fsAdd hc hd f) (ih ((fsLt f).trans hd))

/-- Step 2: `P_x(ω^ε) = ω^{P_x(ε)}·(x-1) + P_x(ω^{P_x(ε)})`. -/
lemma step2 {x : ℕ} (hx : 1 ≤ x) {ε π ρ : O} (h : Pre x ε π) (k : Pre x (ω ^ π) ρ) :
    Pre x (ω ^ ε) (ω ^ π * (x - 1 : ℕ) + ρ) := by
  induction h generalizing ρ with
  | succ π =>
    have f := FS.succ (γ := 0) (δ := π) x (dvd_zero _)
    simp only [zero_add] at f
    refine Pre.lim f ?_
    have hx' : ((x : ℕ) : O) = ((x - 1 : ℕ) : O) + 1 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hx]
    rw [hx', mul_add_one]
    exact step1 (e := π) (dvd_mul_right _ _) k (opow_lt_opow_iff_right one_lt_omega0 |>.mpr
      (lt_add_one π))
  | @lim ε ε' π f _ ih =>
    have g := FS.lim (γ := 0) (dvd_zero _) (fsLimit f) f
    simp only [zero_add] at g
    exact Pre.lim g (ih k)

/-- The predecessor goes down. -/
lemma preLt {x : ℕ} {α π : O} (h : Pre x α π) : π < α := by
  induction h with
  | succ α => exact lt_add_one α
  | lim f _ ih => exact ih.trans (fsLt f)

/-! Step 3, with the hereditary representations `Rep` of `logic.sets.goodstein.proof`. -/

variable {b x : ℕ}

lemma uniq (hb : 1 < b) {n : ℕ} {A B : O} {u v : ℕ} (h : Rep b n A u) (k : Rep b n B v) :
    A = B := by
  rcases compareRep hb h k with ⟨l, _⟩ | ⟨_, e⟩ | ⟨l, _⟩
  · exact (lt_irrefl _ l).elim
  · exact e
  · exact (lt_irrefl _ l).elim

lemma powRep (hb : 1 < b) {e i : ℕ} {E : O} (h : Rep b e E i) : ∃ j, Rep b (b ^ e) (ω ^ E) j := by
  have := Rep.digit h Rep.zero (c := 1) one_pos hb (pow_pos (by omega) _) (opow_pos _ omega0_pos)
  simp only [mul_one, add_zero, Nat.cast_one] at this
  exact ⟨_, this⟩

lemma expLe (hb : 1 < b) {k f c r : ℕ} (hd : b ^ k ∣ b ^ f * c + r) (hc : 0 < c) (cb : c < b)
    (hr : r < b ^ f) : k ≤ f := by
  have pos : 0 < b ^ f * c + r := (pow_pos (by omega) _).trans_le (natHead hc)
  have l := (Nat.le_of_dvd pos hd).trans_lt (higher hr cb (Nat.lt_succ_self f))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by omega)).mp l)

/-- If `b^e` divides `R`, then `ω^{o(e)}` divides `o(R)`. -/
lemma dvdRep (hb : 1 < b) {e i R u : ℕ} {E A : O} (he : Rep b e E i) (h : Rep b R A u)
    (hd : b ^ e ∣ R) : ω ^ E ∣ A := by
  induction h with
  | zero => exact dvd_zero _
  | @digit f r F Rr _ _ c xf _ hc cb hr _ _ ir =>
    have l := expLe hb hd hc cb hr
    have hdr : b ^ e ∣ r :=
      (Nat.dvd_add_right (Dvd.dvd.mul_right (Nat.pow_dvd_pow b l) c)).mp hd
    have L : E ≤ F := by
      rcases compareRep hb he xf with ⟨_, L⟩ | ⟨_, rfl⟩ | ⟨l', _⟩
      · exact L.le
      · exact le_rfl
      · omega
    exact dvd_add (Dvd.dvd.mul_right (opow_dvd_opow ω L) _) (ir hdr)

/-- The ordinal of a sum without carries is the sum of the ordinals. -/
lemma addRep (hb : 1 < b) {k R s : ℕ} {A S B : O} {u v w : ℕ} (h : Rep b R A u)
    (hd : b ^ k ∣ R) (hs : s < b ^ k) (y : Rep b s S v) (z : Rep b (R + s) B w) : B = A + S := by
  induction h generalizing B w with
  | zero => simpa using uniq hb z (by simpa using y)
  | @digit f r F Rr _ _ c xf xr hc cb hr hR _ ir =>
    have l := expLe hb hd hc cb hr
    obtain ⟨t, rfl⟩ := (Nat.dvd_add_right (Dvd.dvd.mul_right (Nat.pow_dvd_pow b l) c)).mp hd
    have hrs : b ^ k * t + s < b ^ f := by
      have e : b ^ f = b ^ k * b ^ (f - k) := by rw [← pow_add, Nat.add_sub_cancel' l]
      have t1 : t < b ^ (f - k) := by
        rw [e] at hr; exact Nat.lt_of_mul_lt_mul_left hr
      calc b ^ k * t + s < b ^ k * t + b ^ k := by omega
        _ = b ^ k * (t + 1) := by ring
        _ ≤ b ^ k * b ^ (f - k) := Nat.mul_le_mul_left _ t1
        _ = _ := e.symm
    obtain ⟨T, _, hT⟩ := total hb (b ^ k * t + s)
    have IH := ir (dvd_mul_right _ _) hT
    have d := Rep.digit xf hT hc cb hrs ((tailBound hb hT xf).mp hrs)
    rw [← add_assoc] at d
    rw [uniq hb z d, IH, add_assoc]

lemma one_le_two_le (hx : 2 ≤ x) : 1 < x := by omega

/-- The core of step 3: `o_x(x^e - 1) = P_x(ω^{o_x(e)})`, given step 3 below `x^e`. -/
lemma powPred (hx : 2 ≤ x) {e : ℕ} {E Z : O} {i j : ℕ} (he : Rep x e E i)
    (hz : Rep x (x ^ e - 1) Z j)
    (ih : ∀ m < x ^ e, 1 ≤ m → ∀ {A A' u u'}, Rep x m A u → Rep x (m - 1) A' u' → Pre x A A') :
    Pre x (ω ^ E) Z := by
  have hb : 1 < x := by omega
  rcases Nat.eq_zero_or_pos e with rfl | epos
  · obtain rfl := uniq hb he Rep.zero
    obtain rfl := uniq hb hz (by simpa using Rep.zero)
    simpa using Pre.succ (x := x) (0 : O)
  · obtain ⟨E1, _, h1⟩ := total hb (e - 1)
    obtain ⟨Z1, _, hz1⟩ := total hb (x ^ (e - 1) - 1)
    have lt1 : x ^ (e - 1) - 1 < x ^ (e - 1) := Nat.sub_lt (pow_pos (by omega) _) one_pos
    have d := Rep.digit h1 hz1 (c := x - 1) (by omega) (by omega) lt1 ((tailBound hb hz1 h1).mp lt1)
    have num : x ^ (e - 1) * (x - 1) + (x ^ (e - 1) - 1) = x ^ e - 1 := by
      have : x ^ e = x ^ (e - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel epos]
      have p : 1 ≤ x ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
      rw [this, Nat.mul_sub, mul_one]
      have : x ^ (e - 1) ≤ x ^ (e - 1) * x := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [num] at d
    obtain rfl := uniq hb hz d
    have xe : e < x ^ e := Nat.lt_pow_self hb
    have p1 : Pre x E E1 := ih e xe epos he (by simpa using h1)
    obtain ⟨_, hp⟩ := powRep hb h1
    have lt2 : x ^ (e - 1) < x ^ e := Nat.pow_lt_pow_right hb (by omega)
    have p2 : Pre x (ω ^ E1) Z1 := ih _ lt2 (Nat.one_le_pow _ _ (by omega)) hp hz1
    exact step2 (by omega) p1 p2

/-- Step 3: `o_x(M-1) = P_x(o_x(M))` for `x ≥ 2` and `M ≥ 1`. -/
lemma step3 (hx : 2 ≤ x) : ∀ M, 1 ≤ M → ∀ {A A' : O} {u u' : ℕ},
    Rep x M A u → Rep x (M - 1) A' u' → Pre x A A' := by
  have hb : 1 < x := by omega
  intro M
  induction M using Nat.strong_induction_on with
  | _ M IH =>
  intro hM A A' u u' hA hA'
  -- the lowest power `x^e` with a nonzero digit `d`, and `M = R' + x^e d` with `x^{e+1} ∣ R'`
  obtain ⟨e, n', hn', hM'⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : M ≠ 0) x (by omega)
  set d := n' % x
  set q := n' / x
  have dpos : 0 < d := Nat.pos_of_ne_zero fun h => hn' (Nat.dvd_of_mod_eq_zero h)
  have dlt : d < x := Nat.mod_lt _ (by omega)
  set R' := x ^ (e + 1) * q
  have eM : M = R' + x ^ e * d := by
    rw [hM', ← Nat.div_add_mod n' x]; simp only [R', d, q, pow_succ]; ring
  obtain ⟨E, _, he⟩ := total hb e
  obtain ⟨P, _, hP⟩ := total hb R'
  obtain ⟨Z, _, hz⟩ := total hb (x ^ e - 1)
  have xpos : 0 < x ^ e := pow_pos (by omega) _
  have hlt : x ^ e * d < x ^ (e + 1) := by
    rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left dlt xpos
  -- `o(M) = o(R') + ω^E d`
  have dM := Rep.digit he Rep.zero dpos dlt xpos (opow_pos _ omega0_pos)
  simp only [add_zero] at dM
  have oM := addRep hb hP (dvd_mul_right _ _) hlt dM (eM ▸ hA)
  -- `o(M - 1) = o(R') + (ω^E (d-1) + Z)`
  have zlt : x ^ e - 1 < x ^ e := Nat.sub_lt xpos one_pos
  have tail : ∃ T j, Rep x (x ^ e * (d - 1) + (x ^ e - 1)) T j ∧ T = ω ^ E * (d - 1 : ℕ) + Z := by
    rcases Nat.eq_zero_or_pos (d - 1) with h0 | h0
    · exact ⟨Z, _, by simpa [h0] using hz, by simp [h0]⟩
    · exact ⟨_, _, Rep.digit he hz h0 (by omega) zlt ((tailBound hb hz he).mp zlt), rfl⟩
  obtain ⟨T, _, hT, rfl⟩ := tail
  have tlt : x ^ e * (d - 1) + (x ^ e - 1) < x ^ (e + 1) := by
    have : x ^ e * (d - 1) + (x ^ e - 1) < x ^ e * d := by
      have : x ^ e * d = x ^ e * (d - 1) + x ^ e := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel dpos]
      omega
    exact this.trans hlt
  have eM1 : M - 1 = R' + (x ^ e * (d - 1) + (x ^ e - 1)) := by
    have : x ^ e * d = x ^ e * (d - 1) + x ^ e := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel dpos]
    omega
  have oM1 := addRep hb hP (dvd_mul_right _ _) tlt hT (eM1 ▸ hA')
  -- `γ = o(R') + ω^E (d-1)`, with `o(M) = γ + ω^E` and `o(M-1) = γ + Z`
  have dγ : ω ^ E ∣ P + ω ^ E * (d - 1 : ℕ) :=
    dvd_add (dvdRep hb he hP ⟨x * q, by simp only [R', pow_succ]; ring⟩)
      (dvd_mul_right _ _)
  have core : Pre x (ω ^ E) Z :=
    powPred hx he hz fun m hm h1 _ _ _ _ hA hA' =>
      IH m (hm.trans_le (eM ▸ (Nat.le_add_left _ _).trans' (Nat.le_mul_of_pos_right _ dpos)))
        h1 hA hA'
  have s := step1 (x := x) (e := E) dγ core (opow_lt_opow_iff_right one_lt_omega0 |>.mpr
    (lt_add_one E))
  have hd' : ((d : ℕ) : O) = ((d - 1 : ℕ) : O) + 1 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel dpos]
  rw [oM, oM1, hd', mul_add_one, ← add_assoc, ← add_assoc]
  exact s

/-! Step 4. -/

/-- Step 4, both directions: `H_α(x) = H_{P_x(α)}(x+1)`. -/
lemma hardyInv {α : O} {x y : ℕ} (h : Hardy α x y) : (α = 0 ∧ y = x) ∨
    (∃ π, α = π + 1 ∧ Hardy π (x + 1) y) ∨ (∃ α', FS α x α' ∧ Hardy α' x y) := by
  cases h with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ k => exact Or.inr (Or.inl ⟨_, rfl, k⟩)
  | lim f k => exact Or.inr (Or.inr ⟨_, f, k⟩)

/-- Step 4, both directions: `H_α(x) = H_{P_x(α)}(x+1)`. -/
lemma step4 {α π : O} {y : ℕ} (h : Pre x α π) : Hardy α x y ↔ Hardy π (x + 1) y := by
  induction h generalizing y with
  | succ π =>
    constructor
    · intro k
      rcases hardyInv k with ⟨e, -⟩ | ⟨π', e, k⟩ | ⟨_, f, -⟩
      · exact (succNe _ e).elim
      · rwa [add_one_inj.mp e]
      · exact (notSucc f rfl).elim
    · exact Hardy.succ
  | @lim α α' π f _ ih =>
    rw [← ih]
    constructor
    · intro k
      rcases hardyInv k with ⟨rfl, -⟩ | ⟨π', rfl, -⟩ | ⟨_, f', k⟩
      · exact (notZero f).elim
      · exact (notSucc f rfl).elim
      · rwa [fsFun f f' rfl]
    · exact Hardy.lim f

/-! Step 5. -/

/-- Step 5, by induction on the ordinal: from the pair `(seq n k, k+2)` the process reaches `0`
after `N` steps, at the base `k + 2 + N = H_{o(seq n k)}(k+3) - 1`. -/
lemma count (n : ℕ) : ∀ (A : O) (k : ℕ), measure (k + 2) (seq n k) (by omega) = A →
    ∃ N, seq n (k + N) = 0 ∧ (∀ j < N, seq n (k + j) ≠ 0) ∧ Hardy A (k + 3) (k + N + 3) := by
  intro A
  induction A using WellFoundedLT.induction with
  | _ A IH =>
  intro k hk
  have hu : Rep (k + 2) (seq n k) (measure (k + 2) (seq n k) (by omega))
      (change (k + 2) (seq n k) (by omega)) := (measureRep (b := k + 2) (by omega) (seq n k)).choose_spec
  set u := change (k + 2) (seq n k) (by omega)
  rw [hk] at hu
  rcases Nat.eq_zero_or_pos (seq n k) with h0 | hpos
  · refine ⟨0, by simpa using h0, fun j hj => absurd hj (by omega), ?_⟩
    rw [h0] at hu
    obtain rfl := uniq (by omega) hu Rep.zero
    exact Hardy.zero _
  · have next : seq n (k + 1) = u - 1 := by rw [seq]
    obtain ⟨_, hv⟩ := bump (by omega) hu
    have Apos := (orderRep (by omega) Rep.zero hu).mp hpos
    have upos : 0 < u := (orderRep (by omega) Rep.zero hv).mpr Apos
    obtain ⟨_, hw⟩ := measureRep (b := k + 3) (by omega) (u - 1)
    have pre : Pre (k + 3) A (measure (k + 3) (u - 1) (by omega)) := step3 (by omega) u upos hv hw
    obtain ⟨N, z, nz, hh⟩ := IH _ (preLt pre) (k + 1) (by rw [next])
    refine ⟨N + 1, by rw [← z]; ring_nf, fun j hj => ?_, ?_⟩
    · rcases j with _ | j
      · simpa using hpos.ne'
      · have := nz j (by omega)
        rwa [show k + 1 + j = k + (j + 1) by ring] at this
    · have := (step4 pre).mpr (by simpa [show k + 1 + N + 3 = k + (N + 1) + 3 by ring] using hh)
      exact this

/-- logic.sets.goodstein-hardy.proof. The fundamental sequence and the Hardy function are
well defined and the fundamental sequence goes down; the Goodstein sequence of `n` reaches `0`
for the first time after `H_{o_2(n)}(3) - 3` steps. -/
theorem goodsteinHardy (n : ℕ) :
    (∀ {α a b : O} {x : ℕ}, FS α x a → FS α x b → a = b) ∧
    (∀ {α a : O} {x : ℕ}, FS α x a → a < α) ∧
    (∀ {α : O} {x y y' : ℕ}, Hardy α x y → Hardy α x y' → y = y') ∧
    ∃ y, Hardy (measure 2 n (by omega)) 3 y ∧ 3 ≤ y ∧
      seq n (y - 3) = 0 ∧ ∀ j < y - 3, seq n j ≠ 0 := by
  refine ⟨fun h k => fsFun h k rfl, fsLt, fun h k => hardyFun h k rfl rfl, ?_⟩
  obtain ⟨N, z, nz, hh⟩ := count n (measure 2 n (by omega)) 0 rfl
  refine ⟨N + 3, by simpa using hh, by omega, by simpa using z, fun j hj => ?_⟩
  simpa using nz j (by omega)

end Arche.Lessons.LogicTwo.GoodsteinHardy
