import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Square
open Set Real
noncomputable section

def s (x : ℝ) := sin (2*π*x)
def c (x : ℝ) := cos (2*π*x)
def periodicMode (u : ℝ → ℝ) : Prop := u 0 = u 1 ∧ deriv u 0 = deriv u 1 ∧
  ∀ t, -deriv (deriv u) t = 4 * π^2 * u t

lemma ring_modes : periodicMode s ∧ periodicMode c ∧
    (∀ a b : ℝ, (∀ x ∈ Icc (0:ℝ) 1, a * s x + b * c x = 0) → a = 0 ∧ b = 0) := by
  have ds : deriv s = fun x => c x * (2*π) := by
    funext x
    simpa [c] using! (((hasDerivAt_id' x).const_mul (2*π)).sin).deriv
  have dc : deriv c = fun x => -s x * (2*π) := by
    funext x
    simpa [s] using! (((hasDerivAt_id' x).const_mul (2*π)).cos).deriv
  have hs : Differentiable ℝ s := by unfold s; fun_prop
  have hc : Differentiable ℝ c := by unfold c; fun_prop
  refine ⟨⟨by simp [s],by simp [ds,c],?_⟩,⟨by simp [c],by simp [dc,s],?_⟩,?_⟩
  · intro t
    rw [ds,deriv_mul_const (hc t),dc]; ring
  · intro t
    rw [dc]; change -deriv (fun x => (-s) x * (2*π)) t = _
    rw [deriv_mul_const (hs.neg t),(hs t).hasDerivAt.neg.deriv,ds]; ring
  · intro a b h
    have hb : b = 0 := by simpa [s,c] using h 0 (by norm_num)
    have hq := h (1/4) (by norm_num)
    rw [s,show 2*π*(1/4)=π/2 by ring,sin_pi_div_two,hb] at hq
    exact ⟨by simpa using hq,hb⟩

def u (j k : ℕ) (x y : ℝ) := sin (j*x) * sin (k*y)

lemma modes (j k : ℕ) :
    (∀ t, u j k 0 t = 0 ∧ u j k π t = 0 ∧ u j k t 0 = 0 ∧ u j k t π = 0) ∧
    (∀ x y, -(deriv (deriv (fun t => u j k t y)) x + deriv (deriv (u j k x)) y) =
      ((j:ℝ)^2 + (k:ℝ)^2) * u j k x y) := by
  constructor
  · intro t; simp [u,Real.sin_nat_mul_pi]
  intro x y
  have d1 : deriv (fun t => u j k t y) = fun t => cos (j*t) * j * sin (k*y) := by
    funext t
    simpa [u] using ((((hasDerivAt_id' t).const_mul (j:ℝ)).sin).mul_const (sin (k*y))).deriv
  have d2 : deriv (u j k x) = fun t => sin (j*x) * (cos (k*t) * k) := by
    funext t
    simpa only [mul_one] using! ((((hasDerivAt_id' t).const_mul (k:ℝ)).sin).const_mul (sin (j*x))).deriv
  rw [d1,d2,(((((hasDerivAt_id' x).const_mul (j:ℝ)).cos).mul_const (j:ℝ)).mul_const (sin (k*y))).deriv,
    (((((hasDerivAt_id' y).const_mul (k:ℝ)).cos).mul_const (k:ℝ)).const_mul (sin (j*x))).deriv]
  unfold u
  ring

def pairs : List (ℕ × ℕ) := [(1,1),(1,2),(2,1),(2,2),(1,3),(3,1)]

lemma first : pairs.Nodup ∧ pairs.map (fun p => p.1^2+p.2^2) = [2,5,5,8,10,10] ∧
    ∀ j k : ℕ, (j,k) ∈ pairs ↔ 0 < j ∧ 0 < k ∧ j^2+k^2 ≤ 10 := by
  refine ⟨by decide,by rfl,?_⟩
  intro j k
  constructor
  · simp [pairs]; rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  · rintro ⟨a,b,h⟩
    have hj : j ≤ 3 := by nlinarith
    have hk : k ≤ 3 := by nlinarith
    interval_cases j <;> interval_cases k <;> first | decide | norm_num at h


def strip (a b : ℝ) := Ioo 0 π ×ˢ Ioo a b
def D := {p : ℝ × ℝ | p ∈ strip 0 π ∧ u 1 3 p.1 p.2 ≠ 0}

lemma zeros (x y : ℝ) (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π) :
    u 1 3 x y = 0 ↔ y = π/3 ∨ y = 2*π/3 := by
  simp only [u,Nat.cast_one,Nat.cast_ofNat,one_mul,mul_eq_zero,
    (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne',false_or]
  constructor
  · intro h
    obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp h
    have h0 : (0:ℝ) < n := pos_of_mul_pos_left (by rw [hn]; linarith [hy.1]) pi_pos.le
    have h3 : (n:ℝ) < 3 := (mul_lt_mul_iff_left₀ pi_pos).mp (by linarith [hy.2])
    have a : (0:ℤ) < n := by exact_mod_cast h0
    have b : n < 3 := by exact_mod_cast h3
    interval_cases n <;> norm_num at hn <;> first | left; linarith | right; linarith
  · rintro (rfl|rfl)
    · rw [show 3*(π/3) = π by ring,sin_pi]
    · rw [show 3*(2*π/3) = 2*π by ring,sin_two_pi]

lemma memD (p : ℝ × ℝ) : p ∈ D ↔
    (0 < p.1 ∧ p.1 < π) ∧ 0 < p.2 ∧ p.2 < π ∧ p.2 ≠ π/3 ∧ p.2 ≠ 2*π/3 := by
  constructor
  · rintro ⟨⟨hx,hy⟩,hn⟩
    exact ⟨hx,hy.1,hy.2,not_or.mp (mt (zeros _ _ hx hy).mpr hn)⟩
  · rintro ⟨hx,a,b,h⟩
    exact ⟨⟨hx,a,b⟩,mt (zeros _ _ hx ⟨a,b⟩).mp (not_or.mpr h)⟩

lemma component {a b : ℝ} (sub : strip a b ⊆ D)
    (ha : ∀ q ∈ D, q.2 ≠ a) (hb : ∀ q ∈ D, q.2 ≠ b)
    {p : ℝ × ℝ} (hp : p ∈ strip a b) :
    connectedComponentIn D p = strip a b := by
  refine Subset.antisymm ?_ ((isPreconnected_Ioo.prod isPreconnected_Ioo).subset_connectedComponentIn hp sub)
  intro q hq
  have h := mem_connectedComponentIn (sub hp)
  have iv := @isPreconnected_connectedComponentIn _ _ p D
  refine ⟨((connectedComponentIn_subset D p hq).1.1),?_,?_⟩
  · by_contra! e
    obtain ⟨v,hv,he⟩ := iv.intermediate_value hq h continuous_snd.continuousOn
      (show a ∈ Icc q.2 p.2 from ⟨e,hp.2.1.le⟩)
    exact ha v (connectedComponentIn_subset D p hv) he
  · by_contra! e
    obtain ⟨v,hv,he⟩ := iv.intermediate_value h hq continuous_snd.continuousOn
      (show b ∈ Icc p.2 q.2 from ⟨hp.2.2.le,e⟩)
    exact hb v (connectedComponentIn_subset D p hv) he


lemma three : (connectedComponentIn D '' D).ncard = 3 := by
  let A := strip 0 (π/3)
  let B := strip (π/3) (2*π/3)
  let C := strip (2*π/3) π
  have hpi := pi_pos
  have hd (p : ℝ × ℝ) : p ∈ D ↔ p ∈ A ∨ p ∈ B ∨ p ∈ C := by
    simp only [memD,A,B,C,strip,mem_prod,mem_Ioo]
    grind
  have ea {p} (h : p ∈ A) : connectedComponentIn D p = A :=
    component (fun q e => (hd q).mpr (.inl e))
      (fun q e => ((memD q).mp e).2.1.ne') (fun q e => ((memD q).mp e).2.2.2.1) h
  have eb {p} (h : p ∈ B) : connectedComponentIn D p = B :=
    component (fun q e => (hd q).mpr (.inr (.inl e)))
      (fun q e => ((memD q).mp e).2.2.2.1) (fun q e => ((memD q).mp e).2.2.2.2) h
  have ec {p} (h : p ∈ C) : connectedComponentIn D p = C :=
    component (fun q e => (hd q).mpr (.inr (.inr e)))
      (fun q e => ((memD q).mp e).2.2.2.2) (fun q e => ((memD q).mp e).2.2.1.ne) h
  have a : (π/2,π/6) ∈ A := by simp only [A,strip,mem_prod,mem_Ioo]; constructor <;> constructor <;> linarith
  have b : (π/2,π/2) ∈ B := by simp only [B,strip,mem_prod,mem_Ioo]; constructor <;> constructor <;> linarith
  have c : (π/2,5*π/6) ∈ C := by simp only [C,strip,mem_prod,mem_Ioo]; constructor <;> constructor <;> linarith
  have e : connectedComponentIn D '' D = {A,B,C} := by
    ext S
    simp only [mem_image,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨p,h,rfl⟩
      rcases (hd p).mp h with h|h|h
      · exact .inl (ea h)
      · exact .inr (.inl (eb h))
      · exact .inr (.inr (ec h))
    · rintro (rfl|rfl|rfl)
      · exact ⟨_,(hd _).mpr (.inl a),ea a⟩
      · exact ⟨_,(hd _).mpr (.inr (.inl b)),eb b⟩
      · exact ⟨_,(hd _).mpr (.inr (.inr c)),ec c⟩
  have ab : A ≠ B := by intro he; rw [he] at a; have := a.2.1; dsimp at this; linarith
  have ac : A ≠ C := by intro he; rw [he] at a; have := a.2.1; dsimp at this; linarith
  have bc : B ≠ C := by intro he; rw [he] at b; have := b.2.1; dsimp at this; linarith
  rw [e,ncard_insert_of_notMem (by simp [ab,ac]),ncard_insert_of_notMem (by simp [bc]),
    ncard_singleton]


theorem certificate :
    (periodicMode s ∧ periodicMode c ∧
    (∀ a b : ℝ, (∀ x ∈ Icc (0:ℝ) 1, a * s x + b * c x = 0) → a = 0 ∧ b = 0)) ∧
    (∀ j k : ℕ, (∀ t, u j k 0 t = 0 ∧ u j k π t = 0 ∧ u j k t 0 = 0 ∧ u j k t π = 0) ∧
    (∀ x y, -(deriv (deriv (fun t => u j k t y)) x + deriv (deriv (u j k x)) y) =
      ((j:ℝ)^2 + (k:ℝ)^2) * u j k x y)) ∧
    (pairs.Nodup ∧ pairs.map (fun p => p.1^2+p.2^2) = [2,5,5,8,10,10] ∧
    ∀ j k : ℕ, (j,k) ∈ pairs ↔ 0 < j ∧ 0 < k ∧ j^2+k^2 ≤ 10) ∧
    (∀ x y : ℝ, x ∈ Ioo 0 π → y ∈ Ioo 0 π → (u 1 3 x y = 0 ↔ y = π/3 ∨ y = 2*π/3)) ∧
    (connectedComponentIn D '' D).ncard = 3 :=
  ⟨ring_modes,modes,first,zeros,three⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Square
