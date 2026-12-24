import Mathlib
namespace Arche.Lessons.Dynamics.SamePeriod
open Function

def Least (F : CircleDeg1Lift) (x : ℝ) (q : ℕ) :=
  0 < q ∧ (∃ p : ℤ, (F ^ q) x = x + p) ∧
  ∀ k : ℕ, 0 < k → (∀ p : ℤ, (F ^ k) x ≠ x + p) ∨ q ≤ k

private lemma fixed {G : ℝ → ℝ} (h : StrictMono G) {e : ℕ} (he : 0 < e)
    {x : ℝ} (hx : G^[e] x = x) : G x = x := by
  have grow (n : ℕ) (hn : 0 < n) :
      (G x < x → G^[n] x < x) ∧ (x < G x → x < G^[n] x) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [iterate_succ_apply']
      by_cases hz : n = 0
      · simp [hz]
      obtain ⟨l,r⟩ := ih (by omega)
      exact ⟨fun a => (h (l a)).trans a, fun a => a.trans (h (r a))⟩
  obtain ⟨l,r⟩ := grow e he
  rw [hx] at l r
  exact le_antisymm (le_of_not_gt fun a => lt_irrefl _ (r a))
    (le_of_not_gt fun a => lt_irrefl _ (l a))

private lemma reduced (F : CircleDeg1Lift) (hf : StrictMono F) (x : ℝ)
    (q : ℕ) (hq : Least F x q) (p : ℤ) (hp : (F ^ q) x = x + p) :
    Nat.Coprime p.natAbs q := by
  let e := Nat.gcd p.natAbs q
  have he : 0 < e := Nat.gcd_pos_of_pos_right _ hq.1
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_right p.natAbs q
  change q = e * k at hk
  have hd : (e : ℤ) ∣ p := by
    exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨m,hm⟩ := hd
  let G := fun y => (F ^ k) y - (m : ℝ)
  have hg : StrictMono G := by
    have H : StrictMono ⇑(F ^ k) := by rw [F.coe_pow]; exact hf.iterate k
    exact fun _ _ h => sub_lt_sub_right (H h) _
  have it (i : ℕ) : G^[i] x = (F ^ (i*k)) x + ↑(-(i : ℤ)*m) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply', ih, Nat.succ_mul, Nat.add_comm, pow_add]
      unfold G
      rw [CircleDeg1Lift.map_add_int]
      change _ = (F ^ k) ((F ^ (i*k)) x) + _
      push_cast
      ring
  have ret : G^[e] x = x := by
    rw [it, ← hk, hp, hm]
    push_cast
    ring
  have short : (F ^ k) x = x + m := sub_eq_iff_eq_add.mp (fixed hg he ret)
  have pos := hq.1
  have kp : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hk; omega)
  have le := (hq.2.2 k kp).resolve_left (fun h => h m short)
  change e = 1
  by_contra h
  have := Nat.mul_lt_mul_of_pos_right (show 1 < e by omega) kp
  omega

/-- x.top.dynamics.same-period.solution, with periods expressed in lift coordinates. -/
theorem denominator (F : CircleDeg1Lift) (hf : StrictMono F) (x : ℝ)
    (q : ℕ) (hq : Least F x q) :
    ∃ r : ℚ, (r : ℝ) = F.translationNumber ∧ r.den = q := by
  obtain ⟨p,hp⟩ := hq.2.1
  have hc := reduced F hf x q hq p hp
  refine ⟨(p : ℚ) / (q : ℤ), ?_, ?_⟩
  · rw [F.translationNumber_of_map_pow_eq_add_int hp hq.1]
    push_cast
    rfl
  · have H := Rat.den_div_eq_of_coprime (a := p) (b := q) (by exact_mod_cast hq.1)
      (by simpa using hc)
    exact Int.ofNat_injective H

/-- x.top.dynamics.same-period.solution -/
theorem same (F : CircleDeg1Lift) (hf : StrictMono F) (x y : ℝ)
    (q k : ℕ) (hx : Least F x q) (hy : Least F y k) : q = k := by
  obtain ⟨a,ha,qa⟩ := denominator F hf x q hx
  obtain ⟨b,hb,kb⟩ := denominator F hf y k hy
  have h : a = b := Rat.cast_injective (ha.trans hb.symm)
  exact qa.symm.trans ((congrArg Rat.den h).trans kb)
