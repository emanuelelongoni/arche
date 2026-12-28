import Arche.Lessons.Astra.NtProgressions3.Digits
namespace Arche.Lessons.Astra.NtProgressions3.Ends
noncomputable section
open Filter Real Topology
variable {q : ℕ} [NeZero q]
def primes (a : (ZMod q)ˣ) (x : ℝ) :=
  (Finset.Ioc 0 ⌊x⌋₊).filter fun p => p.Prime ∧ p ≡ (a : ZMod q).val [MOD q]

def window (a : (ZMod q)ˣ) (ε x : ℝ) := primes a ((1+ε)*x) \ primes a x

lemma mem {a : (ZMod q)ˣ} {ε x : ℝ} {p : ℕ} (hx : 0 < x) (he : 0 < ε) :
    p ∈ window a ε x ↔ p.Prime ∧ (p : ZMod q) = a ∧ x < p ∧ (p:ℝ) ≤ (1+ε)*x := by
  have h : (p:ZMod q) = a ↔ p ≡ (a:ZMod q).val [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  simp only [window, primes, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc,
    Nat.le_floor_iff hx.le, Nat.le_floor_iff (show 0 ≤ (1+ε)*x by positivity),h]
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,hp,ha⟩,hn⟩
    exact ⟨hp,ha,lt_of_not_ge (fun h => hn ⟨⟨h1,h⟩,hp,ha⟩),h2⟩
  · rintro ⟨hp,ha,h1,h2⟩
    exact ⟨⟨⟨hp.pos,h2⟩,hp,ha⟩,fun h => h1.not_ge h.1.2⟩

theorem many (a : (ZMod q)ˣ) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun x => (window a ε x).card) atTop atTop := by
  let m : ℝ := q.totient
  have hm : 0 < m := by unfold m; exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  let c := 1+ε
  have hc : 1 < c := by unfold c; linarith
  have hc0 : 0 < c := by linarith
  have h (x : ℝ) (hx : 1 < x) : x < c*x := lt_mul_of_one_lt_left (by linarith) hc
  have hp : Tendsto (fun x => ((primes a x).card : ℝ)*log x/x) atTop (𝓝 m⁻¹) :=
    Nat.tendsto_card_prime_modEq_mul_log_div_atTop (ZMod.val_coe_unit_coprime a)
  have hl : Tendsto (fun x => log x/log (c*x)) atTop (𝓝 1) := by
    have l := (tendsto_const_nhds (x := log c)).div_atTop tendsto_log_atTop
    have l' := ((l.add_const 1).inv₀ (by norm_num))
    rw [zero_add,inv_one] at l'
    refine l'.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [log_mul hc0.ne' (by linarith)]
    have := (log_pos hx).ne'
    rw [← div_self this,← add_div,inv_div]
  have hd : Tendsto (fun x => ((window a ε x).card : ℝ)*log x/x)
      atTop (𝓝 (ε*m⁻¹)) := by
    have h1 := (((hp.comp (tendsto_id.const_mul_atTop hc0)).mul hl).mul_const c).sub hp
    rw [show m⁻¹ * 1 * c - m⁻¹ = ε*m⁻¹ by unfold c;ring] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hs : primes a x ⊆ primes a (c*x) := by
      intro p hp
      obtain ⟨⟨h0,hp'⟩,hpr⟩ := Finset.mem_filter.mp hp |>.imp_left Finset.mem_Ioc.mp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h0,hp'.trans (Nat.floor_mono (h x hx).le)⟩,hpr⟩
    change ((primes a (c*x)).card : ℝ)*log (c*x)/(c*x)*(log x/log (c*x))*c -
      (primes a x).card*log x/x = ((primes a (c*x) \ primes a x).card : ℝ)*log x/x
    rw [Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs)]
    have := (log_pos (hx.trans (h x hx))).ne'
    have hx0 : 0 < x := by linarith
    field_simp
  have ht : Tendsto (fun x => x/log x) atTop atTop := by
    have h0 : Tendsto (fun x : ℝ => log x/x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero,by
        filter_upwards [eventually_gt_atTop 1] with x hx using div_pos (log_pos hx) (by linarith)⟩
    simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h0
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine (hd.pos_mul_atTop (by positivity) ht).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have := (log_pos hx).ne'
  have hx0 : 0 < x := by linarith
  field_simp

theorem somePrime (a : (ZMod q)ˣ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p:ZMod q) = a ∧ x < p ∧ (p:ℝ) ≤ (1+ε)*x := by
  filter_upwards [(many a ε he).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with x hx hx0
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hx
  exact ⟨p,(mem hx0 he).mp hp⟩

theorem certificate :
    (∀ (m : ℕ) [NeZero m] (a : (ZMod m)ˣ) (ε : ℝ), 0 < ε →
      Tendsto (fun x => (window a ε x).card) atTop atTop ∧
      ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p:ZMod m) = a ∧ x < p ∧ (p:ℝ) ≤ (1+ε)*x) ∧
    (∀ k : ℕ, 1 ≤ k → {p : ℕ | Digits.Matches k p}.Infinite) ∧ Digits.Matches 2026 202627 := by
  refine ⟨fun m _ a ε he => ⟨many a ε he,somePrime a ε he⟩,Digits.digits ?_,Digits.sample⟩
  intro ε he
  let a : (ZMod 10)ˣ := ((ZMod.isUnit_iff_coprime 7 10).mpr (by decide)).unit
  filter_upwards [somePrime a ε he] with x hx
  obtain ⟨p,hp,hz,h1,h2⟩ := hx
  have eq : (p : ZMod 10) = ((7:ℕ):ZMod 10) := hz
  exact ⟨p,hp,(ZMod.natCast_eq_natCast_iff p 7 10).mp eq,h1,h2⟩
end
end Arche.Lessons.Astra.NtProgressions3.Ends
