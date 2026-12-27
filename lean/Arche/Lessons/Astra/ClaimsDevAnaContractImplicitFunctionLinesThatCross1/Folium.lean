import Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Shared
open Set Filter Topology

open Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Folium

def F (x y : ℝ) := x^3 + y^3 - 3*x*y
def a := (2 : ℝ) ^ (1/3 : ℝ)
def b := (4 : ℝ) ^ (1/3 : ℝ)

private lemma cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/3 : ℝ))^3 = x := by
  simpa only [one_div, Nat.cast_ofNat] using rpow_inv_natCast_pow hx (by decide : (3:ℕ) ≠ 0)

private lemma dx (x y : ℝ) : HasDerivAt (fun t => F t y) (3*x^2 - 3*y) x := by
    unfold F
    convert ((hasDerivAt_pow 3 x).add_const (y^3)).sub
      (((hasDerivAt_id' x).const_mul 3).mul_const y) using 1
    norm_num

private lemma critical (x y : ℝ) :
    (deriv (fun t => F t y) x = 0 ∧ deriv (F x) y = 0) ↔
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by
  have dy : HasDerivAt (F x) (3*y^2 - 3*x) y := by
    unfold F
    convert ((hasDerivAt_pow 3 y).const_add (x^3)).sub
      ((hasDerivAt_id' y).const_mul (3*x)) using 1
    norm_num
  rw [(dx x y).deriv,dy.deriv]
  constructor
  · rintro ⟨h,k⟩
    have yy : y = x^2 := by linarith
    rw [yy] at k
    have e : x * (x-1) * (x^2+x+1) = 0 := by linear_combination k/3
    have p : 0 < x^2+x+1 := by nlinarith [sq_nonneg (x+1/2)]
    rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right p.ne') with z|z
    · left; simp [yy,z]
    · right; simp [yy,sub_eq_zero.mp z]
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

theorem certificate :
    (∀ x y, (deriv (fun t => F t y) x = 0 ∧ deriv (F x) y = 0) ↔
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1)) ∧
    F 0 0 = 0 ∧ F 1 1 = -1 ∧ (∀ t, F t t = 2*t^3 - 3*t^2 ∧ F t (-t) = 3*t^2) ∧
    0 < a ∧ 0 < b ∧ F a b = 0 ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → F x y = 0 → y ≤ b ∧ (y = b → x = a) := by
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ca : a^3 = 2 := cube (by norm_num)
  have cb : b^3 = 4 := cube (by norm_num)
  have ab : F a b = 0 := by
    have e : a*b = 2 := by
      refine (pow_left_inj₀ ?_ ?_ (by decide : (3:ℕ) ≠ 0)).mp ?_ <;> try positivity
      rw [mul_pow, ca, cb]
      norm_num
    unfold F
    linarith
  refine ⟨critical, by norm_num [F], by norm_num [F], fun t => by unfold F; constructor <;> ring,
    ha,hb,ab,?_⟩
  let S := {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ F z.1 z.2 = 0}
  have bound (x y : ℝ) (hy : 0 ≤ y) (le : y ≤ x) (e : F x y = 0) : x ≤ 3 := by
    by_contra! lt
    unfold F at e
    nlinarith [pow_nonneg hy 3, mul_nonneg (hy.trans le) (sub_nonneg.mpr le),
      mul_pos (sq_pos_of_pos (show 0 < x by linarith)) (sub_pos.mpr lt)]
  have compact : IsCompact S := by
    have closed : IsClosed S := by
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_eq (show Continuous (fun z : ℝ × ℝ => F z.1 z.2) by unfold F; fun_prop)
            continuous_const))
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed
      (show S ⊆ Icc (0:ℝ) 3 ×ˢ Icc (0:ℝ) 3 from ?_)
    rintro ⟨x,y⟩ ⟨hx,hy,e⟩
    change F x y = 0 at e
    rcases le_total y x with l|l
    · have h := bound x y hy l e
      exact ⟨⟨hx,h⟩, ⟨hy,l.trans h⟩⟩
    have h := bound y x hx l (by unfold F at *; linarith)
    exact ⟨⟨hx,l.trans h⟩, ⟨hy,h⟩⟩
  have mem : (a,b) ∈ S := ⟨ha.le,hb.le,ab⟩
  have top (x y : ℝ) (h : (x,y) ∈ S) (m : ∀ z ∈ S, z.2 ≤ y) : x = a ∧ y = b := by
    have yp : 0 < y := hb.trans_le (m _ mem)
    have eq : F x y = 0 := h.2.2
    have xp : 0 < x := by
      refine lt_of_le_of_ne h.1 ?_
      intro z
      rw [← z] at eq
      simp [F,yp.ne'] at eq
    have flat : 3*x^2-3*y = 0 := by
      by_contra ne
      obtain ⟨g,gy,sol⟩ := Shared.root (fun z : ℝ × ℝ => F z.2 z.1) y x _
        (by unfold F; fun_prop) eq (dx x y) ne
      have c : ContinuousAt g y := sol.self_of_nhds.1.continuousAt
      have good := sol.and (c.eventually_const_lt (show 0 < g y by rwa [gy]))
      obtain ⟨w,⟨hw,hg⟩,lt⟩ := ((good.filter_mono (nhdsWithin_le_nhds (s := Ioi y))).and
        self_mem_nhdsWithin).exists
      have wy : y < w := lt
      exact wy.not_ge (m (g w,w) ⟨hg.le, (yp.trans wy).le, hw.2⟩)
    have yy : y = x^2 := by linarith
    unfold F at eq
    rw [yy] at eq
    have zz : x^3*(x^3-2) = 0 := by linear_combination eq
    have xc : x^3 = 2 := sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_left (by positivity))
    refine ⟨(pow_left_inj₀ xp.le ha.le (by decide : (3:ℕ) ≠ 0)).mp (xc.trans ca.symm),
      (pow_left_inj₀ yp.le hb.le (by decide : (3:ℕ) ≠ 0)).mp ?_⟩
    rw [yy, ← pow_mul, Nat.mul_comm, pow_mul, xc, cb]
    norm_num
  obtain ⟨⟨u,v⟩,hm,hmx⟩ := compact.exists_isMaxOn ⟨_,mem⟩ continuous_snd.continuousOn
  have vb := (top u v hm (fun _ hz => hmx hz)).2
  have upper (z) (hz : z ∈ S) : z.2 ≤ b := le_trans (hmx hz) vb.le
  intro x y hx hy hf
  have h : (x,y) ∈ S := ⟨hx,hy,hf⟩
  exact ⟨upper _ h, fun e => (top x y h (fun z hz => (upper z hz).trans_eq e.symm)).1⟩

end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Folium
