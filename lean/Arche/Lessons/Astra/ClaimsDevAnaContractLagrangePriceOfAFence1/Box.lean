import Mathlib

open Filter Topology Set

namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Box

def Best (s x y z : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = s ∧
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = s → a*b*c ≤ x*y*z

lemma exists_best (s : ℝ) (hs : 0 < s) : ∃ x y z, Best s x y z := by
  let D := Icc (0, 0, 0) (s, s, s) ∩ {v : ℝ × ℝ × ℝ | v.1 + v.2.1 + v.2.2 = s}
  have hc : IsCompact D := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have mem (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (e : a+b+c=s) :
      (a, b, c) ∈ D := by
    exact ⟨⟨⟨ha,hb,hc⟩, by exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩⟩, e⟩
  have ne : D.Nonempty := ⟨_, mem s 0 0 hs.le le_rfl le_rfl (by ring)⟩
  obtain ⟨⟨x,y,z⟩, hm, h⟩ := hc.exists_isMaxOn ne
    (show ContinuousOn (fun v => v.1 * v.2.1 * v.2.2) D by fun_prop)
  exact ⟨x,y,z,hm.1.1.1,hm.1.1.2.1,hm.1.1.2.2,hm.2,
    fun a b c ha hb hc e => h (mem a b c ha hb hc e)⟩

-- Along a sum-preserving line, the two corresponding partial derivatives agree.
lemma equal_sides {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (maxim : ∀ t : ℝ, 0 ≤ x+t → 0 ≤ y-t → (x+t)*(y-t)*z ≤ x*y*z) : x = y := by
  have h : IsLocalMax (fun t => (x+t)*(y-t)*z) 0 := by
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hx) hy] with t ht
    change (x+t)*(y-t)*z ≤ (x+0)*(y-0)*z
    simpa using maxim t (by linarith [ht.1]) (by linarith [ht.2])
  have d := (((hasDerivAt_id' (0 : ℝ)).const_add x).mul
    ((hasDerivAt_id' (0 : ℝ)).const_sub y)).mul_const z
  have eq := h.hasDerivAt_eq_zero d
  apply mul_right_cancel₀ hz.ne'
  linarith

lemma unique {s x y z : ℝ} (hs : 0 < s) (h : Best s x y z) : x = y ∧ y = z := by
  obtain ⟨hx, hy, hz, e, m⟩ := h
  have p : 0 < x*y*z := lt_of_lt_of_le (by positivity)
    (m (s/3) (s/3) (s/3) (by positivity) (by positivity) (by positivity) (by ring))
  have px : 0 < x := hx.lt_of_ne (by rintro rfl; simp at p)
  have py : 0 < y := hy.lt_of_ne (by rintro rfl; simp at p)
  have pz : 0 < z := hz.lt_of_ne (by rintro rfl; simp at p)
  refine ⟨equal_sides px py pz (fun t a b => m _ _ _ a b hz (by linarith)),
    equal_sides py pz px (fun t a b => ?_)⟩
  linarith [m _ _ _ hx a b (by linarith)]

theorem certificate (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x*y*z ≤ ((x+y+z)/3)^3 ∧ (x*y*z = ((x+y+z)/3)^3 ↔ x = y ∧ y = z) := by
  rcases eq_or_lt_of_le (show 0 ≤ x+y+z by positivity) with e | hs
  · have : x = 0 := by linarith
    have : y = 0 := by linarith
    have : z = 0 := by linarith
    subst x y z
    norm_num
  obtain ⟨a,b,c,h⟩ := exists_best _ hs
  obtain ⟨rfl, rfl⟩ := unique hs h
  have eq : ((x+y+z)/3)^3 = a*a*a := by rw [← h.2.2.2.1]; ring
  refine ⟨eq ▸ ?_, ?_⟩
  · exact h.2.2.2.2 x y z hx hy hz rfl
  constructor
  · intro he
    apply unique hs
    refine ⟨hx, hy, hz, rfl, fun i j k hi hj hk e => ?_⟩
    rw [he, eq]
    exact h.2.2.2.2 _ _ _ hi hj hk e
  · rintro ⟨rfl, rfl⟩
    ring

end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Box
