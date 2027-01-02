import Arche.Lessons.Astra.ClaimsWalks1.Hitting

namespace Arche.Lessons.Astra.ClaimsWalks1.Least
open Shared Hitting Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] (G : Net V)

def boundary (o : V) (B : Set V) (f : V → ℝ) :=
  f o = 1 ∧ ∀ z ∈ B, f z = 0

def Connected (o : V) := ∀ x, Relation.ReflTransGen (fun u v => v ∈ G.nb u) o x

private lemma all_cover (f : V → ℝ) : covers G univ f :=
  fun _ _ => ⟨mem_univ _,subset_univ _⟩

lemma definite (o : V) (hc : Connected G o) (g : V → ℝ) (zero : g o = 0)
    (he : energy G univ g = 0) : ∀ x, g x = 0 := by
  unfold energy at he
  have hz := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg
    (fun y _ => show 0 ≤ (G.w x y:ℝ)*(g x-g y)^2 by positivity))).mp
      ((div_eq_zero_iff.mp he).resolve_right (by norm_num))
  have step (x y : V) (h : y ∈ G.nb x) : g x = g y := by
    have e := (sum_eq_zero_iff_of_nonneg (fun z _ => show 0 ≤
      (G.w x z:ℝ)*(g x-g z)^2 by positivity)).mp (hz x (mem_univ _)) y (mem_univ _)
    have hn : (G.w x y:ℝ) ≠ 0 := by exact_mod_cast ((G.mem x y).mp h).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hn))
  intro x
  induction hc x with
  | refl => exact zero
  | tail _ edge ih => exact (step _ _ edge).symm.trans ih

lemma expand (h f : V → ℝ)
    (hz : ∀ x, (f x - h x) * lap G h x = 0) :
    energy G univ f = energy G univ h + energy G univ (f-h) := by
  have mix := mixed G univ (f-h) h (all_cover G _)
  simp only [Pi.sub_apply,hz,sum_const_zero,mul_zero] at mix
  unfold energy
  rw [← add_div]
  have e : ∀ x y : V, (G.w x y:ℝ)*(f x - f y)^2 =
      G.w x y*(h x - h y)^2 + G.w x y*((f-h) x - (f-h) y)^2 +
      2 * (G.w x y * ((f x-h x)-(f y-h y)) * (h x-h y)) := by
    intro x y
    simp only [Pi.sub_apply]
    ring
  simp_rw [e,sum_add_distrib,← mul_sum,mix,mul_zero,add_zero]

lemma cross (o : V) (B : Set V) (f g : V → ℝ) (hf : boundary o B f)
    (hg : ∀ x, x ≠ o → x ∉ B → lap G g x = 0) :
    (∑ x, ∑ y, (G.w x y:ℝ)*(f x-f y)*(g x-g y)) = 2 * lap G g o := by
  rw [mixed G univ f g (all_cover G _),sum_eq_single o]
  · rw [hf.1,one_mul]
  · intro x _ ne
    by_cases hx : x ∈ B
    · simp [hf.2 x hx]
    simp [hg x ne hx]
  · simp

/-- Sort the mixed energy in both orders. The second potential is the
complement of the probability to hit the border before home. -/
lemma value (o : V) (B : Set V) (ho : o ∉ B) (h : V → ℝ) (hb : boundary o B h)
    (hh : ∀ x, x ≠ o → x ∉ B → lap G h x = 0) :
    energy G univ h = deg G o * mean G (hit G B {o}) o := by
  let p := hit G B {o}
  let g : V → ℝ := fun x => 1 - p x
  have po : p o = 0 := by unfold p; rw [eqn]; simp [ho]
  have gb : boundary o B g := by
    refine ⟨by simp [g,po], fun x hx => ?_⟩
    have e : p x = 1 := by unfold p; rw [eqn]; simp [hx]
    simp [g,e]
  have gl (x : V) : lap G g x = -lap G p x := by
    unfold lap g
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have gh (x : V) (hx : x ≠ o) (hxB : x ∉ B) : lap G g x = 0 := by
    have e : p x = mean G p x := by unfold p; rw [eqn G B {o} x]; simp [hxB,hx]
    rw [gl,lap_eq,e,sub_self,mul_zero,neg_zero]
  have equal : 2 * lap G h o = 2 * lap G g o := by
    rw [← cross G o B g h gb hh,← cross G o B h g hb gh]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have self := cross G o B h h hb hh
  unfold energy
  simp_rw [sq,← mul_assoc]
  rw [self,equal,gl,lap_eq,po]
  change _ = deg G o * mean G p o
  ring

theorem certificate (o : V) (B : Set V) (_nonempty : B.Nonempty) (ho : o ∉ B)
    (hc : Connected G o) (h : V → ℝ) (hb : boundary o B h)
    (harm : ∀ x, x ≠ o → x ∉ B → h x = mean G h x) :
    (∀ f, boundary o B f → energy G univ h ≤ energy G univ f ∧
      (energy G univ f = energy G univ h ↔ f = h)) ∧
    energy G univ h = deg G o * mean G (hit G B {o}) o := by
  have hh (x : V) (hx : x ≠ o) (hn : x ∉ B) : lap G h x = 0 := by
    rw [lap_eq,harm x hx hn,sub_self,mul_zero]
  refine ⟨fun f hf => ?_, value G o B ho h hb hh⟩
  have e := expand G h f (by
    intro x
    by_cases eq : x = o
    · simp [eq,hf.1,hb.1]
    by_cases hx : x ∈ B
    · simp [hf.2 x hx,hb.2 x hx]
    simp [hh x eq hx])
  refine ⟨?_, fun he => ?_, fun eq => by rw [eq]⟩
  · rw [e]
    exact le_add_of_nonneg_right (by unfold energy; positivity)
  · have hz : energy G univ (f-h) = 0 := by linarith
    funext x
    exact sub_eq_zero.mp (definite G o hc (f-h) (by simp [hf.1,hb.1]) hz x)

end
end Arche.Lessons.Astra.ClaimsWalks1.Least
