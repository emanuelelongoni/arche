import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Projection
import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Edge

/-! Coefficients of the scaled recurrence in the original coordinates of the hexagon. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Band

open Spectral Slice HahnDefs Labels Projection Real Filter
open scoped Classical Topology
noncomputable section

def up (n t : ℕ) (x : ℤ) : ℝ :=
  ((t : ℝ)/n + 1 - 1/(n:ℝ) - (x:ℝ)/n) * (2 - 1/(n:ℝ) - (x:ℝ)/n)

def dn (n t : ℕ) (x : ℤ) : ℝ :=
  ((x:ℝ)/n) * (1 - (t:ℝ)/n + (x:ℝ)/n)

def diag (n t : ℕ) (x : ℤ) : ℝ := up n t x + dn n t x

def link (n t : ℕ) (x : ℤ) : ℝ := -sqrt (up n t x * dn n t (x+1))

variable {n t : ℕ}

theorem scaled (hn : 0 < n) (ht : t ≤ n+n) {x : ℤ} {y : ℕ} (e : x = lo n t + y) :
    B n (extra n t) y / (n:ℝ)^2 = up n t x ∧ E n (extra n t) y / (n:ℝ)^2 = dn n t x := by
  obtain ⟨hb,he⟩ := real_coeff ht e
  have hn' : 0 < (n : ℝ) := by positivity
  rw [hb,he,up,dn]
  constructor <;> field_simp

theorem band (hn : 0 < n) (ht : t ≤ n+n) {x : ℤ} {y : ℕ} (e : x = lo n t + y) :
    -sqrt (B n (extra n t) y * E n (extra n t) (y+1)) / (n:ℝ)^2 = link n t x := by
  have e' : x+1 = lo n t + (↑(y+1 : ℕ) : ℤ) := by omega
  rw [link,← (scaled hn ht e).1,← (scaled hn ht e').2,div_mul_div_comm,← sq,
    sqrt_div' _ (sq_nonneg _),sqrt_sq (sq_nonneg _),neg_div]

/-- At the two extremes a missing neighbour has coordinate zero.
Every actual neighbour is evaluated by the same link formula. -/
theorem row (hn : 0 < n) (ht : t ≤ n+n) {x : ℤ}
    (hx : 0 ≤ x - lo n t ∧ x - lo n t < (↑(n+extra n t) : ℤ))
    (k : Fin (n+extra n t)) :
    evals n t k * coord (vec n t k) (x-lo n t) =
      diag n t x * coord (vec n t k) (x-lo n t) +
      link n t x * coord (vec n t k) (x-lo n t + 1) +
      link n t (x-1) * coord (vec n t k) (x-lo n t - 1) := by
  let i : Fin (n+extra n t) := ⟨(x-lo n t).toNat,by omega⟩
  have hi : x - lo n t = i.val := by dsimp [i]; omega
  have e : x = lo n t + i.val := by omega
  rw [hi,coord_fin,evals,div_mul_eq_mul_div,← (data hn ht).2.1 k i,Finset.sum_div]
  let M := Matrix.of fun y z => J n (extra n t) y z / (n:ℝ)^2
  have he (y z : Fin (n+extra n t)) :
      J n (extra n t) y z * vec n t k z / (n:ℝ)^2 = M y z * vec n t k z :=
    (div_mul_eq_mul_div _ _ _).symm
  simp_rw [he]
  apply Spectral.step
  intro j
  simp only [M,J,Matrix.of_apply]
  split_ifs with h h' h''
  · rw [add_div,(scaled hn ht e).1,(scaled hn ht e).2,diag]
  · rw [← h',band hn ht e]
  · rw [← h'',band hn ht (show x-1 = lo n t + j.val by omega)]
  · exact zero_div _

def β (P : Point) : ℝ := (P.1+1-P.2)*(2-P.2)
def η (P : Point) : ℝ := P.2*(1-P.1+P.2)
def D (P : Point) := β P + η P
def H (P : Point) := sqrt (β P * η P)

theorem level_limit : Tendsto level atTop (𝓝 3) := by
  have he : Tendsto (fun n : ℕ => 3*(1 - 1/(n:ℝ))) atTop (𝓝 3) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      tendsto_one_div_atTop_nhds_zero_nat).const_mul 3
  apply he.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [level,eig,Nat.cast_sub hn,Nat.cast_one]
  field_simp
  ring

variable {I : Type} {L : Filter I} {size : I → ℕ} {p : I → Tag} {P : Point}

theorem shift (hs : Tendsto size L atTop)
    (hp : Tendsto (fun i => position (size i) (p i)) L (𝓝 P)) (j : ℤ) :
    Tendsto (fun i => (↑((p i).2+j) : ℝ)/(size i)) L (𝓝 P.2) := by
  have hx : Tendsto (fun i => ((p i).2:ℝ) / size i) L (𝓝 P.2) := (continuous_snd.tendsto P).comp hp
  have hj := (tendsto_one_div_atTop_nhds_zero_nat.comp hs).const_mul (j : ℝ)
  simpa only [Function.comp_def,Int.cast_add,add_div,← mul_div_assoc,mul_one,mul_zero,
    add_zero] using hx.add hj

theorem up_limit (hs : Tendsto size L atTop)
    (hp : Tendsto (fun i => position (size i) (p i)) L (𝓝 P)) (j : ℤ) :
    Tendsto (fun i => up (size i) (p i).1 ((p i).2+j)) L (𝓝 (β P)) := by
  have ht : Tendsto (fun i => ((p i).1:ℝ) / size i) L (𝓝 P.1) := (continuous_fst.tendsto P).comp hp
  have hx := shift hs hp j
  have hi : Tendsto (fun i => 1 / (size i : ℝ)) L (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hs
  simpa only [up,β,sub_zero] using ((((ht.add_const 1).sub hi).sub hx).mul
    (((tendsto_const_nhds (x := (2:ℝ))).sub hi).sub hx))

theorem dn_limit (hs : Tendsto size L atTop)
    (hp : Tendsto (fun i => position (size i) (p i)) L (𝓝 P)) (j : ℤ) :
    Tendsto (fun i => dn (size i) (p i).1 ((p i).2+j)) L (𝓝 (η P)) := by
  have ht : Tendsto (fun i => ((p i).1:ℝ) / size i) L (𝓝 P.1) := (continuous_fst.tendsto P).comp hp
  have hx := shift hs hp j
  exact hx.mul (((tendsto_const_nhds (x := (1:ℝ))).sub ht).add hx)

theorem diag_limit (hs : Tendsto size L atTop)
    (hp : Tendsto (fun i => position (size i) (p i)) L (𝓝 P)) (j : ℤ) :
    Tendsto (fun i => diag (size i) (p i).1 ((p i).2+j)) L (𝓝 (D P)) :=
  (up_limit hs hp j).add (dn_limit hs hp j)

theorem link_limit (hs : Tendsto size L atTop)
    (hp : Tendsto (fun i => position (size i) (p i)) L (𝓝 P)) (j : ℤ) :
    Tendsto (fun i => link (size i) (p i).1 ((p i).2+j)) L (𝓝 (-H P)) := by
  simpa only [H,link,add_assoc] using
    ((up_limit hs hp j).mul (dn_limit hs hp (j+1))).sqrt.neg

/-- The four distances which control how far the row extends on either side. -/
def withinRow (P : Point) : Prop :=
  0 ≤ P.2 ∧ P.2 ≤ 2 ∧ P.1 - 1 ≤ P.2 ∧ P.2 ≤ 1 + P.1

theorem withinRow_closed : IsClosed {P | withinRow P} := by
  simp only [withinRow,Set.ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop

theorem valid_row (hn : 0 < n) {p : Tag} (hp : valid n p) :
    withinRow (position n p) := by
  have hn' : 0 < (n : ℝ) := by positivity
  obtain ⟨ht,hx⟩ := Slice.on_line hp
  obtain ⟨a,b⟩ := (support ht.le p.2).mp hx
  have he : (0 : ℤ) ≤ p.2 ∧ p.2 ≤ 2*n ∧ (p.1:ℤ)-n ≤ p.2 ∧ p.2 ≤ n+(p.1:ℤ) := by omega
  unfold withinRow position
  dsimp only
  field_simp
  simpa only [zero_mul,mul_comm (n : ℝ) 2] using
    (show (0:ℝ) ≤ p.2 ∧ (p.2:ℝ) ≤ 2*n ∧ (p.1:ℝ)-n ≤ p.2 ∧ (p.2:ℝ) ≤ n+p.1 by
      exact_mod_cast he)

theorem strict (g : withinRow P) (hh : 0 < H P) :
    0 < P.2 ∧ P.2 < 2 ∧ P.1 - 1 < P.2 ∧ P.2 < 1 + P.1 := by
  obtain ⟨a,b,c,e⟩ := g
  have h := sqrt_pos.mp hh
  unfold β η at h
  refine ⟨a.lt_of_ne ?_,b.lt_of_ne ?_,c.lt_of_ne ?_,e.lt_of_ne ?_⟩
  · intro eq
    rw [← eq,zero_mul,mul_zero] at h
    exact h.false
  · intro eq
    rw [eq,sub_self,mul_zero,zero_mul] at h
    exact h.false
  · intro eq
    rw [show 1-P.1+P.2 = 0 by linarith,mul_zero,mul_zero] at h
    exact h.false
  · intro eq
    rw [show P.1+1-P.2 = 0 by linarith,zero_mul,zero_mul] at h
    exact h.false

theorem away [L.NeBot] (hs : Tendsto size L atTop)
    (hp : Tendsto (fun i => position (size i) (p i)) L (𝓝 P))
    (hv : ∀ᶠ i in L, valid (size i) (p i)) (hh : 0 < H P) :
    Spectral.interior L (fun i => size i + extra (size i) (p i).1)
      (fun i => (p i).2 - lo (size i) (p i).1) := by
  have hn := hs.eventually (eventually_gt_atTop 0)
  have hg : withinRow P := withinRow_closed.mem_of_tendsto hp
    ((hn.and hv).mono fun _ h => valid_row h.1 h.2)
  obtain ⟨a,b,c,e⟩ := strict hg hh
  intro j
  have hx := shift hs hp j
  have ht : Tendsto (fun i => ((p i).1:ℝ) / size i) L (𝓝 P.1) :=
    (continuous_fst.tendsto P).comp hp
  filter_upwards [hn,hv,hx.eventually_const_lt a,hx.eventually_lt_const b,
    (ht.sub_const 1).eventually_lt hx c,hx.eventually_lt (ht.const_add 1) e]
    with i hi hvi ha hb hc he
  have hn' : 0 < (size i : ℝ) := by positivity
  have hi' := (Slice.on_line hvi).1
  field_simp at ha hb hc he
  simp only [zero_mul,mul_comm (size i : ℝ) 2] at ha hb
  have r : 0 < (p i).2+j ∧ (p i).2+j < 2*(size i:ℤ) ∧
      ((p i).1:ℤ)-size i < (p i).2+j ∧ (p i).2+j < (size i:ℤ)+(p i).1 := by
    exact_mod_cast And.intro ha (And.intro hb (And.intro hc he))
  unfold lo extra
  omega

theorem adjacent [L.NeBot] (hs : Tendsto size L atTop)
    (hp : Tendsto (fun i => position (size i) (p i)) L (𝓝 P))
    (hv : ∀ᶠ i in L, valid (size i) (p i)) (hh : 0 < H P) :
    localRows L (fun i => size i + extra (size i) (p i).1)
      (fun i => evals (size i) (p i).1) (fun i => vec (size i) (p i).1)
      (fun i => (p i).2 - lo (size i) (p i).1) (D P) (H P) := by
  intro j
  refine ⟨_,_,_,diag_limit hs hp j,link_limit hs hp j,link_limit hs hp (j-1),?_⟩
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hv,away hs hp hv hh j]
    with i hi hvi hj k
  have he := row hi (Slice.on_line hvi).1.le (x := (p i).2+j) (by omega) k
  simpa only [add_sub_right_comm (p i).2 j (lo (size i) (p i).1),add_assoc,add_sub_assoc] using he

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Band
