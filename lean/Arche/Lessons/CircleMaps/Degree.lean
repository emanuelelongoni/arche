import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic
namespace Arche.Lessons.CircleMaps.Degree
open Set Filter Topology Function
noncomputable section
abbrev C := AddCircle (1:ℝ)

/-- A function with `F (x+1) = F x + d` moves by `d*m` under the translation by an integer `m`. -/
lemma shift {F : ℝ → ℝ} {d : ℤ} (hp : ∀ x, F (x+1) = F x + d) (x : ℝ) (m : ℤ) :
    F (x+m) = F x + d*m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => push_cast at *; rw [← add_assoc,hp,ih]; ring
  | pred n ih =>
    have := hp (x+((-(n:ℤ)-1:ℤ):ℝ))
    push_cast at *
    rw [show x+(-(n:ℝ)-1)+1 = x+-n by ring,ih] at this
    linarith

lemma coe_eq {x y : ℝ} : (x:C) = y ↔ ∃ m : ℤ, x = y+m := by
  rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨m,h⟩; exact ⟨m,by simp at h; linarith⟩
  · rintro ⟨m,h⟩; exact ⟨m,by simp [h]⟩

/-- The map of the circle that `F` gives. -/
lemma descend {F : ℝ → ℝ} (hF : Continuous F) {d : ℤ} (hp : ∀ x, F (x+1) = F x + d) :
    ∃ f : C → C, Continuous f ∧ ∀ x : ℝ, f x = F x := by
  have per : Periodic (fun x => (F x : C)) 1 := fun x => by
    change (F (x+1) : C) = F x
    exact coe_eq.mpr ⟨d,hp x⟩
  exact ⟨per.lift,continuous_quot_lift _ ((AddCircle.continuous_mk' 1).comp hF),
    fun x => per.lift_coe x⟩

/-- A continuous function of period one is bounded, and reaches its least value. -/
lemma least {u : ℝ → ℝ} (cu : Continuous u) (pu : Periodic u 1) : ∃ z, ∀ x, u z ≤ u x := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    cu.continuousOn
  refine ⟨z,fun x => ?_⟩
  obtain ⟨y,hy,e⟩ := pu.exists_mem_Ico₀ one_pos x
  rw [e]
  exact hz ⟨hy.1,hy.2.le⟩
lemma bounded {u : ℝ → ℝ} (cu : Continuous u) (pu : Periodic u 1) : ∃ M, 0 ≤ M ∧ ∀ x, |u x| ≤ M := by
  obtain ⟨z,hz⟩ := least cu.abs.neg (fun x => by simp [pu x])
  exact ⟨|u z|,abs_nonneg _,fun x => neg_le_neg_iff.mp (hz x)⟩

variable {F : ℝ → ℝ} {d : ℤ}
def approx (F : ℝ → ℝ) (d : ℤ) (n : ℕ) (x : ℝ) := F^[n] x / (d:ℝ)^n

lemma size (hd : 2 ≤ |d|) : 2 ≤ |(d:ℝ)| ∧ (d:ℝ) ≠ 0 := by
  have h : (2:ℝ) ≤ |(d:ℝ)| := by exact_mod_cast hd
  exact ⟨h,abs_pos.mp (by linarith)⟩

lemma approx_map (hd : 2 ≤ |d|) (n : ℕ) (x : ℝ) : approx F d n (F x) = d*approx F d (n+1) x := by
  have := (size hd).2
  unfold approx
  rw [iterate_succ_apply]
  field_simp
  ring

lemma iterate_shift (hp : ∀ x, F (x+1) = F x + d) (n : ℕ) (x : ℝ) :
    F^[n] (x+1) = F^[n] x + ((d^n:ℤ):ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,shift hp,iterate_succ_apply']; push_cast; ring

/-- Step 1: the uniform limit of `F^n / d^n`. -/
lemma limit (hd : 2 ≤ |d|) (hF : Continuous F) (hp : ∀ x, F (x+1) = F x + d) :
    ∃ h : ℝ → ℝ, (∀ x, Tendsto (fun n => approx F d n x) atTop (𝓝 (h x))) ∧ Continuous h ∧
      (∀ x, h (x+1) = h x + 1) ∧ ∀ x, h (F x) = d*h x := by
  obtain ⟨a,b⟩ := size hd
  obtain ⟨M,M0,hM⟩ := bounded (u := fun x => F x - d*x) (by fun_prop)
    (fun x => by change F (x+1) - d*(x+1) = _; rw [hp]; ring)
  have r1 : 1/|(d:ℝ)| < 1 := by rw [div_lt_one (by linarith)]; linarith
  have step (x : ℝ) (n : ℕ) :
      dist (approx F d n x) (approx F d (n+1) x) ≤ (M/|(d:ℝ)|)*(1/|(d:ℝ)|)^n := by
    have e : approx F d (n+1) x - approx F d n x = (F (F^[n] x) - d*F^[n] x)/(d:ℝ)^(n+1) := by
      unfold approx
      rw [iterate_succ_apply']
      field_simp
      ring
    rw [dist_comm,Real.dist_eq,e,abs_div,abs_pow]
    calc _ ≤ M/|(d:ℝ)|^(n+1) := by gcongr; exact hM _
      _ = _ := by rw [div_pow,one_pow,div_mul_div_comm,mul_one,pow_succ']
  choose h hh using fun x => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ r1 (step x))
  have unif : TendstoUniformly (approx F d) h atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε he
    have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) r1).const_mul
      (M/|(d:ℝ)|)).div_const (1-1/|(d:ℝ)|)
    rw [mul_zero,zero_div] at t
    filter_upwards [t.eventually (gt_mem_nhds he)] with n hn x
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto _ _ r1 (step x) (hh x) n).trans_lt hn
  refine ⟨h,hh,unif.continuous (Frequently.of_forall fun n => ?_),fun x => ?_,fun x => ?_⟩
  · exact (hF.iterate n).div_const _
  · apply tendsto_nhds_unique (hh (x+1))
    apply ((hh x).add_const 1).congr
    intro n
    unfold approx
    rw [iterate_shift hp]
    push_cast
    field_simp
  · apply tendsto_nhds_unique (hh (F x))
    apply (((hh x).comp (tendsto_add_atTop_nat 1)).const_mul (d:ℝ)).congr
    exact fun n => (approx_map hd n x).symm

lemma along {h : ℝ → ℝ} (e : ∀ x, h (F x) = d*h x) (n : ℕ) (x : ℝ) :
    h (F^[n] x) = (d:ℝ)^n*h x := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',e,ih]; ring

/-- Step 2: two solutions differ by a bounded function that is multiplied by `d`. -/
lemma unique (hd : 2 ≤ |d|) {h k : ℝ → ℝ} (ch : Continuous h) (h1 : ∀ x, h (x+1) = h x + 1)
    (h2 : ∀ x, h (F x) = d*h x) (ck : Continuous k) (k1 : ∀ x, k (x+1) = k x + 1)
    (k2 : ∀ x, k (F x) = d*k x) : k = h := by
  obtain ⟨a,b⟩ := size hd
  obtain ⟨M,_,hM⟩ := bounded (ck.sub ch) (fun x => by simp [h1,k1])
  funext x
  have bd (n : ℕ) : |k x - h x| ≤ M*(1/|(d:ℝ)|)^n := by
    have e := hM (F^[n] x)
    rw [Pi.sub_apply,along h2,along k2,← mul_sub,abs_mul,abs_pow] at e
    rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/|(d:ℝ)|) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)).const_mul M
  rw [mul_zero] at t
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' t bd))

/-- The expansion of all distances by a factor greater than one. -/
def Expands (F : ℝ → ℝ) := ∃ l : ℝ, 1 < l ∧ ∀ x y, l*|x-y| ≤ |F x - F y|

/-- Step 3: under expansion the limit is strictly increasing. -/
lemma increasing (hd : 2 ≤ |d|) (hF : Continuous F) (hp : ∀ x, F (x+1) = F x + d)
    (hE : Expands F) {h : ℝ → ℝ} (hh : ∀ x, Tendsto (fun n => approx F d n x) atTop (𝓝 (h x)))
    (h1 : ∀ x, h (x+1) = h x + 1) (h2 : ∀ x, h (F x) = d*h x) : StrictMono h := by
  obtain ⟨l,l1,hl⟩ := hE
  obtain ⟨a,b⟩ := size hd
  have inj : Injective F := fun x y e => by
    have := hl x y
    rw [e,sub_self,abs_zero] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by nlinarith [abs_nonneg (x-y)]))
  have F1 := hp 0
  have mono (n : ℕ) : Monotone (approx F d n) := by
    induction n with
    | zero => intro x y e; simpa [approx] using e
    | succ n ih =>
      intro x y e
      have X := approx_map (F := F) hd n x
      have Y := approx_map (F := F) hd n y
      rcases hF.strictMono_of_inj inj with s|s
      · have p : (0:ℝ) < d := by have := s (show (0:ℝ) < 0+1 by norm_num); linarith
        have := ih (s.monotone e)
        rw [X,Y] at this
        exact le_of_mul_le_mul_left this p
      · have p : (d:ℝ) < 0 := by have := s (show (0:ℝ) < 0+1 by norm_num); linarith
        have := ih (s.antitone e)
        rw [X,Y] at this
        exact (mul_le_mul_left_of_neg p).mp this
  have hm : Monotone h := fun x y e => le_of_tendsto_of_tendsto' (hh x) (hh y) fun n => mono n e
  refine hm.strictMono_of_injective ?_
  have key (x y : ℝ) (xy : x < y) : h x ≠ h y := by
    intro e
    have far (n : ℕ) : l^n*|x-y| ≤ |F^[n] x - F^[n] y| := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply',iterate_succ_apply',pow_succ]
        have := hl (F^[n] x) (F^[n] y)
        nlinarith
    have p : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr xy.ne)
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt l1).eventually
      (eventually_gt_atTop (1/|x-y|))).exists
    have big := ((div_lt_iff₀ p).mp hn).trans_le (far n)
    have same : h (F^[n] x) = h (F^[n] y) := by rw [along h2,along h2,e]
    rcases lt_abs.mp big with g|g
    · have := hm (show F^[n] y + 1 ≤ F^[n] x by linarith)
      rw [h1] at this; linarith
    · have := hm (show F^[n] x + 1 ≤ F^[n] y by linarith)
      rw [h1] at this; linarith
  intro x y e
  by_contra ne
  rcases lt_or_gt_of_ne ne with g|g
  exacts [key x y g e,key y x g e.symm]

lemma onto {h : ℝ → ℝ} (ch : Continuous h) (h1 : ∀ x, h (x+1) = h x + 1) : Surjective h := by
  intro y
  have h1' : ∀ x, h (x+1) = h x + ((1:ℤ):ℝ) := by simpa using h1
  have lo := shift h1' 0 ⌊y-h 0⌋
  have hi := shift h1' 0 (⌊y-h 0⌋+1)
  push_cast at lo hi
  exact mem_range_of_exists_le_of_exists_ge ch
    ⟨_,lo.trans_le (by linarith [Int.floor_le (y-h 0)])⟩
    ⟨_,(show y ≤ _ by linarith [Int.lt_floor_add_one (y-h 0)]).trans_eq hi.symm⟩

/-- Step 3: an increasing `h` with `h (x+1) = h x + 1` gives a homeomorphism of the circle. -/
lemma homeo {h : ℝ → ℝ} (ch : Continuous h) (h1 : ∀ x, h (x+1) = h x + 1) (s : StrictMono h) :
    ∃ φ : C ≃ₜ C, ∀ x : ℝ, φ x = h x := by
  have h1' : ∀ x, h (x+1) = h x + ((1:ℤ):ℝ) := by simpa using h1
  obtain ⟨g,cg,hg⟩ := descend ch h1'
  have bij : Bijective g := by
    constructor
    · intro a b e
      induction a using QuotientAddGroup.induction_on with | H x =>
      induction b using QuotientAddGroup.induction_on with | H y =>
      change g (x:C) = g (y:C) at e
      rw [hg,hg] at e
      obtain ⟨m,hm⟩ := coe_eq.mp e
      have := shift h1' y m
      rw [Int.cast_one,one_mul,← hm] at this
      exact coe_eq.mpr ⟨m,(s.injective this).symm⟩
    · intro a
      induction a using QuotientAddGroup.induction_on with | H y =>
      obtain ⟨x,hx⟩ := onto ch h1 y
      exact ⟨x,by rw [hg,hx]⟩
  exact ⟨cg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij),hg⟩

/-- Step 4: the solutions of `(d^n-1) x = 0` on the circle are the fractions `j/|d^n-1|`. -/
lemma solutions (N : ℤ) (hN : N ≠ 0) : {x : C | N • x = 0}.ncard = N.natAbs := by
  have P : 0 < N.natAbs := Int.natAbs_pos.mpr hN
  have Pr : (0:ℝ) < N.natAbs := by exact_mod_cast P
  have key (r : ℝ) : N • (r:C) = 0 ↔ ∃ k : ℤ, (k:ℝ) = N.natAbs*r := by
    rw [← AddCircle.coe_zsmul,AddCircle.coe_eq_zero_iff,zsmul_eq_mul]
    have c : ((N.natAbs:ℕ):ℝ) = |(N:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
    rw [c]
    rcases abs_choice (N:ℝ) with e|e <;> rw [e]
    · simp
    · constructor <;> rintro ⟨k,hk⟩ <;> refine ⟨-k,?_⟩ <;> simp at * <;> linarith
  suffices (Iio N.natAbs).ncard = {x : C | N • x = 0}.ncard by
    rw [← this,ncard_eq_toFinset_card']; simp
  have ico {k : ℕ} (hk : k < N.natAbs) : (k:ℝ)/N.natAbs ∈ Ico (0:ℝ) (0+1) :=
    ⟨by positivity,by rw [zero_add,div_lt_one Pr]; exact_mod_cast hk⟩
  apply ncard_congr (fun (k:ℕ) _ => (((k:ℝ)/N.natAbs : ℝ) : C))
  · intro k _
    exact (key _).mpr ⟨k,by rw [Int.cast_natCast]; field_simp⟩
  · intro i j hi hj e
    have := AddCircle.injOn_coe_Ico (1:ℝ) 0 (ico hi) (ico hj) e
    exact_mod_cast (div_left_inj₀ Pr.ne').mp this
  · intro x hx
    obtain ⟨r,⟨r0,r1⟩,rfl⟩ := AddCircle.eq_coe_Ico x
    obtain ⟨k,hk⟩ := (key r).mp hx
    have z : 0 ≤ k := by exact_mod_cast (show 0 ≤ (k:ℝ) by rw [hk]; positivity)
    have t : k < (N.natAbs:ℤ) := by
      have : (k:ℝ) < ((N.natAbs:ℤ):ℝ) := by rw [hk,Int.cast_natCast]; nlinarith
      exact_mod_cast this
    refine ⟨k.toNat,show k.toNat < _ by omega,?_⟩
    congr 1
    rw [← Int.cast_natCast (R := ℝ) k.toNat,Int.toNat_of_nonneg z,hk]
    field_simp

/-- Step 5: a continuous derivative with values outside `[-1,1]` gives expansion. -/
lemma derivative (hp : ∀ x, F (x+1) = F x + d) {F' : ℝ → ℝ} (cF : Continuous F')
    (hD : ∀ x, HasDerivAt F (F' x) x) (big : ∀ x, 1 < |F' x|) : Expands F := by
  have per : Periodic F' 1 := fun x => by
    have a := (hD (x+1)).comp_add_const x 1
    have b := (hD x).add_const (d:ℝ)
    rw [← funext hp] at b
    exact a.unique b
  obtain ⟨z,hz⟩ := least cF.abs (fun x => by simp [per x])
  have main (x y : ℝ) (xy : x < y) : |F' z| * |x-y| ≤ |F x - F y| := by
    obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope F F' xy
      (fun t _ => (hD t).continuousAt.continuousWithinAt) (fun t _ => hD t)
    rw [eq_div_iff (sub_pos.mpr xy).ne'] at hc
    rw [abs_sub_comm (F x),← hc,abs_mul,abs_sub_comm x]
    exact mul_le_mul_of_nonneg_right (hz c) (abs_nonneg _)
  refine ⟨|F' z|,big z,fun x y => ?_⟩
  rcases lt_trichotomy x y with g|rfl|g
  · exact main x y g
  · simp
  · rw [abs_sub_comm x,abs_sub_comm (F x)]; exact main y x g

/-- top.circle-maps.degree.proof. The map `f` of the circle that `F` gives, the function `h` as
the limit of `F^n / d^n` and its uniqueness, the factor map, the conjugacy to `x ↦ d x` (and to
`z ↦ z^d` on the unit circle), the number of fixed points, and the criterion by the derivative. -/
theorem degree (d : ℤ) (hd : 2 ≤ |d|) (F : ℝ → ℝ) (hF : Continuous F)
    (hp : ∀ x, F (x+1) = F x + d) :
    ∃ f : C → C, Continuous f ∧ (∀ x : ℝ, f x = F x) ∧
    (∃ h : ℝ → ℝ,
      (Continuous h ∧ (∀ x, h (x+1) = h x + 1) ∧ ∀ x, h (F x) = d*h x) ∧
      (∀ k : ℝ → ℝ, Continuous k → (∀ x, k (x+1) = k x + 1) → (∀ x, k (F x) = d*k x) → k = h) ∧
      (∀ x, Tendsto (fun n : ℕ => F^[n] x / (d:ℝ)^n) atTop (𝓝 (h x))) ∧
      (∃ φ : C → C, Continuous φ ∧ Surjective φ ∧ (∀ x : ℝ, φ x = h x) ∧
        ∀ x, φ (f x) = d • φ x) ∧
      (Expands F → StrictMono h ∧
        (∃ φ : C ≃ₜ C, (∀ x : ℝ, φ x = h x) ∧ ∀ x, φ (f x) = d • φ x) ∧
        (∃ ψ : C ≃ₜ Circle, ∀ x, ψ (f x) = ψ x ^ d))) ∧
    (Expands F → ∀ n : ℕ, 1 ≤ n → ({x | f^[n] x = x}.ncard : ℤ) = |d^n-1|) ∧
    ((∃ F' : ℝ → ℝ, Continuous F' ∧ (∀ x, HasDerivAt F (F' x) x) ∧ ∀ x, 1 < |F' x|) →
      Expands F) := by
  obtain ⟨f,cf,hf⟩ := descend hF hp
  obtain ⟨h,lim,ch,h1,h2⟩ := limit hd hF hp
  have semi {φ : C → C} (e : ∀ x : ℝ, φ x = h x) (x : C) : φ (f x) = d • φ x := by
    induction x using QuotientAddGroup.induction_on with | H x =>
    rw [hf,e,e,h2,← AddCircle.coe_zsmul,zsmul_eq_mul]
  have conj (hE : Expands F) : ∃ φ : C ≃ₜ C, (∀ x : ℝ, φ x = h x) ∧ ∀ x, φ (f x) = d • φ x := by
    obtain ⟨φ,e⟩ := homeo ch h1 (increasing hd hF hp hE lim h1 h2)
    exact ⟨φ,e,semi e⟩
  refine ⟨f,cf,hf,⟨h,⟨ch,h1,h2⟩,fun k ck k1 k2 => unique hd ch h1 h2 ck k1 k2,lim,?_,
    fun hE => ⟨increasing hd hF hp hE lim h1 h2,conj hE,?_⟩⟩,?_,?_⟩
  · have h1' : ∀ x, h (x+1) = h x + ((1:ℤ):ℝ) := by simpa using h1
    obtain ⟨φ,cφ,e⟩ := descend ch h1'
    refine ⟨φ,cφ,fun a => ?_,e,semi e⟩
    induction a using QuotientAddGroup.induction_on with | H y =>
    obtain ⟨x,hx⟩ := onto ch h1 y
    exact ⟨x,by rw [e,hx]⟩
  · obtain ⟨φ,_,e⟩ := conj hE
    refine ⟨φ.trans (AddCircle.homeomorphCircle one_ne_zero),fun x => ?_⟩
    simp only [Homeomorph.trans_apply,AddCircle.homeomorphCircle_apply,e]
    exact AddCircle.toCircle_zsmul _ _
  · intro hE n hn
    obtain ⟨φ,_,e⟩ := conj hE
    have it (x : C) : φ (f^[n] x) = d^n • φ x := by
      clear hn
      induction n with
      | zero => simp
      | succ n ih => rw [iterate_succ_apply',e,ih,smul_smul,pow_succ']
    have nz : d^n-1 ≠ 0 := by
      intro z
      have a : |d|^n = 1 := by rw [← abs_pow,sub_eq_zero.mp z,abs_one]
      exact (one_lt_pow₀ (show 1 < |d| by omega) (by omega : n ≠ 0)).ne' a
    have im : φ '' {x | f^[n] x = x} = {x : C | (d^n-1) • x = 0} := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        change (d^n-1) • φ x = 0
        rw [sub_smul,← it,hx,one_smul,sub_self]
      · intro hy
        change (d^n-1) • y = 0 at hy
        refine ⟨φ.symm y,φ.injective ?_,φ.apply_symm_apply y⟩
        rw [it,φ.apply_symm_apply]
        rwa [sub_smul,one_smul,sub_eq_zero] at hy
    rw [← ncard_image_of_injective _ φ.injective,im,solutions _ nz,Int.natCast_natAbs]
  · rintro ⟨F',cF,hD,big⟩
    exact derivative hp cF hD big
end
end Arche.Lessons.CircleMaps.Degree
