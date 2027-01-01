import Arche.Lessons.Elliptic.Pendulum
import Arche.Lessons.Astra.PhysForce1.Shared

open Real Set Filter Arche.Lessons.Elliptic Arche.Lessons.Astra
open scoped Topology
noncomputable section
namespace Arche.Lessons.Next.KeysOnAString.Constants

/-- `y'' = -g` at every time `t ≥ 0` (one-sided derivatives at `0`), with `y 0 = h` and
`y' 0 = 0`; `v` is the derivative of `y`. Nothing is asked of `y` before time `0`. -/
def Fall (g h : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ t ∈ Ici (0:ℝ), HasDerivWithinAt y (v t) (Ici 0) t) ∧
    (∀ t ∈ Ici (0:ℝ), HasDerivWithinAt v (-g) (Ici 0) t) ∧ y 0 = h ∧ v 0 = 0

/-- `θ'' = -(g/l) sin θ` on the whole real line, with `θ 0 = α` and `θ' 0 = 0`;
`v` is the derivative of `θ`. -/
def Swing (g l α : ℝ) (θ : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ t, HasDerivAt θ (v t) t) ∧
    (∀ t, HasDerivAt v (-(g/l) * sin (θ t)) t) ∧ θ 0 = α ∧ v 0 = 0

lemma fall {g h : ℝ} (hg : 0 < g) (hh : 0 < h) {y : ℝ → ℝ} (H : Fall g h y) :
    IsLeast {t : ℝ | 0 < t ∧ y t = 0} (√2 * √(h/g)) := by
  obtain ⟨v,dy,dv,y0,v0⟩ := H
  have speed (t) (ht : t ∈ Ici (0:ℝ)) : v t = -g*t := by
    have e := PhysForce1.Energy.constant (f := fun s => v s + g*s) (convex_Ici 0)
      (fun s hs => ((dv s hs).add
        (((hasDerivAt_id' s).const_mul g).hasDerivWithinAt)).congr_deriv (by ring))
      ht (self_mem_Ici (a := (0:ℝ)))
    simp only [v0] at e
    linarith
  have place (t) (ht : t ∈ Ici (0:ℝ)) : y t = h - g/2*t^2 := by
    have e := PhysForce1.Energy.constant (f := fun s => y s + g/2*s^2) (convex_Ici 0)
      (fun s hs => ((dy s hs).add
        ((((hasDerivAt_id' s).pow 2).const_mul (g/2)).hasDerivWithinAt)).congr_deriv
          (by rw [speed s hs]; simp; ring))
      ht (self_mem_Ici (a := (0:ℝ)))
    simp only [y0] at e
    linarith
  have pos : 0 < √2 * √(h/g) := by positivity
  have sq : g/2*(√2 * √(h/g))^2 = h := by
    rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt (by positivity)]
    field_simp
  refine ⟨⟨pos,by rw [place _ pos.le,sq,sub_self]⟩,?_⟩
  rintro t ⟨ht,zero⟩
  rw [place t ht.le] at zero
  refine le_of_sq_le_sq ?_ ht.le
  have : g/2*(√2 * √(h/g))^2 = g/2*t^2 := by linarith
  exact (mul_left_cancel₀ (by positivity) this).le

lemma exists_unique {g l : ℝ} (hg : 0 < g) (hl : 0 < l) (α : ℝ) :
    ∃! θ : ℝ → ℝ, Swing g l α θ := by
  let V (t : ℝ) := -(g/l)*cos t
  have cd : ContDiff ℝ 2 V := by unfold V; fun_prop
  have d (t) : deriv V t = (g/l)*sin t := by
    have : HasDerivAt V ((g/l)*sin t) t := by
      simpa [V] using (hasDerivAt_cos t).const_mul (-(g/l))
    exact this.deriv
  have bound : ∃ M, ∀ x, -M ≤ V x := by
    refine ⟨g/l, fun x => ?_⟩
    unfold V
    nlinarith [mul_le_mul_of_nonneg_left (cos_le_one x) (div_pos hg hl).le]
  obtain ⟨p,v,path,p0,v0⟩ := PhysForce1.Shared.global zero_lt_one cd bound α 0
  refine ⟨p,⟨v,path.dx,fun t => by simpa [d] using path.dv t,p0,v0⟩,?_⟩
  rintro q ⟨u,dq,du,q0,u0⟩
  have other : PhysForce1.Shared.Path 1 V q u := ⟨dq,fun t => by simpa [d] using du t⟩
  exact (other.unique cd path (q0.trans p0.symm) (u0.trans v0.symm)).1

/-- The common limit of the arithmetic and geometric means of `1` and `cos (α/2)`. -/
def M (α : ℝ) : ℝ := limUnder atTop fun n => (Agm.means 1 (cos (α/2)) n).1

lemma cos_half {α : ℝ} (h : α ∈ Ioo 0 π) : 0 < cos (α/2) ∧ cos (α/2) < 1 := by
  refine ⟨cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos],by linarith [h.2]⟩,?_⟩
  simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (show α/2 ≤ π by linarith [h.2,pi_pos]) (show 0 < α/2 by linarith [h.1])

lemma M_spec {α : ℝ} (h : α ∈ Ioo 0 π) :
    0 < M α ∧ Tendsto (fun n => (Agm.means 1 (cos (α/2)) n).1) atTop (𝓝 (M α)) ∧
      √(cos (α/2)) ≤ M α ∧ M α < 1 := by
  obtain ⟨b,b1⟩ := cos_half h
  obtain ⟨m,hm,a,_,e⟩ := Agm.convergence zero_lt_one b
  have eq : M α = m := a.limUnder_eq
  have e0 : √(1*cos (α/2)) ≤ m ∧ m ≤ (1+cos (α/2))/2 := e 0
  rw [one_mul] at e0
  rw [eq]
  exact ⟨hm,a,e0.1,by linarith [e0.2]⟩

lemma least {g l α : ℝ} (hg : 0 < g) (hl : 0 < l) (h : α ∈ Ioo 0 π) {θ : ℝ → ℝ}
    (H : Swing g l α θ) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic θ T} (2*π/M α * √(l/g)) := by
  obtain ⟨v,dp,dv,p0,v0⟩ := H
  obtain ⟨m,_,a,_,_,r⟩ := Pendulum.period (w := √(g/l)) h.1 h.2 (by positivity) dp
    (by simpa [sq_sqrt (div_pos hg hl).le] using dv) p0 v0
  rw [tendsto_nhds_unique a (M_spec h).2.1] at r
  rw [show √(l/g) = (√(g/l))⁻¹ by rw [← sqrt_inv, inv_div],
    show 2*π/M α*(√(g/l))⁻¹ = 2*π/(√(g/l)*M α) by
      rw [← div_eq_mul_inv,div_div,mul_comm (M α)]]
  exact r

lemma M_tendsto : Tendsto M (𝓝[>] 0) (𝓝 1) := by
  have c : Tendsto (fun α : ℝ => √(cos (α/2))) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun α : ℝ => √(cos (α/2)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have near : ∀ᶠ α in 𝓝[>] (0:ℝ), α ∈ Ioo 0 π := Ioo_mem_nhdsGT pi_pos
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' c tendsto_const_nhds
    (near.mono fun α h => (M_spec h).2.2.1) (near.mono fun α h => (M_spec h).2.2.2.le)

lemma thirty : 1/1.02 < M (π/6) := by
  have hs := (M_spec (α := π/6) ⟨by positivity,by linarith [pi_pos]⟩).2.2.1
  rw [show π/6/2 = π/12 by ring] at hs
  have pos := cos_pos_of_mem_Ioo (x := π/12) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have lo : 1.732 ≤ √3 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have e := cos_two_mul (π/12)
  rw [show 2*(π/12) = π/6 by ring,cos_pi_div_six] at e
  have c : 0.965 < cos (π/12) := by nlinarith
  exact ((lt_sqrt (by norm_num)).mpr (by norm_num at c ⊢; linarith)).trans_le hs

/-- Claim m8 of the reading `dev.phys.observers.one-constant.keys-on-a-string`, whole.
(a) A body released from rest at height `h` first reaches `0` at time `√2 √(h/g)`.
(b) One function `C`, chosen before `g` and `l`, gives for every amplitude `α` strictly
between `0` and `π` the least positive period `C α √(l/g)` of the unique pendulum motion
released from rest at `α`; `C` exceeds `2π`, tends to `2π` at `0`, and satisfies the two
stated numerical bounds. -/
theorem certificate :
    (∀ g h : ℝ, 0 < g → 0 < h → ∀ y : ℝ → ℝ, Fall g h y →
      IsLeast {t : ℝ | 0 < t ∧ y t = 0} (√2 * √(h/g))) ∧
    ∃ C : ℝ → ℝ,
      (∀ g l : ℝ, 0 < g → 0 < l → ∀ α ∈ Ioo 0 π,
        (∃! θ : ℝ → ℝ, Swing g l α θ) ∧
        ∀ θ : ℝ → ℝ, Swing g l α θ →
          IsLeast {T : ℝ | 0 < T ∧ Function.Periodic θ T} (C α * √(l/g))) ∧
      (∀ α ∈ Ioo 0 π, 2*π < C α) ∧
      Tendsto C (𝓝[>] 0) (𝓝 (2*π)) ∧
      C (π/6) < 1.02 * (2*π) ∧
      1.179 * (2*π) < C (π/2) ∧ C (π/2) < 1.181 * (2*π) := by
  refine ⟨fun g h hg hh y H => fall hg hh H,fun α => 2*π/M α,
    fun g l hg hl α h => ⟨exists_unique hg hl α,fun θ H => least hg hl h H⟩,?_,?_,?_,?_⟩
  · intro α h
    obtain ⟨m,_,_,u⟩ := M_spec h
    exact (lt_div_iff₀ m).mpr (by nlinarith [pi_pos])
  · have t := (tendsto_const_nhds (x := 2*π)).div M_tendsto one_ne_zero
    rwa [div_one] at t
  · have m := (M_spec (α := π/6) ⟨by positivity,by linarith [pi_pos]⟩).1
    have b := thirty
    rw [div_lt_iff₀ (by norm_num)] at b
    exact (div_lt_iff₀ m).mpr (by nlinarith [pi_pos])
  · obtain ⟨m,a,_,_,lo,hi⟩ := Pendulum.numerical
    have eq : M (π/2) = m := a.limUnder_eq
    change 1.179*(2*π) < 2*π/M (π/2) ∧ 2*π/M (π/2) < 1.181*(2*π)
    rw [eq,show 2*π/m = 1/m*(2*π) by ring]
    constructor <;> nlinarith [pi_pos]

end Arche.Lessons.Next.KeysOnAString.Constants
