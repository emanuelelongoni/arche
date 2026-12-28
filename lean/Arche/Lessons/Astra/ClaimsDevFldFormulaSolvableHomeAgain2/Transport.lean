import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Branches
import Arche.Lessons.Next.N3Radicals.Layers
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Detour around a countable set without changing the simultaneous
transport of the roots of xⁿ − nx + t. We work in small discs of regular
values with fixed local inverse branches. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Transport

open Set Metric Filter Topology
open scoped unitInterval
open Shared Arche.Lessons.EntirePaths
open Arche.Lessons.Next.N3Radicals.Star

variable {E : Set ℂ} {n : ℕ} {a b d : ℂ}

/-- Transfer the path connected complement in the plane into an arbitrary
open disc, taking the inverse image of the exceptional set. -/
lemma punctured (hE : E.Countable) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball a r \ E) := by
  let e := OpenPartialHomeomorph.univBall a r
  have src (x : ℂ) : x ∈ e.source := by simp [e]
  have tar : e.target = ball a r := OpenPartialHomeomorph.univBall_target a hr
  have inj : Function.Injective e := fun _ _ he => e.injOn (src _) (src _) he
  have eq : e '' (e ⁻¹' E)ᶜ = ball a r \ E := by
    rw [← tar]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e.map_source (src _), hy⟩
    · rintro ⟨hx, h⟩
      exact ⟨e.symm x, fun he => h ((e.right_inv hx) ▸ (show e (e.symm x) ∈ E from he)),
        e.right_inv hx⟩
  rw [← eq]
  exact (Dust.roomBetweenTheDust.2.2.2 _ (hE.preimage inj)).image
    (OpenPartialHomeomorph.continuous_univBall a r)

def poly (n : ℕ) (x : ℂ) := (n : ℂ) * x - x ^ n

lemma root {x : ℂ} : (fam n a).IsRoot x ↔ poly n x = a := by
  rw [root_iff, poly]
  constructor <;> intro e <;> linear_combination -e

lemma analytic (n : ℕ) (x : ℂ) : AnalyticAt ℂ (poly n) x :=
  (analyticAt_const.mul analyticAt_id).sub (analyticAt_id.pow n)

lemma slope (n : ℕ) (x : ℂ) : deriv (poly n) x = n - n * x ^ (n - 1) := by
  have h := ((hasDerivAt_id x).const_mul (n : ℂ)).sub (hasDerivAt_pow n x)
  simpa only [mul_one] using! h.deriv

lemma regular (hn : 2 ≤ n) {t x : ℂ} (ht : t ∈ B n) (hx : (fam n t).IsRoot x) :
    deriv (poly n) x ≠ 0 := by
  intro e
  rw [slope] at e
  have der : (Polynomial.derivative (fam n t)).IsRoot x := by
    rw [Polynomial.IsRoot.def, deriv_eval]
    linear_combination -e
  obtain ⟨pow, val⟩ := (multiple_iff hn).mp ⟨hx, der⟩
  exact ((compl_B hn).mpr ⟨x, pow, val⟩) ht

lemma base_open (n : ℕ) : IsOpen (B n) := isOpen_ne_fun (by fun_prop) continuous_const

lemma bad_finite (hn : 2 ≤ n) : (B n)ᶜ.Finite :=
  finite_of_ncard_ne_zero (by rw [card_compl hn]; omega)

def Arrive (E : Set ℂ) (a : ℂ) (r : Fin n → ℂ) (b : ℂ) (v : Fin n → ℂ) : Prop :=
  ∃ p : Path a b, (∀ s, p s ∈ B n \ E) ∧ ∀ i, Moves n p (r i) (v i)

def Sheets (n : ℕ) (U : Set ℂ) (G : Fin n → Fn) : Prop :=
  ∀ x ∈ U, x ∈ B n ∧ ∀ i, ContinuousAt (G i) x ∧ (fam n x).IsRoot (G i x)

variable {r : Fin n → ℂ} {G H : Fin n → Fn} {ρ : ℝ}

lemma extend (hE : E.Countable) (hr : 0 < ρ) (sh : Sheets n (ball d ρ) G)
    {x : ℂ} (hx : x ∈ ball d ρ \ E) (arr : Arrive E a r x (fun i => G i x))
    {y : ℂ} (hy : y ∈ ball d ρ \ E) : Arrive E a r y (fun i => G i y) := by
  obtain ⟨p, hp, m⟩ := arr
  obtain ⟨q, hq⟩ := (punctured hE d hr).joinedIn _ hx _ hy
  have bq (s) : q s ∈ B n \ E := ⟨(sh _ (hq s).1).1, (hq s).2⟩
  refine ⟨p.trans q, trans_mem hp bq, fun i => moves_trans id (m i) ?_⟩
  have c : Continuous (fun t => G i (q t)) := continuous_iff_continuousAt.mpr fun t =>
    ((sh _ (hq t).1).2 i).1.comp q.continuous.continuousAt
  exact ⟨⟨_, c⟩, by simp, by simp, fun t => ((sh _ (hq t).1).2 i).2⟩

/-- At every nearby admissible point these germs can be reached with their
given labelling. The centre itself is allowed to be exceptional. -/
def Nearby (E : Set ℂ) (a : ℂ) (r : Fin n → ℂ) (b : ℂ) (G : Fin n → Fn) : Prop :=
  ∀ᶠ z in 𝓝 b, z ∉ E → Arrive E a r z (fun i => G i z)

lemma Nearby.congr (s : Nearby E a r b G) (eq : ∀ i, G i =ᶠ[𝓝 b] H i) :
    Nearby E a r b H := by
  unfold Nearby at *
  filter_upwards [s, eventually_all.mpr eq] with z h e
  rw [show (fun i => H i z) = (fun i => G i z) from (funext e).symm]
  exact h

lemma Nearby.across (hE : E.Countable) (hr : 0 < ρ) (sh : Sheets n (ball d ρ) G)
    (hx : b ∈ ball d ρ) {y : ℂ} (hy : y ∈ ball d ρ) (s : Nearby E a r b G) :
    Nearby E a r y G := by
  obtain ⟨x, hxE, hxD, h⟩ := (hE.dense_compl ℝ).inter_nhds_nonempty
    (inter_mem (isOpen_ball.mem_nhds hx) s)
  unfold Nearby
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz he
  exact extend hE hr sh ⟨hxD, hxE⟩ (h hxE) ⟨hz, he⟩

lemma inverse_sheets (hn : 2 ≤ n) {p : Path a b} (hp : ∀ t, p t ∈ B n)
    {u v : ℂ} (m : Moves n p u v) :
    ∃ F, Along p F ∧ F 0 a = u ∧ F 1 b = v ∧ ∀ t, ∀ᶠ z in 𝓝 (p t), (fam n z).IsRoot (F t z) := by
  obtain ⟨w, hw₀, hw₁, hw⟩ := m
  have ht : Along p (fun _ => id) := Along.fixed (fun _ => analyticAt_id)
  obtain ⟨F, hF, val, down⟩ := ht.lift (P := poly n) p.continuous w.continuous
    (fun t => root.mp (hw t)) (fun _ => analytic n _) (fun t => regular hn (hp t) (hw t))
  exact ⟨F, hF, by simpa [hw₀] using val 0, by simpa [hw₁] using val 1,
    fun t => (down t).mono fun _ e => root.mpr e⟩

/-- A new path avoids all the exceptional values and effects the same
specified moves at once. -/
theorem detour (hn : 2 ≤ n) (hE : E.Countable) (ha : a ∉ E) (hb : b ∉ E)
    {p : Path a b} (hp : ∀ t, p t ∈ B n) {v : Fin n → ℂ}
    (m : ∀ i, Moves n p (r i) (v i)) : Arrive E a r b v := by
  choose F hF init last inv using fun i => inverse_sheets hn hp (m i)
  let fs (t : I) := fun i => F i t
  have disks (t : I) : ∃ ρ > 0, Sheets n (ball (p t) ρ) (fs t) := by
    have h : ∀ᶠ z in 𝓝 (p t), z ∈ B n ∧
        ∀ i, ContinuousAt (fs t i) z ∧ (fam n z).IsRoot (fs t i z) :=
      ((base_open n).eventually_mem (hp t)).and (eventually_all.mpr fun i =>
        ((hF i).hol t).eventually_continuousAt.and (inv i t))
    obtain ⟨ρ, hr, sub⟩ := Metric.mem_nhds_iff.mp h
    exact ⟨ρ, hr, fun _ hz => sub hz⟩
  have beginHere : Nearby E a r (p 0) (fs 0) := by
    obtain ⟨ρ, hr, sh⟩ := disks 0
    rw [p.source] at sh ⊢
    have haD := mem_ball_self (x := a) hr
    have start : Arrive E a r a (fun i => fs 0 i a) := by
      refine ⟨.refl a, fun _ => ⟨(sh a haD).1, ha⟩, fun i => ?_⟩
      exact ⟨ContinuousMap.const I (fs 0 i a), init i, rfl, fun _ => ((sh a haD).2 i).2⟩
    unfold Nearby
    filter_upwards [ball_mem_nhds a hr] with z hz he
    exact extend hE hr sh ⟨haD, ha⟩ start ⟨hz, he⟩
  have done : Nearby E a r (p 1) (fs 1) := by
    refine Monodromy.spread (P := fun t => Nearby E a r (p t) (fs t)) (fun t => ?_) beginHere 1
    obtain ⟨ρ, hr, sh⟩ := disks t
    have ht := mem_ball_self (x := p t) hr
    have same : ∀ᶠ s in 𝓝 t, ∀ i, fs s i =ᶠ[𝓝 (p s)] fs t i :=
      eventually_all.mpr fun i => (hF i).near t
    filter_upwards [p.continuous.continuousAt.eventually (ball_mem_nhds (p t) hr), same]
      with s hs eq
    exact ⟨fun h => Nearby.across hE hr sh hs ht (h.congr eq),
      fun h => (Nearby.across hE hr sh ht hs h).congr (fun i => (eq i).symm)⟩
  rw [p.target] at done
  have reach := (show ∀ᶠ z in 𝓝 b, z ∉ E → Arrive E a r z (fun i => F i 1 z) from done).self_of_nhds hb
  rwa [show (fun i => F i 1 b) = v from funext last] at reach

open Arche.Lessons.Next.N3Radicals.Layers (zero_mem mem_base reach_zero)

/-- Relabel the roots at zero by transporting to zero from the chosen base.
Realise the permutation there by the star loops and return. Only then make
the detour, so zero itself need not be allowed for the formula. -/
theorem all_moves (hn : 2 ≤ n) (hE : E.Countable) (ha : a ∈ B n \ E)
    (inj : Function.Injective r) (roots : ∀ x, (fam n a).IsRoot x ↔ ∃ i, r i = x)
    (v : Equiv.Perm (Fin n)) : Arrive E a r a (fun i => r (v i)) := by
  have conn : IsPathConnected (B n) := by
    simpa using Dust.roomBetweenTheDust.2.2.2 _ (bad_finite hn).countable
  have zero : (0 : ℂ) ∈ B n := (mem_base hn).mp (zero_mem hn)
  obtain ⟨p, hp⟩ := conn.joinedIn a ha.1 0 zero
  have hp' (s) : p.symm s ∈ B n := hp _
  choose w hw hroot using fun i => moves_exists hn hp ((roots _).mpr ⟨i, rfl⟩)
  have winj : Function.Injective w := by
    intro i j e
    have mi := moves_symm id (hw i)
    rw [e] at mi
    exact inj (moves_unique hn hp' mi (moves_symm id (hw j)))
  have full (x) : (fam n 0).IsRoot x ↔ ∃ i, w i = x := by
    constructor
    · intro hx
      obtain ⟨y, hy, rooty⟩ := moves_exists hn hp' hx
      obtain ⟨i, rfl⟩ := (roots y).mp rooty
      have back := moves_symm id (α := p.symm) hy
      rw [Path.symm_symm] at back
      exact ⟨i, moves_unique hn hp (hw i) back⟩
    · rintro ⟨i, rfl⟩
      exact hroot i
  obtain ⟨γ, _, act⟩ := reach_zero hn winj full v
  let loop : Path (0 : ℂ) 0 := γ.map continuous_subtypeVal
  have inBase (s) : loop s ∈ B n := (mem_base hn).mp (γ s).2
  have safe := trans_mem (trans_mem hp inBase) hp'
  apply detour hn hE ha.2 ha.2 safe
  intro i
  exact moves_trans id (moves_trans id (hw i) (show Moves n loop (w i) (w (v i)) from act i))
    (moves_symm id (hw _))

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Transport
