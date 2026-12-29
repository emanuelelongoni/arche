import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
import Arche.Lessons.EntirePaths.Monodromy
import Arche.Lessons.ComplexDynamics.Koenigs

/-! From continuous lifts to analytic continuation on discs. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Germs

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.EntirePaths.Shared (Continuation)
open Arche.Lessons.ComplexDynamics.Koenigs (inverse)
open Filter Topology Metric Complex

local notation "J" => unitInterval

variable {x y a b v w : ℂ} {F G H P f g : ℂ → ℂ}
  {γ : J → ℂ} {U V : J → ℂ → ℂ}

lemma discs (hc : Continuous γ) (h : Along γ U) (hf : U 0 =ᶠ[𝓝 (γ 0)] f) :
    ∃ r, Continuation f γ U r := by
  choose r hr ha using fun s => Metric.eventually_nhds_iff_ball.mp (h.an s).eventually_analyticAt
  refine ⟨r, hr, fun s z hz => (ha s z hz).differentiableAt.differentiableWithinAt, hf,
    fun s => ?_⟩
  exact ((hc.continuousAt (x := s)).eventually (ball_mem_nhds _ (hr s))).and (h.near s)

lemma uniquePath (hc : Continuous γ) (h : Along γ U) (k : Along γ V)
    (e : U 0 =ᶠ[𝓝 (γ 0)] V 0) : U 1 =ᶠ[𝓝 (γ 1)] V 1 := by
  obtain ⟨_, h1⟩ := discs hc h e
  obtain ⟨_, h2⟩ := discs hc k .rfl
  exact Arche.Lessons.EntirePaths.Monodromy.onePath h1 h2

lemma power {n : ℕ} (hn : 0 < n) : Regular (· ^ n) := by
  intro z hz
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz' : z ≠ 0 := by rintro rfl; exact hz (zero_pow hn.ne')
  refine ⟨analyticAt_id.pow _, ?_⟩
  rw [(hasDerivAt_pow n z).deriv]
  exact mul_ne_zero hn' (pow_ne_zero _ hz')

lemma square : Regular (· ^ 2) := power (by decide)

lemma exponential : Regular exp := by
  intro z _
  exact ⟨analyticAt_cexp, by rw [(Complex.hasDerivAt_exp z).deriv]; exact exp_ne_zero z⟩

lemma sheet_unique (h : Regular P) (hn : P v ≠ 0)
    (h₁ : Sheet P F x v f) (h₂ : Sheet P G x v g) (e : F =ᶠ[𝓝 x] G) : f =ᶠ[𝓝 x] g := by
  obtain ⟨an, hd⟩ := h v hn
  obtain ⟨k, _, _, _, left, _⟩ := inverse an hd
  have tf : Tendsto f (𝓝 x) (𝓝 v) := h₁.2.1 ▸ h₁.1.continuousAt
  have tg : Tendsto g (𝓝 x) (𝓝 v) := h₂.2.1 ▸ h₂.1.continuousAt
  filter_upwards [tf.eventually left, tg.eventually left, h₁.2.2, h₂.2.2, e] with z h1 h2 e1 e2 e3
  exact h1.symm.trans ((congrArg k (e1.trans (e3.trans e2.symm))).trans h2)

lemma sheet_exists (h : Regular P) (hF : AnalyticAt ℂ F x) (e : P v = F x) (hn : F x ≠ 0) :
    ∃ f, Sheet P F x v f := by
  obtain ⟨an, hd⟩ := h v (e.symm ▸ hn)
  obtain ⟨k, ak, hk, _, _, right⟩ := inverse an hd
  rw [e] at ak hk right
  exact ⟨_, ak.comp hF, hk, hF.continuousAt.eventually right⟩

lemma liftSheets {u : J → ℂ} (h : Regular P) (hc : Continuous γ)
    (hU : Along γ U) (hu : Continuous u)
    (he : ∀ s, P (u s) = U s (γ s) ∧ U s (γ s) ≠ 0) :
    ∃ V, Along γ V ∧ ∀ s, Sheet P (U s) (γ s) (u s) (V s) := by
  have hn (s : J) : P (u s) ≠ 0 := by rw [(he s).1]; exact (he s).2
  choose V hV using fun s => sheet_exists h (hU.an s) (he s).1 (he s).2
  refine ⟨V, ⟨fun s => (hV s).1, fun s => ?_⟩, hV⟩
  obtain ⟨an, hd⟩ := h (u s) (hn s)
  obtain ⟨k, _, _, _, left, _⟩ := inverse an hd
  have hv : Tendsto (V s ∘ γ) (𝓝 s) (𝓝 (u s)) := by
    rw [← (hV s).2.1]
    exact ((hV s).1.continuousAt.comp hc.continuousAt)
  have ht := hc.continuousAt (x := s)
  filter_upwards [hU.near s, ht.eventually (hV s).1.eventually_analyticAt,
    ht.eventually (eventually_eventually_nhds.mpr (hV s).2.2),
    hu.continuousAt.eventually left, hv.eventually left] with t eq an' h' e1 e2
  have pt : V s (γ t) = u t := by
    have pe : P (V s (γ t)) = P (u t) :=
      h'.self_of_nhds.trans (eq.self_of_nhds.symm.trans (he t).1.symm)
    exact e2.symm.trans ((congrArg k pe).trans e1)
  exact sheet_unique h (hn t) (hV t) ⟨an', pt, h'⟩ eq

lemma pair_unique (h : Regular H) (hF : F x ≠ 0) (hG : G a ≠ 0)
    {p q : ℂ → ℂ} (hp : Pair F G H x a v f g) (hq : Pair F G H x a v p q) :
    f =ᶠ[𝓝 x] p ∧ g =ᶠ[𝓝 x] q := by
  have hn : a^2 ≠ 0 := by
    rw [← hp.1.2.1, show f x ^ 2 = F x from hp.1.2.2.self_of_nhds]; exact hF
  have hw : H v ≠ 0 := by
    rw [← hp.2.2.1, show H (g x) = G (f x) from hp.2.2.2.self_of_nhds, hp.1.2.1]
    exact hG
  have eq := sheet_unique square hn hp.1 hq.1 .rfl
  exact ⟨eq, sheet_unique h hw hp.2 hq.2 (eq.fun_comp G)⟩

/-- At every time the two lifts are the values of coherent holomorphic germs.
No selection of a branch on a cut plane is assumed for the initial germs. -/
lemma travel {p : Path x y} (hF : ∀ z, AnalyticAt ℂ F z) (hG : ∀ z, AnalyticAt ℂ G z)
    (h : Regular H) (m : Travel F G H p a v b w) (hf : Pair F G H x a v f g) :
    ∃ f' g', Pair F G H y b w f' g' ∧ Follows p f f' ∧ Follows p g g' := by
  obtain ⟨u, l, hu, hl⟩ := m
  have first : Along p (fun _ => F) := ⟨fun s => hF _, fun _ => Eventually.of_forall fun _ => .rfl⟩
  obtain ⟨U, hU, h₁⟩ := liftSheets square p.continuous first u.continuous hu
  have second : Along p (fun s => G ∘ U s) := ⟨fun s => (hG _).comp (hU.an s),
    fun s => (hU.near s).mono fun _ e => e.fun_comp G⟩
  obtain ⟨V, hV, h₂⟩ := liftSheets h p.continuous second l.continuous (fun s => by
    change H (l s) = G (U s (p s)) ∧ G (U s (p s)) ≠ 0
    rw [(h₁ s).2.1]; exact hl s)
  have both (s) : Pair F G H (p s) (u s) (l s) (U s) (V s) := ⟨h₁ s, h₂ s⟩
  have start : Pair F G H x a v (U 0) (V 0) := by simpa using both 0
  have e := pair_unique h (by simpa using (hu 0).2) (by simpa using (hl 0).2) start hf
  exact ⟨U 1, V 1, by simpa using both 1, ⟨U, hU, e.1, .rfl⟩, ⟨V, hV, e.2, .rfl⟩⟩

lemma travelTo {p : Path x y} {f' g' : ℂ → ℂ} (hF : ∀ z, AnalyticAt ℂ F z)
    (hG : ∀ z, AnalyticAt ℂ G z) (h : Regular H) (m : Travel F G H p a v b w)
    (hf : Pair F G H x a v f g) (hk : Pair F G H y b w f' g') :
    Follows p f f' ∧ Follows p g g' := by
  obtain ⟨_, _, h', ⟨U, hU, hu, hu'⟩, ⟨V, hV, hv, hv'⟩⟩ := travel hF hG h m hf
  obtain ⟨u, l, ha, hb⟩ := m
  obtain ⟨e, d⟩ := pair_unique h (by simpa using (ha 1).2) (by simpa using (hb 1).2) h' hk
  exact ⟨⟨U, hU, hu, hu'.trans e⟩, ⟨V, hV, hv, hv'.trans d⟩⟩

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Germs
