import Mathlib
import Arche.Lessons.Elliptic.CountValues

/-!
Part (d) of `ana.elliptic.liouville`: the sum of the zeros minus the sum of the poles is in the
lattice. The function `z f'(z)/f(z)` is integrated around the parallelogram, and opposite sides are
taken together.
-/

open Filter Set Topology Complex MeasureTheory
noncomputable section
namespace Arche.Lessons.Elliptic.ZeroPoleSum
open ParallelogramResidue GoodCorner LocalResidue ResidueSum CountValues

variable {L : PeriodPair} {f g : ℂ → ℂ} {a u v z w : ℂ}

/-- Along two opposite sides the values of `g` agree, and the factors `z` and `z + v` differ
by `v`. -/
lemma pair (hc : ∀ t ∈ Icc (0:ℝ) 1, ContinuousAt g (a + t*u))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, g (a + v + t*u) = g (a + t*u)) :
    side (fun z => z * g z) a u - side (fun z => z * g z) (a+v) u = -v * side g a u := by
  have h : side (fun z => z * g z) (a+v) u =
      ∫ t : ℝ in (0)..1, (a + t*u + v) * g (a + t*u) * u := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hp t ht]
    ring
  have c : ContinuousOn (fun t : ℝ => g (a + t*u)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => ((hc t ht).comp (f := fun t : ℝ => a + t*u)
      (by fun_prop : Continuous fun t : ℝ => a + t*u).continuousAt).continuousWithinAt
  rw [h, side, side, ← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  · exact (((Continuous.continuousOn (by fun_prop)).mul c).mul
      continuousOn_const).intervalIntegrable
  · exact (((Continuous.continuousOn (by fun_prop)).mul c).mul
      continuousOn_const).intervalIntegrable

/-- If `l` is a continuous logarithm along a closed path `p` without `0`, then the integral of
`p'/p` is `l(1) - l(0)`, a multiple of `2πi`. Here `l` is the integral up to `t`. -/
lemma logIncrement (p : ℝ → ℂ) (U : Set ℝ) (ho : IsOpen U)
    (hu : Set.uIcc (0 : ℝ) 1 ⊆ U) (hp : ∀ t ∈ U, DifferentiableAt ℝ p t)
    (hc : ∀ t ∈ U, ContinuousAt (deriv p) t) (hn : ∀ t ∈ U, p t ≠ 0)
    (loop : p 1 = p 0) :
    ∃ n : ℤ, (∫ t : ℝ in (0)..1, deriv p t / p t) = n * (2 * Real.pi * I) := by
  let g := fun t => deriv p t / p t
  let F := fun t => ∫ x in (0)..t, g x
  have cg : ∀ t ∈ U, ContinuousAt g t :=
    fun t ht => (hc t ht).div (hp t ht).continuousAt (hn t ht)
  have dF (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt F (g t) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_
      (ContinuousAt.stronglyMeasurableAtFilter ho cg t (hu ht)) (cg t (hu ht))
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact (cg x (hu (Set.uIcc_subset_uIcc_left ht hx))).continuousWithinAt
  have flat (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun x => exp (F x) / p x) ((fun _ : ℝ => (0 : ℂ)) t) t := by
    have h := hn t (hu ht)
    convert (dF t ht).cexp.div (hp t (hu ht)).hasDerivAt h using 1
    dsimp [g]
    field_simp
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt flat
    (intervalIntegrable_const (μ := volume))
  have h0 := hn 0 (hu Set.left_mem_uIcc)
  have e : exp (F 1) / p 0 = 1 / p 0 := by
    simpa [loop, show F 0 = 0 by simp [F], sub_eq_zero] using eq.symm
  exact exp_eq_one_iff.mp ((div_left_inj₀ h0).mp e)

/-- So the integral of `f'/f` along a side between equivalent points is a multiple of `2πi`. -/
lemma side_turns (hs : ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ f (a + t*u) ∧ f (a + t*u) ≠ 0)
    (loop : f (a+u) = f a) :
    ∃ n : ℤ, side (fun z => deriv f z / f z) a u = n * (2*Real.pi*I) := by
  let q : ℝ → ℂ := fun t => a + t*u
  have cq : Continuous q := by fun_prop
  have dq (t : ℝ) : HasDerivAt q u t := by
    simpa [q] using ((hasDerivAt_id t).ofReal_comp.mul_const u).const_add a
  let V : Set ℂ := {z | AnalyticAt ℂ f z ∧ f z ≠ 0}
  have oV : IsOpen V := isOpen_iff_mem_nhds.mpr fun z hz =>
    hz.1.eventually_analyticAt.and (hz.1.continuousAt.eventually_ne hz.2)
  have D (t : ℝ) (ht : t ∈ q ⁻¹' V) : HasDerivAt (fun t => f (q t)) (deriv f (q t) * u) t :=
    ((ht.1.differentiableAt.hasDerivAt).scomp t (dq t)).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  have oW : IsOpen (q ⁻¹' V) := oV.preimage cq
  obtain ⟨n, hn⟩ := logIncrement (fun t => f (q t)) (q ⁻¹' V) oW
    (by rw [uIcc_of_le zero_le_one]; exact hs) (fun t ht => (D t ht).differentiableAt)
    (fun t ht => by
      have e : (fun t => deriv f (q t) * u) =ᶠ[𝓝 t] deriv fun t => f (q t) := by
        filter_upwards [oW.mem_nhds ht] with s hs
        exact (D s hs).deriv.symm
      refine ContinuousAt.congr ?_ e
      exact (ht.1.deriv.continuousAt.comp (f := q) cq.continuousAt).mul continuousAt_const)
    (fun t ht => ht.2) (by simpa [q] using loop)
  refine ⟨n, ?_⟩
  rw [← hn]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [(D t (hs t ht)).deriv, q]
  ring

/-- The number `∑ z · ord_z f` over the points of `P_a`: zeros minus poles, with their orders. -/
def weight (L : PeriodPair) (f : ℂ → ℂ) (a : ℂ) : ℂ :=
  ∑ᶠ z ∈ cell L a, z * ((meromorphicOrderAt f z).untop₀ : ℂ)

lemma zeroPole_sparse (h : IsElliptic L f) (nc : ¬ ∃ k, ∀ z, f z = k) :
    Sparse {z | ¬ (AnalyticAt ℂ f z ∧ f z ≠ 0)} :=
  order_sparse h.mer fun z => by simpa using order_ne_top h nc 0 z

lemma weight_finite (h : IsElliptic L f) (nc : ¬ ∃ k, ∀ z, f z = k) (a : ℂ) :
    (cell L a ∩ Function.support fun z => (meromorphicOrderAt f z).untop₀).Finite :=
  (cell_finite (zeroPole_sparse h nc) L a).subset fun _ hz => ⟨order_support hz.2, hz.1⟩

/-- Step 4 for one corner: no zeros and poles are on the border. -/
lemma weight_corner (h : IsElliptic L f) (nc : ¬ ∃ k, ∀ z, f z = k) (o : 0 < (L.ω₂/L.ω₁).im)
    (b : ∀ z ∈ border a L.ω₁ L.ω₂, z ∉ {z | ¬ (AnalyticAt ℂ f z ∧ f z ≠ 0)}) :
    weight L f a ∈ L.lattice := by
  have nt (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := by simpa using order_ne_top h nc 0 z
  have on (z : ℂ) (hz : z ∈ border a L.ω₁ L.ω₂) : AnalyticAt ℂ f z ∧ f z ≠ 0 :=
    not_not.mp (b z hz)
  let g := fun z => deriv f z / f z
  have ag (z : ℂ) (hz : z ∈ border a L.ω₁ L.ω₂) : AnalyticAt ℂ g z :=
    (on z hz).1.deriv.div (on z hz).1 (on z hz).2
  have G : Germ L g := logGerm h.germ
  -- the residues of `z f'(z)/f(z)`
  have I1 := integral_cell (g := fun z => z * g z) o
    (fun z => analyticAt_id.meromorphicAt.mul (G.mer z))
    fun z hz k => k (analyticAt_id.mul (ag z hz))
  have R (z : ℂ) : res (fun z => z * g z) z = z * ((meromorphicOrderAt f z).untop₀ : ℂ) :=
    res_weighted (h.mer z) (WithTop.coe_untop₀_of_ne_top (nt z)).symm
  simp only [R] at I1
  -- opposite sides together
  have p1 := pair (g := g) (a := a) (u := L.ω₁) (v := L.ω₂)
    (fun t ht => (ag _ (sides ht).1).continuousAt) fun t ht => by
      have h1 := (sides (a := a) (u := L.ω₁) (v := L.ω₂) ht).1
      have h3 := (sides (a := a) (u := L.ω₁) (v := L.ω₂) ht).2.2.1
      rw [add_right_comm] at h3 ⊢
      exact G.value L.ω₂_mem_lattice (ag _ h1) (ag _ h3)
  have p2 := pair (g := g) (a := a) (u := L.ω₂) (v := L.ω₁)
    (fun t ht => (ag _ (sides ht).2.2.2).continuousAt) fun t ht => by
      have h4 := (sides (a := a) (u := L.ω₁) (v := L.ω₂) ht).2.2.2
      have h2 := (sides (a := a) (u := L.ω₁) (v := L.ω₂) ht).2.1
      rw [add_right_comm] at h2 ⊢
      exact G.value L.ω₁_mem_lattice (ag _ h4) (ag _ h2)
  -- the logarithm along the two sides
  have base := (sides (a := a) (u := L.ω₁) (v := L.ω₂) (t := 0) (by simp)).1
  rw [ofReal_zero, zero_mul, add_zero] at base
  obtain ⟨m, hm⟩ := side_turns (f := f) (a := a) (u := L.ω₁) (fun t ht => on _ (sides ht).1)
    (h.periodic a (on a base).1 _ L.ω₁_mem_lattice)
  obtain ⟨n, hn⟩ := side_turns (f := f) (a := a) (u := L.ω₂) (fun t ht => on _ (sides ht).2.2.2)
    (h.periodic a (on a base).1 _ L.ω₂_mem_lattice)
  have total : 2*Real.pi*I * weight L f a = 2*Real.pi*I * (n * L.ω₁ + (-m : ℤ) * L.ω₂) := by
    unfold weight
    rw [← I1, boundary]
    change side g a L.ω₁ = _ at hm
    change side g a L.ω₂ = _ at hn
    rw [hm] at p1
    rw [hn] at p2
    push_cast
    linear_combination p1 - p2
  rw [mul_left_cancel₀ Complex.two_pi_I_ne_zero total]
  exact PeriodPair.mem_lattice.mpr ⟨n, -m, rfl⟩

/-- If `P_a` is replaced by `P_a'`, zeros and poles are exchanged for equivalent points, and the
number changes by an element of the lattice. -/
lemma weight_exchange (h : IsElliptic L f) (nc : ¬ ∃ k, ∀ z, f z = k) (a a' : ℂ) :
    weight L f a - weight L f a' ∈ L.lattice := by
  let N := fun z => (meromorphicOrderAt f z).untop₀
  have pN (z : ℂ) : N (rep L a' z) = N z := by
    have := h.germ.order (rep_sub (L := L) (a := a') z) z
    rw [add_sub_cancel] at this
    simp only [N, this]
  have e : weight L f a' = ∑ᶠ z ∈ cell L a, rep L a' z * (N z : ℂ) := by
    symm
    exact finsum_mem_eq_of_bijOn (rep L a') (exchange a a') fun z _ => by rw [← pN z]
  have fin := weight_finite h nc a
  have T (φ : ℂ → ℂ) : ∑ᶠ z ∈ cell L a, φ z * (N z : ℂ) = ∑ z ∈ fin.toFinset, φ z * (N z : ℂ) := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext z
    simp only [mem_inter_iff, fin.coe_toFinset, Function.mem_support]
    refine ⟨fun k => ⟨⟨k.1, fun n => k.2 ?_⟩, k.2⟩, fun k => ⟨k.1.1, k.2⟩⟩
    simp only [N, n, Int.cast_zero, mul_zero]
  rw [e, weight, T (fun z => z), T (rep L a'), ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun z _ => ?_
  have := L.lattice.smul_mem (-N z) (rep_sub (L := L) (a := a') z)
  rw [zsmul_eq_mul] at this
  convert this using 1
  push_cast
  ring

/-- Step 4 for every corner and both orders of the periods. -/
lemma weight_mem (h : IsElliptic L f) (nc : ¬ ∃ k, ∀ z, f z = k) (a : ℂ) :
    weight L f a ∈ L.lattice := by
  have oriented (L : PeriodPair) (h : IsElliptic L f) (o : 0 < (L.ω₂/L.ω₁).im) :
      weight L f a ∈ L.lattice := by
    obtain ⟨a', b⟩ := corner (zeroPole_sparse h nc).countable L
    simpa using add_mem (weight_exchange h nc a a') (weight_corner h nc o b)
  rcases orient L with o | o
  · exact oriented L h o
  · have := oriented (swap L) ⟨h.holo, by rw [swap_lattice]; exact h.periodic⟩ o
    rwa [weight, swap_cell, swap_lattice] at this

/-! ### Lists -/

/-- `A` lists the points of `S`, each point `z` as often as its order `m z` says. -/
def Lists (S : Set ℂ) (m : ℂ → ℕ) (A : Multiset ℂ) : Prop :=
  (∀ z ∈ A, z ∈ S) ∧ ∀ z ∈ S, A.count z = m z

lemma exists_list {S : Set ℂ} (fin : S.Finite) (m : ℂ → ℕ) : ∃ A, Lists S m A := by
  classical
  refine ⟨∑ z ∈ fin.toFinset, Multiset.replicate (m z) z, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw, k⟩ := Multiset.mem_sum.mp hz
    rw [Multiset.eq_of_mem_replicate k]
    exact fin.mem_toFinset.mp hw
  · rw [Multiset.count_sum']
    simp only [Multiset.count_replicate]
    rw [Finset.sum_ite_eq', ite_eq_left (fin.mem_toFinset.mpr hz)]

lemma Lists.total {S : Set ℂ} {m : ℂ → ℕ} {A : Multiset ℂ} (h : Lists S m A) (fin : S.Finite) :
    A.card = ∑ᶠ z ∈ S, m z ∧ A.sum = ∑ᶠ z ∈ S, z * (m z : ℂ) := by
  classical
  have sub : A.toFinset ⊆ fin.toFinset := fun z hz =>
    fin.mem_toFinset.mpr (h.1 z (Multiset.mem_toFinset.mp hz))
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, finsum_mem_eq_finite_toFinset_sum _ fin]
  constructor
  · rw [← Multiset.sum_count_eq_card fun z hz => sub (Multiset.mem_toFinset.mpr hz)]
    exact Finset.sum_congr rfl fun z hz => h.2 z (fin.mem_toFinset.mp hz)
  · rw [Finset.sum_multiset_count_of_subset A _ sub]
    exact Finset.sum_congr rfl fun z hz => by
      rw [h.2 z (fin.mem_toFinset.mp hz), nsmul_eq_mul, mul_comm]

/-- `ana.elliptic.liouville` (d). `A` lists the zeros and `B` the poles in `P_a`, repeated according
to their orders. Both have as many members as the order of `f` says, and the difference of the sums
is in the lattice. -/
theorem difference (h : IsElliptic L f) (nc : ¬ ∃ k, ∀ z, f z = k) (a : ℂ) {A B : Multiset ℂ}
    (hA : Lists (values L f 0 a) (analyticOrderNatAt f) A)
    (hB : Lists (poles L f a) (poleOrder f) B) :
    A.card = order L f a ∧ B.card = order L f a ∧ A.sum - B.sum ∈ L.lattice := by
  obtain ⟨finA, -, cA⟩ := count h nc 0 a
  simp only [sub_zero] at cA
  have finB := poles_finite (L := L) h.mer a
  obtain ⟨cardA, sumA⟩ := hA.total finA
  obtain ⟨cardB, sumB⟩ := hB.total finB
  refine ⟨cardA.trans cA, cardB, ?_⟩
  have Z (z : ℂ) := zeroOrder_value h nc 0 z
  simp only [sub_zero] at Z
  have eA : A.sum = ∑ᶠ z ∈ cell L a, z * (zeroOrder f z : ℂ) := by
    rw [sumA, finsum_mem_congr rfl fun z (hz : z ∈ values L f 0 a) => by
      rw [← ((Z z).2 hz.2.1).1]]
    refine finsum_mem_inter_support_eq _ _ _ ?_
    ext z
    simp only [values, mem_inter_iff, mem_ofPred_eq, Function.mem_support, and_assoc]
    refine and_congr_right fun _ => ⟨fun k => k.2.2, fun k => ?_⟩
    obtain ⟨h1, h2⟩ := (Z z).1.mp fun e => k (by rw [e]; simp)
    exact ⟨h1, h2, k⟩
  have eB : B.sum = ∑ᶠ z ∈ cell L a, z * (poleOrder f z : ℂ) := by
    rw [sumB]
    refine finsum_mem_inter_support_eq _ _ _ ?_
    ext z
    simp only [poles, mem_inter_iff, mem_ofPred_eq, Function.mem_support, and_assoc]
    refine and_congr_right fun _ => ⟨fun k => k.2, fun k => ⟨?_, k⟩⟩
    exact poleOrder_pos.mp (Nat.pos_of_ne_zero fun e => k (by rw [e]; simp))
  have := weight_mem h nc a
  convert this using 1
  rw [sub_eq_iff_eq_add, eA, eB, weight, ← finsum_mem_add_distrib'
    ((weight_finite h nc a).subset fun z hz => ⟨hz.1, fun e => hz.2 ?_⟩)
    ((weight_finite h nc a).subset fun z hz => ⟨hz.1, fun e => hz.2 ?_⟩)]
  · refine finsum_mem_congr rfl fun z _ => ?_
    rw [order_split]
    push_cast
    ring
  · dsimp only at e ⊢
    rw [e, Int.cast_zero, mul_zero]
  · dsimp only at e ⊢
    rw [poleOrder, e]
    simp

end Arche.Lessons.Elliptic.ZeroPoleSum
