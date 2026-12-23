import Mathlib
open Filter Topology Finset
namespace Arche.Lessons.Padic.InverseLimit

open PadicInt
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section

abbrev red (p n : ℕ) [Fact p.Prime] : ℤ_[p] →+* ZMod (p^n) := toZModPow n
def radius (p n : ℕ) : ℝ := ((p:ℝ)⁻¹)^n

lemma shrink : Tendsto (radius p) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))

lemma close (n : ℕ) (x y : ℤ_[p]) :
    red p n x = red p n y ↔ dist x y ≤ radius p n := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, red, ker_toZModPow,
    ← norm_le_pow_iff_mem_span_pow, dist_eq_norm, radius, zpow_neg, zpow_natCast, inv_pow]

lemma reduce {m n : ℕ} (h : m ≤ n) (x : ℤ_[p]) :
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m)) (red p n x) = red p m x :=
  cast_toZModPow m n h x

private lemma approximate (x : ℤ_[p]) (n : ℕ) :
    ∃! a : ℕ, a < p^n ∧ dist x (a : ℤ_[p]) ≤ radius p n := by
  have pos : 0 < radius p n := by unfold radius; have := hp.out.pos; positivity
  obtain ⟨q,hq⟩ := Metric.denseRange_iff.mp (Padic.denseRange_ratCast p) x _ pos
  have bound : ‖(q : ℚ_[p])‖ ≤ 1 := by
    rw [← dist_zero_right]
    apply (IsUltrametricDist.dist_triangle_max _ (x : ℚ_[p]) _).trans
    rw [dist_comm, dist_zero_right]
    exact max_le (hq.le.trans (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)))) x.property
  let z : ℤ_[p] := ⟨q,bound⟩
  have eq : red p n x = red p n z := (close n x z).mpr hq.le
  have den := (isUnit_den q bound).map (red p n)
  rw [map_natCast] at den
  obtain ⟨c,hc⟩ := den.exists_right_inv
  have mult : z * q.den = q.num := by
    apply Subtype.ext
    rw [PadicInt.coe_mul, coe_natCast, coe_intCast]
    change (q : ℚ_[p]) * _ = _
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  have rem : red p n x = q.num * c := by
    rw [eq, ← show red p n z * q.den = (q.num : ZMod (p^n)) by
      simpa using congrArg (red p n) mult, mul_assoc, hc, mul_one]
  refine ⟨((q.num : ZMod (p^n))*c).val, ⟨ZMod.val_lt _, ?_⟩, ?_⟩
  · rw [← close, map_natCast, ZMod.natCast_zmod_val, rem]
  rintro a ⟨ha,hd⟩
  rw [← close, map_natCast, rem] at hd
  rw [hd, ZMod.val_natCast_of_lt ha]

def systems (p : ℕ) : Subring (∀ n : ℕ, ZMod (p^n)) where
  carrier := {r | ∀ n : ℕ, ZMod.castHom (pow_dvd_pow p (Nat.le_succ n))
    (ZMod (p^n)) (r (n+1)) = r n}
  zero_mem' := by intro n; simp
  one_mem' := by intro n; exact map_one _
  add_mem' := by intro x y hx hy n; simp [-ZMod.castHom_apply, hx n, hy n]
  neg_mem' := by intro x hx n; simp [-ZMod.castHom_apply, hx n]
  mul_mem' := by intro x y hx hy n; simp [-ZMod.castHom_apply, hx n, hy n]

def residues (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* systems p where
  toFun x := ⟨fun n => red p n x, fun n => reduce (Nat.le_succ n) x⟩
  map_zero' := by ext n; simp
  map_one' := by ext n; simp
  map_add' := by intros; ext n; simp
  map_mul' := by intros; ext n; simp

lemma unique : Function.Injective (residues p) := by
  intro x y h
  apply dist_le_zero.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (shrink (p := p))
  exact Eventually.of_forall fun n => (close n x y).mp (congrFun (congrArg Subtype.val h) n)

lemma realize : Function.Surjective (residues p) := by
  intro r
  let a := fun n => ((r.val n).val : ℤ_[p])
  have same (n m : ℕ) (h : n ≤ m) : red p n (a m) = r.val n := by
    induction m, h using Nat.le_induction with
    | base => simp [a]
    | succ m hm ih =>
      have e : red p m (a (m+1)) = red p m (a m) := by
        rw [← reduce (Nat.le_succ m), show red p (m+1) (a (m+1)) = r.val (m+1) by simp [a],
          r.property m]
        simp [a]
      rw [← reduce hm, e, reduce hm, ih]
  have near (n m : ℕ) (h : n ≤ m) : dist (a m) (a n) ≤ radius p n :=
    (close n _ _).mp ((same n m h).trans (same n n le_rfl).symm)
  have cau : CauchySeq a := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨N,hN⟩ := (shrink (p := p)).eventually (gt_mem_nhds he) |>.exists
    exact ⟨N, fun m hm => (near N m hm).trans_lt hN⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨x, Subtype.ext (funext fun n => ?_)⟩
  change red p n x = r.val n
  rw [← same n n le_rfl, close]
  exact le_of_tendsto (hx.dist tendsto_const_nhds)
    ((eventually_ge_atTop n).mono fun m h => near n m h)


private lemma compact : IsSeqCompact (Set.univ : Set ℤ_[p]) := by
  intro u _
  let A := fun n => {a : ZMod (p^n) // ∃ᶠ i in atTop, red p n (u i) = a}
  have start : A 0 := ⟨0, (Eventually.of_forall fun i => by
    let : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _).frequently⟩
  have next (n : ℕ) (a : A n) : ∃ b : A (n+1),
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n)) b.val = a.val := by
    have freq : ∃ᶠ i in atTop, ∃ b : ZMod (p^(n+1)),
        red p (n+1) (u i) = b ∧ red p n (u i) = a.val :=
      a.property.mono fun i h => ⟨_, rfl, h⟩
    obtain ⟨b,hb⟩ := frequently_exists.mp freq
    obtain ⟨i,hi,hi'⟩ := hb.exists
    exact ⟨⟨b,hb.mono fun _ h => h.1⟩, by dsimp only; rw [← hi, reduce (Nat.le_succ n), hi']⟩
  let s : ∀ n, A n := Nat.rec start fun n a => (next n a).choose
  let r : systems p := ⟨fun n => (s n).val, fun n => (next n (s n)).choose_spec⟩
  obtain ⟨x,hx⟩ := realize r
  have pick (n m : ℕ) : ∃ i, m ≤ i ∧ red p n (u i) = red p n x := by
    rw [show red p n x = (s n).val from congrFun (congrArg Subtype.val hx) n]
    exact frequently_atTop.mp (s n).property m
  let k : ℕ → ℕ := Nat.rec (pick 0 0).choose fun n i => (pick (n+1) (i+1)).choose
  have inc : StrictMono k := strictMono_nat_of_lt_succ fun n =>
    (pick (n+1) (k n+1)).choose_spec.1
  have matchAt (n : ℕ) : red p n (u (k n)) = red p n x := by
    cases n with
    | zero => exact (pick 0 0).choose_spec.2
    | succ n => exact (pick (n+1) (k n+1)).choose_spec.2
  refine ⟨x,Set.mem_univ _,k,inc,?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (close n _ _).mp (matchAt n)) shrink

/-- nt.padic.inverse-limit.proof -/
theorem inverseLimit :
    (∀ (x : ℤ_[p]) n, ∃! a : ℕ, a < p^n ∧ dist x (a : ℤ_[p]) ≤ radius p n) ∧
    Function.Bijective (residues p) ∧ IsSeqCompact (Set.univ : Set ℤ_[p]) :=
  ⟨approximate, ⟨unique,realize⟩, compact⟩

open MvPolynomial

/-- nt.padic.equations-modulo-powers.proof -/
theorem equations {k : ℕ} (f : MvPolynomial (Fin k) ℤ) :
    (∃ x : Fin k → ℤ_[p], eval₂ (Int.castRingHom ℤ_[p]) x f = 0) ↔
    ∀ n : ℕ, 1 ≤ n → ∃ y : Fin k → ℤ, (p:ℤ)^n ∣ eval y f := by
  let F := fun x : Fin k → ℤ_[p] => eval₂ (Int.castRingHom ℤ_[p]) x f
  have cast (y : Fin k → ℤ) : F (fun i => (y i : ℤ_[p])) = (eval y f : ℤ_[p]) := by
    exact (eval₂_comp (Int.castRingHom ℤ_[p]) y f).symm
  constructor
  · rintro ⟨x,hx⟩ n _
    choose a ha using fun i => (approximate (x i) n).exists
    let y := fun i => (a i : ℤ)
    have same : (fun i => red p n (y i)) = fun i => red p n (x i) := by
      funext i
      simpa [y] using ((close n _ _).mpr (ha i).2).symm
    refine ⟨y, ?_⟩
    rw [← norm_int_le_pow_iff_dvd]
    rw [← cast, ← dist_zero_right, zpow_neg, zpow_natCast, ← inv_pow]
    apply (close n _ _).mp
    unfold F
    rw [hom_eval₂, same, ← hom_eval₂, hx]
  intro h
  choose y hy using fun n => h (n+1) (by omega)
  let u := fun n i => (y n i : ℤ_[p])
  have small : Tendsto (F ∘ u) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ ((shrink (p := p)).comp (tendsto_add_atTop_nat 1))
    intro n
    change ‖F (fun i => (y n i : ℤ_[p])) - 0‖ ≤ radius p (n+1)
    rw [sub_zero, cast, radius, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact norm_int_le_pow_iff_dvd.mpr (hy n)
  let : CompactSpace ℤ_[p] := isCompact_univ_iff.mp compact.isCompact
  obtain ⟨x,φ,hφ,hx⟩ := CompactSpace.tendsto_subseq u
  have cont : Continuous F := by
    unfold F
    simp_rw [eval₂_eq_eval_map]
    exact continuous_eval _
  exact ⟨x, tendsto_nhds_unique (cont.continuousAt.tendsto.comp hx)
    (small.comp hφ.tendsto_atTop)⟩

end
end Arche.Lessons.Padic.InverseLimit
