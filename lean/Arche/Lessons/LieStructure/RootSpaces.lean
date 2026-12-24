import Arche.Lessons.LieAlgebras.LieTheorem
import Arche.Lessons.LieStructure.JacobsonMorozov
import Arche.Lessons.LieStructure.Ladders
import Arche.Lessons.LieStructure.Toral

/-! Steps 3 to 5 of `ring.lie-structure.roots.proof`. Steps 1 and 2 are in `Toral.lean`, the
ladders in `Ladders.lean`. -/
namespace Arche.Lessons.LieStructure.RootSpaces
open Module LieAlgebra LieAlgebras.Semisimple LieAlgebras.Sl2 Shared Toral Ladders
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}

/-! ### Step 3 -/
/-- The commutator of two triangular operators is nilpotent. -/
lemma nilpotent_commutator {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    (b : Basis ι ℂ V) (r : ι → ℕ) (hr : Function.Injective r) (X Y : End ℂ V)
    (hX : ∀ i j, r j < r i → b.repr (X (b j)) i = 0)
    (hY : ∀ i j, r j < r i → b.repr (Y (b j)) i = 0) : IsNilpotent (X * Y - Y * X) := by
  classical
  -- the space of the vectors with coordinates zero from the place k on
  let U := fun (k : ℕ) (v : V) => ∀ i, k ≤ r i → b.repr v i = 0
  have coord (Z : End ℂ V) (v : V) (i : ι) :
      b.repr (Z v) i = ∑ j, b.repr v j * b.repr (Z (b j)) i := by
    have := congrArg (fun w => b.coord i (Z w)) (b.sum_repr v)
    simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply] at this
    exact this.symm
  have diag (Z : End ℂ V) (hZ : ∀ i j, r j < r i → b.repr (Z (b j)) i = 0) (v : V) (i : ι)
      (hv : U (r i + 1) v) : b.repr (Z v) i = b.repr v i * b.repr (Z (b i)) i := by
    rw [coord]
    apply Finset.sum_eq_single i
    · intro j _ hj
      rcases lt_trichotomy (r j) (r i) with h | h | h
      · rw [hZ i j h, mul_zero]
      · exact absurd (hr h) hj
      · rw [hv j h, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have keep (Z : End ℂ V) (hZ : ∀ i j, r j < r i → b.repr (Z (b j)) i = 0) (k : ℕ) (v : V)
      (hv : U k v) : U k (Z v) := by
    intro i hi
    rw [diag Z hZ v i (fun j hj => hv j (by omega)), hv i hi, zero_mul]
  have down (k : ℕ) (v : V) (hv : U (k + 1) v) : U k ((X * Y - Y * X) v) := by
    intro i hi
    have hv' : U (r i + 1) v := fun j hj => hv j (by omega)
    rw [LinearMap.sub_apply, map_sub, Finsupp.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      diag X hX _ i (keep Y hY _ v hv'), diag Y hY _ i (keep X hX _ v hv'), diag X hX v i hv',
      diag Y hY v i hv']
    ring
  have pw (k : ℕ) (v : V) (hv : U k v) : ((X * Y - Y * X) ^ k) v = 0 := by
    induction k generalizing v with
    | zero => exact b.repr.map_eq_zero_iff.mp (Finsupp.ext fun i => hv i (Nat.zero_le _))
    | succ k ih => rw [pow_succ, mul_apply_eq_comp]; exact ih _ (down k v hv)
  refine ⟨(Finset.univ.sup r) + 1, LinearMap.ext fun v => pw _ v fun i hi => ?_⟩
  have := Finset.le_sup (f := r) (Finset.mem_univ i)
  omega

/-- Step 3: if `[e, y] = t` commutes with `e` and `y`, then `ad t` is nilpotent, by Lie's
theorem for the solvable span of `e`, `y` and `t`. -/
lemma heisenberg {e y t : L} (h : ⁅e, y⁆ = t) (he : ⁅t, e⁆ = 0) (hy : ⁅t, y⁆ = 0) :
    IsNilpotent (ad ℂ L t) := by
  have he' : ⁅e, t⁆ = 0 := by rw [← lie_skew, he, neg_zero]
  have hy' : ⁅y, t⁆ = 0 := by rw [← lie_skew, hy, neg_zero]
  have h' : ⁅y, e⁆ = -t := by rw [← lie_skew, h]
  have mem (x : L) : x ∈ Submodule.span ℂ {e, y, t} ↔ ∃ a b c : ℂ, a • e + b • y + c • t = x := by
    rw [Submodule.mem_span_triple]
  have br (x z : L) (hx : x ∈ Submodule.span ℂ {e, y, t}) (hz : z ∈ Submodule.span ℂ {e, y, t}) :
      ∃ c : ℂ, ⁅x, z⁆ = c • t := by
    obtain ⟨a, b, c, rfl⟩ := (mem x).mp hx
    obtain ⟨a', b', c', rfl⟩ := (mem z).mp hz
    refine ⟨a * b' - b * a', ?_⟩
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h, h', he, hy, he', hy']
    module
  let S : LieSubalgebra ℂ L :=
    { Submodule.span ℂ {e, y, t} with
      lie_mem' := by
        intro x z hx hz
        obtain ⟨c, hc⟩ := br x z hx hz
        change ⁅x, z⁆ ∈ Submodule.span ℂ {e, y, t}
        rw [hc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp)) }
  have cen (x : L) (hx : x ∈ S) : ⁅x, t⁆ = 0 := by
    obtain ⟨a, b, c, rfl⟩ := (mem x).mp hx
    simp [he', hy']
  have solv : IsSolvable S := by
    have d1 : derivedSeries ℂ S 1 ≤ center ℂ S := by
      change ⁅(⊤ : LieIdeal ℂ S), (⊤ : LieIdeal ℂ S)⁆ ≤ _
      rw [LieSubmodule.lie_le_iff]
      intro x _ z _
      rw [LieModule.mem_maxTrivSubmodule]
      intro w
      obtain ⟨c, hc⟩ := br x z x.2 z.2
      apply Subtype.ext
      change ⁅(w : L), ⁅(x : L), (z : L)⁆⁆ = 0
      rw [hc, lie_smul, cen w w.2, smul_zero]
    apply IsSolvable.mk (R := ℂ) (k := 2)
    change ⁅derivedSeries ℂ S 1, derivedSeries ℂ S 1⁆ = ⊥
    rw [LieSubmodule.lie_eq_bot_iff]
    intro x _ z hz
    exact (LieModule.mem_maxTrivSubmodule ℂ S S z).mp (d1 hz) x
  have : Fact (∀ n : ℕ, 0 < n → n ≤ finrank ℂ L → (n : ℂ) ≠ 0) :=
    ⟨fun n hn _ => Nat.cast_ne_zero.mpr hn.ne'⟩
  obtain ⟨ι, b, r, hr, tri⟩ := LieAlgebras.LieTheorem.triangular ℂ S L
  let _ := FiniteDimensional.fintypeBasisIndex b
  have := nilpotent_commutator b r hr (ad ℂ L e) (ad ℂ L y)
    (tri ⟨e, Submodule.subset_span (by simp)⟩) (tri ⟨y, Submodule.subset_span (by simp)⟩)
  rwa [← Ring.lie_def, ← LieHom.map_lie, h] at this

section
variable (hL : NoSolvable L) (hH : IsMaxToral H)

/-- The elements `t_α` of (a), for all `α` in the dual space. -/
noncomputable def t : Dual ℂ H ≃ₗ[ℂ] H :=
  (LinearEquiv.ofInjectiveOfFinrankEq
    ((killingForm ℂ L).domRestrict₁₂ H.toSubmodule H.toSubmodule : H →ₗ[ℂ] Dual ℂ H)
    (by
      rw [injective_iff_map_eq_zero]
      intro h hh
      exact Subtype.ext (nondeg_H hL hH h.2 fun k hk => LinearMap.congr_fun hh ⟨k, hk⟩))
    Subspace.dual_finrank_eq.symm).symm

lemma t_spec (α : Dual ℂ H) (h : H) : killingForm ℂ L (t hL hH α : L) h = α h := by
  have := (t hL hH).symm_apply_apply α
  exact LinearMap.congr_fun this h

lemma t_unique (α : Dual ℂ H) (s : H) (hs : ∀ h : H, killingForm ℂ L (s : L) h = α h) :
    s = t hL hH α := by
  apply Subtype.ext
  rw [← sub_eq_zero]
  refine nondeg_H hL hH (H.sub_mem s.2 (t hL hH α).2) fun k hk => ?_
  rw [map_sub, LinearMap.sub_apply, hs ⟨k, hk⟩, t_spec hL hH α ⟨k, hk⟩, sub_self]

/-- `h_α = 2 t_α / α(t_α)`. -/
noncomputable def cow (α : Dual ℂ H) : H := (2 / α (t hL hH α)) • t hL hH α

include hL hH in
lemma neg_root {α : Dual ℂ H} (hα : α ∈ roots H) : -α ∈ roots H := by
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  obtain ⟨y, hy, no⟩ := pairing hL hH.1 hx nx
  refine ⟨neg_ne_zero.mpr hα.1, fun b => no ?_⟩
  rw [b] at hy
  rw [(Submodule.mem_bot ℂ).mp hy, map_zero]

/-- Step 3: `[x, y] = κ(x, y) t_α`. -/
lemma lie_opposite {α : Dual ℂ H} {x y : L} (hx : x ∈ rootSpace H α) (hy : y ∈ rootSpace H (-α)) :
    ⁅x, y⁆ = killingForm ℂ L x y • (t hL hH α : L) := by
  have mem : ⁅x, y⁆ ∈ H := by
    have := lie_mem hx hy
    rw [add_neg_cancel, zero_space hL hH] at this
    exact this
  rw [← sub_eq_zero]
  refine nondeg_H hL hH (H.sub_mem mem (H.smul_mem _ (t hL hH α).2)) fun h hh => ?_
  have e : killingForm ℂ L ⁅x, y⁆ h = α ⟨h, hh⟩ * killingForm ℂ L x y := by
    have c : killingForm ℂ L ⁅x, y⁆ h = killingForm ℂ L h ⁅x, y⁆ :=
      LieModule.traceForm_comm ℂ L L _ _
    have a : killingForm ℂ L ⁅h, x⁆ y = killingForm ℂ L h ⁅x, y⁆ :=
      LieModule.traceForm_apply_lie_apply ℂ L L h x y
    rw [c, ← a, hx ⟨h, hh⟩, map_smul]
    rfl
  rw [map_sub, LinearMap.sub_apply, e, map_smul, LinearMap.smul_apply, t_spec hL hH α ⟨h, hh⟩,
    smul_eq_mul]
  ring

/-- Step 3: `α(t_α) ≠ 0`. -/
theorem root_ne {α : Dual ℂ H} (hα : α ∈ roots H) : α (t hL hH α) ≠ 0 := by
  intro z
  obtain ⟨e, he, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  obtain ⟨y, hy, no⟩ := pairing hL hH.1 he ne
  have h1 : ⁅(t hL hH α : L), e⁆ = 0 := by rw [he, z, zero_smul]
  have h2 : ⁅(t hL hH α : L), y⁆ = 0 := by
    rw [hy, LinearMap.neg_apply, z, neg_zero, zero_smul]
  have nil := heisenberg (e := (killingForm ℂ L e y)⁻¹ • e) (y := y) (t := (t hL hH α : L))
    (by rw [smul_lie, lie_opposite hL hH he hy, inv_smul_smul₀ no])
    (by rw [lie_smul, h1, smul_zero]) h2
  have ss := (diag_iff _).mp (hH.1 _ (t hL hH α).2)
  have := End.eq_zero_of_isNilpotent_isSemisimple nil ss
  have tz : t hL hH α = 0 := Subtype.ext (Jordan.ad_zero hL this)
  exact hα.1 ((t hL hH).map_eq_zero_iff.mp tz)

lemma cow_self {α : Dual ℂ H} (hα : α ∈ roots H) : α (cow hL hH α) = 2 := by
  rw [cow, map_smul, smul_eq_mul, div_mul_cancel₀ _ (root_ne hL hH hα)]

/-- Step 3: the copies of `sl₂`. -/
theorem triple {α : Dual ℂ H} (hα : α ∈ roots H) {e : L} (he : e ∈ rootSpace H α) (ne : e ≠ 0) :
    ∃ f ∈ rootSpace H (-α), ⁅e, f⁆ = (cow hL hH α : L) ∧ ⁅(cow hL hH α : L), e⁆ = (2 : ℂ) • e ∧
      ⁅(cow hL hH α : L), f⁆ = (-2 : ℂ) • f := by
  obtain ⟨y, hy, no⟩ := pairing hL hH.1 he ne
  let c := (2 / α (t hL hH α)) * (killingForm ℂ L e y)⁻¹
  refine ⟨c • y, Submodule.smul_mem _ _ hy, ?_, ?_, ?_⟩
  · rw [lie_smul, lie_opposite hL hH he hy, smul_smul, inv_mul_cancel_right₀ no]; rfl
  · rw [he, cow_self hL hH hα]
  · rw [(rootSpace H (-α)).smul_mem c hy, LinearMap.neg_apply, cow_self hL hH hα]

/-! ### Step 4 -/
section Family
variable {ι : Type*} (ω : ι → Dual ℂ H)

omit [FiniteDimensional ℂ L] in
lemma family_lie {α : Dual ℂ H} {x : L} (hx : x ∈ rootSpace H α) (hω : ∀ i, ∃ j, α + ω i = ω j) :
    ∀ y ∈ ⨆ i, rootSpace H (ω i), ⁅x, y⁆ ∈ ⨆ i, rootSpace H (ω i) := by
  intro y hy
  induction hy using Submodule.iSup_induction' with
  | mem i y hy =>
    obtain ⟨j, hj⟩ := hω i
    exact Submodule.mem_iSup_of_mem j (hj ▸ lie_mem hx hy)
  | zero => rw [lie_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [lie_add]; exact Submodule.add_mem _ hu hv

omit [FiniteDimensional ℂ L] in
lemma family_H (h : H) :
    ∀ y ∈ ⨆ i, rootSpace H (ω i), ⁅(h : L), y⁆ ∈ ⨆ i, rootSpace H (ω i) := by
  intro y hy
  induction hy using Submodule.iSup_induction' with
  | mem i y hy =>
    rw [hy h]; exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i hy)
  | zero => rw [lie_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [lie_add]; exact Submodule.add_mem _ hu hv
end Family

omit [FiniteDimensional ℂ L] in
lemma rel {h e : L} {c : ℂ} (r : ⁅h, e⁆ = c • e) (x : L) : ⁅h, ⁅e, x⁆⁆ = ⁅e, ⁅h, x⁆⁆ + c • ⁅e, x⁆ := by
  rw [leibniz_lie, r, smul_lie, add_comm]

include hL hH in
/-- Step 4: in the sum of the spaces `L_(cα)` the ladders with even weights are the kernel of `α`
in `H` and the copy of `sl₂`. So the only weight `2n > 0` is `2`, with the space `ℂ e`. -/
theorem line {α : Dual ℂ H} (hα : α ∈ roots H) {e : L} (he : e ∈ rootSpace H α) (ne : e ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {x : L} (hx : x ∈ rootSpace H ((n : ℂ) • α)) (nx : x ≠ 0) :
    n = 1 ∧ x ∈ Submodule.span ℂ {e} := by
  obtain ⟨f, hf, r3, r1, r2⟩ := triple hL hH hα he ne
  set h := cow hL hH α with hh
  have two : α h = 2 := cow_self hL hH hα
  let ω := fun c : ℂ => c • α
  let M := ⨆ c, rootSpace H (ω c)
  have sE := family_lie ω he fun c => ⟨1 + c, by simp only [ω]; rw [add_smul, one_smul]⟩
  have sF := family_lie ω hf fun c => ⟨-1 + c, by simp only [ω]; rw [add_smul, neg_one_smul]⟩
  have sH := family_H ω h
  let E' : End ℂ M := (ad ℂ L e).restrict sE
  let F' : End ℂ M := (ad ℂ L f).restrict sF
  let H' : End ℂ M := (ad ℂ L (h : L)).restrict sH
  have rhe (y : M) : H' (E' y) = E' (H' y) + (2 : ℂ) • E' y := Subtype.ext (rel r1 y)
  have rhf (y : M) : H' (F' y) = F' (H' y) + (-2 : ℂ) • F' y := Subtype.ext (rel r2 y)
  have ref (y : M) : E' (F' y) = F' (E' y) + H' y := Subtype.ext (by
    change ⁅e, ⁅f, (y : L)⁆⁆ = ⁅f, ⁅e, (y : L)⁆⁆ + ⁅(h : L), (y : L)⁆
    rw [leibniz_lie, r3, add_comm])
  -- the weight 0 belongs to H
  have zeroH (y : L) (hy : y ∈ M) (ny : y ≠ 0) (w : ⁅(h : L), y⁆ = 0) : y ∈ H := by
    obtain ⟨c, hc, yc⟩ := pick (T := ad ℂ L (h : L)) (W := fun c => rootSpace H (ω c))
      (g := fun c => c * 2) (mul_left_injective₀ two_ne_zero)
      (fun c z hz => by rw [ad_apply, hz h]; simp [ω, two]) hy ny (a := 0)
      (by rw [zero_smul]; exact w)
    have c0 : c = 0 := by simpa using hc.symm
    rw [c0] at yc
    simp only [ω, zero_smul, zero_space hL hH] at yc
    exact yc
  -- N is the kernel of α together with the span of e, h, f
  let N0 : Submodule ℂ L := (LinearMap.ker α).map H.toSubmodule.subtype ⊔ Submodule.span ℂ {e, (h : L), f}
  have memS (a b c : ℂ) : a • e + b • (h : L) + c • f ∈ N0 := by
    apply Submodule.mem_sup_right
    rw [Submodule.mem_span_triple]
    exact ⟨a, b, c, rfl⟩
  have form (y : L) (hy : y ∈ N0) :
      ∃ (k : H) (a b c : ℂ), α k = 0 ∧ y = k + (a • e + b • (h : L) + c • f) := by
    obtain ⟨_, ⟨k, hk, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, b, c, rfl⟩ := Submodule.mem_span_triple.mp hz
    exact ⟨k, a, b, c, hk, rfl⟩
  have eh : ⁅e, (h : L)⁆ = (-2 : ℂ) • e := by rw [← lie_skew, r1, neg_smul]
  have fh : ⁅f, (h : L)⁆ = (2 : ℂ) • f := by rw [← lie_skew, r2, neg_smul, neg_neg]
  have fe : ⁅f, e⁆ = -(h : L) := by rw [← lie_skew, r3]
  have ke (k : H) (hk : α k = 0) : ⁅e, (k : L)⁆ = 0 := by
    rw [← lie_skew, he k, hk, zero_smul, neg_zero]
  have kf (k : H) (hk : α k = 0) : ⁅f, (k : L)⁆ = 0 := by
    rw [← lie_skew, hf k, LinearMap.neg_apply, hk, neg_zero, zero_smul, neg_zero]
  have kh (k : H) : ⁅(h : L), (k : L)⁆ = 0 := commutative hH.1 _ _ h.2 k.2
  let N : Submodule ℂ M := N0.comap M.subtype
  have nE : stable E' N := by
    intro y hy
    obtain ⟨k, a, b, c, hk, q⟩ := form y hy
    change ⁅e, (y : L)⁆ ∈ N0
    rw [q]
    convert memS (-2 * b) c 0 using 1
    simp only [lie_add, lie_smul, lie_self, ke k hk, eh, r3]; module
  have nF : stable F' N := by
    intro y hy
    obtain ⟨k, a, b, c, hk, q⟩ := form y hy
    change ⁅f, (y : L)⁆ ∈ N0
    rw [q]
    convert memS 0 (-a) (2 * b) using 1
    simp only [lie_add, lie_smul, lie_self, kf k hk, fh, fe]; module
  have nH : stable H' N := by
    intro y hy
    obtain ⟨k, a, b, c, hk, q⟩ := form y hy
    change ⁅(h : L), (y : L)⁆ ∈ N0
    rw [q]
    convert memS (2 * a) 0 (-2 * c) using 1
    simp only [lie_add, lie_smul, lie_self, kh k, r1, r2]; module
  have HN (k : L) (hk : k ∈ H) : k ∈ N0 := by
    let k' : H := ⟨k, hk⟩
    have : k = ((k' - (α k' / 2) • h : H) : L) + (α k' / 2) • (h : L) := by
      change k = k - (α k' / 2) • (h : L) + (α k' / 2) • (h : L)
      abel
    rw [this]
    refine Submodule.add_mem_sup ⟨k' - (α k' / 2) • h, ?_, rfl⟩ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    change α (k' - (α k' / 2) • h) = 0
    rw [map_sub, map_smul, two, smul_eq_mul]; ring
  obtain ⟨N', co, sH', sE', sF'⟩ := complement rhe rhf ref N nH nE nF
  let X : M := ⟨x, Submodule.mem_iSup_of_mem (n : ℂ) hx⟩
  have wX : ⁅(h : L), x⁆ = (2 * n : ℂ) • x := by
    rw [hx h, LinearMap.smul_apply, two, smul_eq_mul, mul_comm]
  -- the part of x in the complement is zero
  have hXN : X ∈ N := by
    obtain ⟨a, ha, b, hb, ab⟩ := Submodule.mem_sup.mp (co.sup_eq_top ▸ Submodule.mem_top : X ∈ N ⊔ N')
    have wa : H' a + H' b = (2 * n : ℂ) • a + (2 * n : ℂ) • b := by
      rw [← map_add, ← smul_add, ab]; exact Subtype.ext wX
    have wb : H' b = (2 * n : ℂ) • b := by
      have q : H' b - (2 * n : ℂ) • b = (2 * n : ℂ) • a - H' a := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (H' b), wa]
      exact sub_eq_zero.mp (Submodule.disjoint_def.mp co.disjoint _
        (q ▸ N.sub_mem (N.smul_mem _ ha) (nH ha)) (N'.sub_mem (sH' hb) (N'.smul_mem _ hb)))
    have b0 : b = 0 := by
      by_contra nb
      obtain ⟨m, i, hm, all⟩ := contains rhe rhf ref sE' sF' hb nb wb
      have hm' : m = 2 * (n + i) := by
        have : (m : ℂ) = 2 * (n + i) := by linear_combination -hm
        exact_mod_cast this
      obtain ⟨y, hy, ny, wy⟩ := all (n + i) (by omega)
      have w0 : ⁅(h : L), (y : L)⁆ = 0 := by
        have := congrArg Subtype.val wy
        rw [hm'] at this
        push_cast at this
        rw [sub_self, zero_smul] at this
        exact this
      have := HN y (zeroH y y.2 (fun z => ny (Subtype.ext z)) w0)
      exact ny (Submodule.disjoint_def.mp co.disjoint y this hy)
    rw [← ab, b0, add_zero]; exact ha
  obtain ⟨k, a, b, c, hk, q⟩ := form x hXN
  -- ad h (ad h + 2) leaves only the multiple of e
  have q1 : ⁅(h : L), x⁆ = (2 * a) • e + (-2 * c) • f := by
    rw [q]; simp only [lie_add, lie_smul, lie_self, kh k, r1, r2]; module
  have q2 : ⁅(h : L), ⁅(h : L), x⁆⁆ = (4 * a) • e + (4 * c) • f := by
    rw [q1]; simp only [lie_add, lie_smul, r1, r2]; module
  have q3 : (4 * n * (n + 1) : ℂ) • x = (8 * a) • e := by
    have : ⁅(h : L), ⁅(h : L), x⁆⁆ + (2 : ℂ) • ⁅(h : L), x⁆ = (8 * a) • e := by
      rw [q2, q1]; module
    rw [← this, wX, lie_smul, wX]; module
  have n0 : (4 * n * (n + 1) : ℂ) ≠ 0 := by
    have : 4 * n * (n + 1) ≠ 0 := by positivity
    exact_mod_cast this
  have span : x ∈ Submodule.span ℂ {e} := by
    rw [Submodule.mem_span_singleton]
    exact ⟨(4 * n * (n + 1) : ℂ)⁻¹ * (8 * a), by rw [mul_smul, ← q3, inv_smul_smul₀ n0]⟩
  refine ⟨?_, span⟩
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp span
  have : (2 : ℂ) • d • e = (2 * n : ℂ) • d • e := by rw [← wX, lie_smul, r1, smul_comm]
  have := smul_left_injective ℂ nx this
  have : (n : ℂ) = 1 := by linear_combination -this / 2
  exact_mod_cast this

include hL hH in
/-- Step 4: `dim L_α = 1`. -/
theorem dim_one {α : Dual ℂ H} (hα : α ∈ roots H) : finrank ℂ (rootSpace H α) = 1 := by
  obtain ⟨e, he, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  rw [finrank_eq_one_iff_of_nonzero' (⟨e, he⟩ : rootSpace H α) (fun z => ne (congrArg Subtype.val z))]
  rintro ⟨x, hx⟩
  by_cases nx : x = 0
  · exact ⟨0, Subtype.ext (by rw [zero_smul]; exact nx.symm)⟩
  have := (line hL hH hα he ne (n := 1) le_rfl (by simpa using hx) nx).2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
  exact ⟨c, Subtype.ext hc⟩

include hL hH in
lemma multiple {α : Dual ℂ H} (hα : α ∈ roots H) {x y : L} (hx : x ∈ rootSpace H α)
    (hy : y ∈ rootSpace H α) (nx : x ≠ 0) : ∃ c : ℂ, y = c • x := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨x, hx⟩ : rootSpace H α)
    (fun z => nx (congrArg Subtype.val z))).mp (dim_one hL hH hα) ⟨y, hy⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

include hL hH in
/-- Step 4: the only multiples of `α` among the roots are `α` and `-α`. -/
theorem multiples {α : Dual ℂ H} (hα : α ∈ roots H) {c : ℂ} (hc : c • α ∈ roots H) :
    c = 1 ∨ c = -1 := by
  obtain ⟨e, he, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  obtain ⟨f, hf, r3, r1, r2⟩ := triple hL hH hα he ne
  set h := cow hL hH α with hh
  have two : α h = 2 := cow_self hL hH hα
  let ω := fun c : ℂ => c • α
  let M := ⨆ c, rootSpace H (ω c)
  have sE := family_lie ω he fun c => ⟨1 + c, by simp only [ω]; rw [add_smul, one_smul]⟩
  have sF := family_lie ω hf fun c => ⟨-1 + c, by simp only [ω]; rw [add_smul, neg_one_smul]⟩
  have sH := family_H ω h
  let E' : End ℂ M := (ad ℂ L e).restrict sE
  let F' : End ℂ M := (ad ℂ L f).restrict sF
  let H' : End ℂ M := (ad ℂ L (h : L)).restrict sH
  have rhe (y : M) : H' (E' y) = E' (H' y) + (2 : ℂ) • E' y := Subtype.ext (rel r1 y)
  have rhf (y : M) : H' (F' y) = F' (H' y) + (-2 : ℂ) • F' y := Subtype.ext (rel r2 y)
  have ref (y : M) : E' (F' y) = F' (E' y) + H' y := Subtype.ext (by
    change ⁅e, ⁅f, (y : L)⁆⁆ = ⁅f, ⁅e, (y : L)⁆⁆ + ⁅(h : L), (y : L)⁆
    rw [leibniz_lie, r3, add_comm])
  have tr (A : End ℂ M) : stable A ⊤ := fun _ _ => trivial
  -- 1 is not a weight, because twice a root is not a root
  have one (y : L) (hy : y ∈ M) (ny : y ≠ 0) (w : ⁅(h : L), y⁆ = (1 : ℂ) • y) : False := by
    obtain ⟨d, hd, yd⟩ := pick (T := ad ℂ L (h : L)) (W := fun c => rootSpace H (ω c))
      (g := fun c => c * 2) (mul_left_injective₀ two_ne_zero)
      (fun c z hz => by rw [ad_apply, hz h]; simp [ω, two]) hy ny w
    have half : d • α ∈ roots H := by
      refine ⟨fun z => ?_, fun z => ny ((Submodule.mem_bot ℂ).mp (z ▸ yd))⟩
      have := congrArg (fun β : Dual ℂ H => β h) z
      simp only [LinearMap.smul_apply, two, smul_eq_mul, LinearMap.zero_apply, ← hd] at this
      exact one_ne_zero this
    have e2 : e ∈ rootSpace H (((2 : ℕ) : ℂ) • (d • α)) := by
      rw [smul_smul, Nat.cast_ofNat, mul_comm, ← hd, one_smul]; exact he
    have := (line hL hH half yd ny one_le_two e2 ne).1
    omega
  -- a positive multiple
  have pos (d : ℂ) (hd : d • α ∈ roots H) (m : ℕ) (hm : 2 * d = m) : m = 2 := by
    obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd.2
    have m0 : m ≠ 0 := by
      rintro rfl
      apply hd.1
      rw [Nat.cast_zero, mul_eq_zero] at hm
      rw [hm.resolve_left two_ne_zero, zero_smul]
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · have : d = n := by push_cast at hm; linear_combination hm / 2
      have := (line hL hH hα he ne (n := n) (by omega) (this ▸ hx) nx).1
      omega
    · let X : M := ⟨x, Submodule.mem_iSup_of_mem d hx⟩
      have wX : H' X = ((2 * n + 1 : ℕ) : ℂ) • X := Subtype.ext (by
        change ⁅(h : L), x⁆ = _ • x
        rw [hx h, LinearMap.smul_apply, two, smul_eq_mul, mul_comm, hm])
      obtain ⟨p, i, hp, all⟩ := contains rhe rhf ref (tr E') (tr F') (x := X) trivial
        (fun z => nx (congrArg Subtype.val z)) wX
      have hp' : p = 2 * (n + i) + 1 := by
        have : (p : ℂ) = ((2 * (n + i) + 1 : ℕ) : ℂ) := by push_cast at hp ⊢; linear_combination -hp
        exact_mod_cast this
      obtain ⟨y, -, ny, wy⟩ := all (n + i) (by omega)
      refine (one y y.2 (fun z => ny (Subtype.ext z)) ?_).elim
      have := congrArg Subtype.val wy
      rw [hp'] at this
      push_cast at this
      rw [add_sub_cancel_left] at this
      exact this
  -- 2c is an integer
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc.2
  let X : M := ⟨x, Submodule.mem_iSup_of_mem c hx⟩
  have wX : H' X = (2 * c) • X := Subtype.ext (by
    change ⁅(h : L), x⁆ = _ • x
    rw [hx h, LinearMap.smul_apply, two, smul_eq_mul, mul_comm])
  obtain ⟨p, i, hp, -⟩ := contains rhe rhf ref (tr E') (tr F') (x := X) trivial
    (fun z => nx (congrArg Subtype.val z)) wX
  have hk : 2 * c = ((p - 2 * i : ℤ) : ℂ) := by rw [hp]; push_cast; ring
  rcases Int.eq_nat_or_neg (p - 2 * i : ℤ) with ⟨m, h1 | h1⟩
  · left
    have h2 : 2 * c = m := by rw [hk, h1]; rfl
    have := pos c hc m h2
    rw [this, Nat.cast_ofNat] at h2
    linear_combination h2 / 2
  · right
    have h2 : 2 * (-c) = m := by rw [mul_neg, hk, h1]; push_cast; ring
    have := pos (-c) (by rw [neg_smul]; exact neg_root hL hH hc) m h2
    rw [this, Nat.cast_ofNat] at h2
    linear_combination -h2 / 2

/-! ### Step 5 -/
include hL hH in
/-- Step 5: the sum of the spaces `L_(β + kα)` is a single ladder. -/
theorem string {α β : Dual ℂ H} (hα : α ∈ roots H) (hβ : β ∈ roots H) (n1 : β ≠ α) (n2 : β ≠ -α) :
    (∃ w : ℤ, β (cow hL hH α) = w ∧ β - (w : ℂ) • α ∈ roots H) ∧
    (α + β ∈ roots H → ∃ x ∈ rootSpace H α, ∃ y ∈ rootSpace H β, ⁅x, y⁆ ≠ 0) := by
  obtain ⟨e, he, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  obtain ⟨f, hf, r3, r1, r2⟩ := triple hL hH hα he ne
  set h := cow hL hH α with hh
  have two : α h = 2 := cow_self hL hH hα
  let ω := fun k : ℤ => β + (k : ℂ) • α
  have ω0 (k : ℤ) : ω k ≠ 0 := by
    intro z
    have b : β = (-(k : ℂ)) • α := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left z
    rcases multiples hL hH hα (b ▸ hβ) with c | c
    · exact n1 (by rw [b, c, one_smul])
    · exact n2 (by rw [b, c, neg_one_smul])
  let M := ⨆ k, rootSpace H (ω k)
  have sE := family_lie ω he fun k => ⟨k + 1, by simp only [ω]; push_cast; module⟩
  have sF := family_lie ω hf fun k => ⟨k - 1, by simp only [ω]; push_cast; module⟩
  have sH := family_H ω h
  let E' : End ℂ M := (ad ℂ L e).restrict sE
  let F' : End ℂ M := (ad ℂ L f).restrict sF
  let H' : End ℂ M := (ad ℂ L (h : L)).restrict sH
  have rhe (y : M) : H' (E' y) = E' (H' y) + (2 : ℂ) • E' y := Subtype.ext (rel r1 y)
  have rhf (y : M) : H' (F' y) = F' (H' y) + (-2 : ℂ) • F' y := Subtype.ext (rel r2 y)
  have ref (y : M) : E' (F' y) = F' (E' y) + H' y := Subtype.ext (by
    change ⁅e, ⁅f, (y : L)⁆⁆ = ⁅f, ⁅e, (y : L)⁆⁆ + ⁅(h : L), (y : L)⁆
    rw [leibniz_lie, r3, add_comm])
  -- an eigenvector of h in M lies in one of the root spaces
  have pk (y : M) (ny : y ≠ 0) (a : ℂ) (w : H' y = a • y) :
      ∃ k : ℤ, a = β h + 2 * k ∧ (y : L) ∈ rootSpace H (ω k) :=
    pick (T := ad ℂ L (h : L)) (W := fun k => rootSpace H (ω k)) (g := fun k : ℤ => β h + 2 * k)
      (fun i j e => by
        have : (i : ℂ) = j := by linear_combination e / 2
        exact_mod_cast this)
      (fun c z hz => by
        rw [ad_apply, hz h]
        simp only [ω, LinearMap.add_apply, LinearMap.smul_apply, two, smul_eq_mul, mul_comm])
      y.2 (fun z => ny (Subtype.ext z)) (congrArg Subtype.val w)
  have rt (k : ℤ) (y : L) (ny : y ≠ 0) (hy : y ∈ rootSpace H (ω k)) : ω k ∈ roots H :=
    ⟨ω0 k, fun b => ny ((Submodule.mem_bot ℂ).mp (b ▸ hy))⟩
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ.2
  let X : M := ⟨x, Submodule.mem_iSup_of_mem 0 (by simpa [ω] using hx)⟩
  have nX : X ≠ 0 := fun z => nx (congrArg Subtype.val z)
  have wX : H' X = β h • X := Subtype.ext (hx h)
  have tr (A : End ℂ M) : stable A ⊤ := fun _ _ => trivial
  -- w is an integer
  obtain ⟨p, i, hp, -⟩ := contains rhe rhf ref (tr E') (tr F') (x := X) trivial nX wX
  obtain ⟨w, hw⟩ : ∃ w : ℤ, β h = w := ⟨p - 2 * i, by rw [hp]; push_cast; ring⟩
  have : Nontrivial M := ⟨X, 0, nX⟩
  obtain ⟨q, hq2, q', hq⟩ : ∃ q : ℕ, q < 2 ∧ ∃ q' : ℤ, w = q + 2 * q' :=
    ⟨(w % 2).toNat, by omega, w / 2, by omega⟩
  obtain ⟨m, v, top, bot, wt, up, span⟩ := single rhe rhf ref q hq2
    (fun a y ny wy => by
      obtain ⟨k, hk, -⟩ := pk y ny a wy
      exact ⟨q' + k, by rw [hk, hw, hq]; push_cast; ring⟩)
    (fun y z ny wy wz => by
      by_cases nz : z = 0
      · exact ⟨0, by rw [nz, zero_smul]⟩
      obtain ⟨k, hk, yk⟩ := pk y ny _ wy
      obtain ⟨l, hl, zl⟩ := pk z nz _ wz
      have : k = l := by
        have : (k : ℂ) = l := by linear_combination (hl - hk) / 2
        exact_mod_cast this
      subst this
      have ny' : (y : L) ≠ 0 := fun e => ny (Subtype.ext e)
      obtain ⟨c, hc⟩ := multiple hL hH (rt k y ny' yk) yk zl ny'
      exact ⟨c, Subtype.ext hc⟩)
  -- each weight vector is a multiple of a member of the ladder
  have place (y : M) (ny : y ≠ 0) (a : ℂ) (wy : H' y = a • y) :
      ∃ i ≤ m, a = m - 2 * i ∧ ∃ c : ℂ, c • chain F' v i = y := by
    obtain ⟨i, hi, yi⟩ := pick (T := H') (W := fun i : Fin (m + 1) => Submodule.span ℂ {chain F' v i})
      (g := fun i : Fin (m + 1) => (m : ℂ) - 2 * (i : ℕ))
      (fun i j e => by
        have : ((i : ℕ) : ℂ) = (j : ℕ) := by linear_combination -e / 2
        exact Fin.ext (by exact_mod_cast this))
      (fun i z hz => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [map_smul, wt, smul_comm]) (x := y) (span ▸ trivial) ny wy
    exact ⟨i, by omega, hi, Submodule.mem_span_singleton.mp yi⟩
  obtain ⟨i, him, hi, c, hc⟩ := place X nX _ wX
  constructor
  · refine ⟨w, hw, ?_⟩
    -- with w also -w is a weight
    have nc := chain_ne top (show m - i ≤ m by omega)
    obtain ⟨k, hk, mem⟩ := pk _ nc _ (wt (m - i))
    have : k = -w := by
      have : (k : ℂ) = -w := by
        rw [Nat.cast_sub him, hw] at hk
        rw [hw] at hi
        linear_combination -hk / 2 + hi / 2
      exact_mod_cast this
    have := rt k _ (fun z => nc (Subtype.ext z)) mem
    simp only [ω, ‹k = -w›] at this
    push_cast at this
    rwa [neg_smul, ← sub_eq_add_neg] at this
  · intro hs
    refine ⟨e, he, x, hx, fun z => ?_⟩
    obtain ⟨y, hy, ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs.2
    let Y : M := ⟨y, Submodule.mem_iSup_of_mem 1 (by
      simp only [ω]; rw [Int.cast_one, one_smul, add_comm]; exact hy)⟩
    have wY : H' Y = (β h + 2) • Y := Subtype.ext (by
      change ⁅(h : L), y⁆ = _ • y
      rw [hy h, LinearMap.add_apply, two, add_comm])
    obtain ⟨j, hjm, hj, -⟩ := place Y (fun z => ny (congrArg Subtype.val z)) _ wY
    have ij : i = j + 1 := by
      have : (i : ℂ) = ((j + 1 : ℕ) : ℂ) := by push_cast; linear_combination (hi - hj) / 2
      exact_mod_cast this
    have c0 : c ≠ 0 := by rintro rfl; exact nX (by rw [← hc, zero_smul])
    have EX : E' X = 0 := Subtype.ext z
    rw [← hc, map_smul, ij, up, smul_smul] at EX
    have mj : (m : ℂ) - j ≠ 0 := sub_ne_zero.mpr (by
      have : m ≠ j := by omega
      exact_mod_cast this)
    exact smul_ne_zero (mul_ne_zero c0 (mul_ne_zero (Nat.cast_add_one_ne_zero j) mj))
      (chain_ne top hjm) EX

include hL hH in
/-- Step 5: `β(h_α)` is an integer and `β - β(h_α) α` is a root, for all roots. -/
theorem reflect {α β : Dual ℂ H} (hα : α ∈ roots H) (hβ : β ∈ roots H) :
    ∃ w : ℤ, β (cow hL hH α) = w ∧ β - (w : ℂ) • α ∈ roots H := by
  have two := cow_self hL hH hα
  by_cases n1 : β = α
  · refine ⟨2, by rw [n1, two]; norm_num, ?_⟩
    rw [n1, show α - ((2 : ℤ) : ℂ) • α = -α by push_cast; module]; exact neg_root hL hH hα
  by_cases n2 : β = -α
  · refine ⟨-2, by rw [n2, LinearMap.neg_apply, two]; norm_num, ?_⟩
    rw [n2, show -α - ((-2 : ℤ) : ℂ) • α = α by push_cast; module]; exact hα
  exact (string hL hH hα hβ n1 n2).1

include hL hH in
/-- Step 5: `[L_α, L_β] = L_(α+β)`. -/
theorem bracket_eq {α β : Dual ℂ H} (hα : α ∈ roots H) (hβ : β ∈ roots H) (hs : α + β ∈ roots H) :
    Submodule.span ℂ {z | ∃ x ∈ rootSpace H α, ∃ y ∈ rootSpace H β, ⁅x, y⁆ = z} =
      rootSpace H (α + β) := by
  have n1 : β ≠ α := by
    rintro rfl
    rw [← two_smul ℂ] at hs
    rcases multiples hL hH hα hs with h | h <;> norm_num at h
  have n2 : β ≠ -α := by
    rintro rfl
    exact hs.1 (add_neg_cancel α)
  obtain ⟨x, hx, y, hy, ne⟩ := (string hL hH hα hβ n1 n2).2 hs
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact lie_mem hx hy
  · intro z hz
    obtain ⟨c, rfl⟩ := multiple hL hH hs (lie_mem hx hy) hz ne
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, y, hy, rfl⟩)

end
end Arche.Lessons.LieStructure.RootSpaces
