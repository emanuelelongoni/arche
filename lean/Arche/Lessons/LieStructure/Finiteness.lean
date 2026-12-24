import Arche.Lessons.LieStructure.Irreducible
import Arche.Lessons.LieStructure.Reflections

/-! Step 4 of `ring.lie-structure.highest-weight.proof`: for a dominant `λ` the irreducible
representation of highest weight `λ` has finite dimension, and the multiplicities are invariant
under the reflections in the simple roots. -/
namespace Arche.Lessons.LieStructure.Finiteness
open Module LieAlgebra LieModule LieAlgebras.Semisimple LieAlgebras.Sl2 Shared
  Toral RootSpaces Roots Base Weights LieStructure.Irreducible Reflections
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
variable {ι : Type} [Fintype ι]
variable (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}
  (hb : IsBase a P) {e f : ι → L} (g : IsGen a (fun i => cow hL hH (a i)) e f)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

omit [FiniteDimensional ℂ L] in
lemma chain_wt {α μ : Dual ℂ H} {x : L} (hx : x ∈ rootSpace H α) {v : V} (hv : v ∈ wt H V μ) (n : ℕ) :
    chain (toEnd ℂ L V x) v n ∈ wt H V (n • α + μ) := by
  induction n with
  | zero => rw [zero_smul, zero_add]; exact hv
  | succ n ih => rw [succ_nsmul', add_assoc]; exact lie_wt hx ih

section Irr
variable [DecidableEq ι] [IsIrreducible ℂ L V]

include hL hH hb g in
/-- `f_i ^ (m_i + 1) v = 0`: otherwise it would be a second vector of highest weight. -/
theorem chain_zero {v : V} {l : Dual ℂ H} (hv : IsHighest P v l) {i : ι} {m : ℕ}
    (hm : l (cow hL hH (a i)) = m) : chain (toEnd ℂ L V (f i)) v (m + 1) = 0 := by
  by_contra ne
  have kill (j : ι) : ⁅e j, chain (toEnd ℂ L V (f i)) v (m + 1)⁆ = 0 := by
    have ev (j : ι) : ⁅e j, v⁆ = 0 := hv.2.2 _ (hb.mem j) _ (g.he j)
    by_cases ij : j = i
    · subst ij
      have := raiseStep (toEnd ℂ L V (cow hL hH (a j) : L)) (toEnd ℂ L V (e j))
        (toEnd ℂ L V (f j)) (r2 hL hH hb g j) (relEF hL hH g j) (hv.2.1 _) (ev j) m
      rw [hm, sub_self, mul_zero, zero_smul] at this
      exact this
    · have (n : ℕ) : ⁅e j, chain (toEnd ℂ L V (f i)) v n⁆ = 0 := by
        induction n with
        | zero => exact ev j
        | succ n ih =>
          change ⁅e j, ⁅f i, chain (toEnd ℂ L V (f i)) v n⁆⁆ = 0
          rw [cross_act hL hH hb g ij, ih, lie_zero]
      exact this _
  have hu : IsHighest P (chain (toEnd ℂ L V (f i)) v (m + 1)) ((m + 1) • (-a i) + l) :=
    ⟨ne, chain_wt (g.hf i) hv.2.1 _, killed hL hH hb g kill⟩
  have := congrArg (fun x : Dual ℂ H => x (cow hL hH (a i))) (unique_highest hL hH hb g hv hu).1
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    cow_simple hL hH hb i, add_eq_right, smul_eq_zero, neg_eq_zero] at this
  rcases this with h | h
  · omega
  · exact two_ne_zero h

omit [Fintype ι] [DecidableEq ι] [IsIrreducible ℂ L V] in
/-- The vectors that lie in a subspace of finite dimension stable under the `i`-th copy of `sl₂`
form a subrepresentation. -/
def locally (x y : L) : LieSubmodule ℂ L V where
  carrier := {w | ∃ W : Submodule ℂ V, W.FG ∧ w ∈ W ∧ ∀ z ∈ W, ⁅x, z⁆ ∈ W ∧ ⁅y, z⁆ ∈ W}
  zero_mem' := ⟨⊥, Submodule.fg_bot, Submodule.zero_mem _, fun z hz => by
    rw [(Submodule.mem_bot ℂ).mp hz, lie_zero, lie_zero]; exact ⟨zero_mem _, zero_mem _⟩⟩
  smul_mem' := fun c w ⟨W, fg, m, s⟩ => ⟨W, fg, W.smul_mem c m, s⟩
  add_mem' := by
    rintro w w' ⟨W, fg, m, s⟩ ⟨W', fg', m', s'⟩
    refine ⟨W ⊔ W', fg.sup fg', Submodule.add_mem_sup m m', fun z hz => ?_⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hz
    rw [lie_add, lie_add]
    exact ⟨Submodule.add_mem_sup (s p hp).1 (s' q hq).1, Submodule.add_mem_sup (s p hp).2 (s' q hq).2⟩
  lie_mem := by
    rintro t w ⟨W, fg, m, s⟩
    let B : L →ₗ[ℂ] V →ₗ[ℂ] V := (toEnd ℂ L V : L →ₗ[ℂ] End ℂ V)
    have hB (t : L) (w : V) : B t w = ⁅t, w⁆ := rfl
    let W' := Submodule.map₂ B ⊤ W
    have st (x : L) (hx : ∀ z ∈ W, ⁅x, z⁆ ∈ W) : ∀ z ∈ W', ⁅x, z⁆ ∈ W' := by
      have le : W' ≤ W'.comap (toEnd ℂ L V x) := Submodule.map₂_le.mpr fun t _ z hz => by
        rw [Submodule.mem_comap, toEnd_apply_apply, hB, leibniz_lie, ← hB, ← hB t]
        exact W'.add_mem (Submodule.apply_mem_map₂ _ trivial hz)
          (Submodule.apply_mem_map₂ _ trivial (hx z hz))
      exact fun z hz => le hz
    exact ⟨W', Submodule.FG.map₂ _ Module.Finite.fg_top fg, Submodule.apply_mem_map₂ _ trivial m,
      fun z hz => ⟨st x (fun z hz => (s z hz).1) z hz, st y (fun z hz => (s z hz).2) z hz⟩⟩

include hL hH hb g in
/-- They are the whole representation. -/
theorem locally_top {v : V} {l : Dual ℂ H} (hv : IsHighest P v l) {i : ι} {m : ℕ}
    (hm : l (cow hL hH (a i)) = m) : locally (V := V) (e i) (f i) = ⊤ := by
  refine (eq_bot_or_eq_top _).resolve_left fun b => hv.1 ?_
  suffices v ∈ locally (V := V) (e i) (f i) by
    rw [b] at this; exact (LieSubmodule.mem_bot _).mp this
  let c := chain (toEnd ℂ L V (f i)) v
  let W := Submodule.span ℂ (Set.range fun k : Fin (m + 1) => c k)
  have mem (k : ℕ) (hk : k ≤ m) : c k ∈ W := Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩
  have st (x : L) (hx : ∀ k ≤ m, ⁅x, c k⁆ ∈ W) : ∀ z ∈ W, ⁅x, z⁆ ∈ W := by
    have le : W ≤ W.comap (toEnd ℂ L V x) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hx k (by omega)
    exact fun z hz => le hz
  refine ⟨W, Submodule.fg_span (Set.finite_range _), mem 0 (by omega), fun z hz =>
    ⟨st _ (fun k hk => ?_) z hz, st _ (fun k hk => ?_) z hz⟩⟩
  · cases k with
    | zero =>
      change ⁅e i, v⁆ ∈ W
      rw [hv.2.2 _ (hb.mem i) _ (g.he i)]; exact zero_mem _
    | succ k =>
      have := raiseStep (toEnd ℂ L V (cow hL hH (a i) : L)) (toEnd ℂ L V (e i))
        (toEnd ℂ L V (f i)) (r2 hL hH hb g i) (relEF hL hH g i) (hv.2.1 _)
        (hv.2.2 _ (hb.mem i) _ (g.he i)) k
      change toEnd ℂ L V (e i) (chain (toEnd ℂ L V (f i)) v (k + 1)) ∈ W
      rw [this]
      exact W.smul_mem _ (mem k (by omega))
  · change c (k + 1) ∈ W
    rcases Nat.lt_or_ge k m with h | h
    · exact mem _ h
    · obtain rfl : k = m := by omega
      rw [show c (k + 1) = 0 from chain_zero hL hH hb g hv hm]; exact zero_mem _

omit [DecidableEq ι] [IsIrreducible ℂ L V] in
include hL hH hb g in
/-- As in ladders: `f_i ^ n` is injective on the weight space of `μ` if `μ(h_i) = n`, and
`e_i ^ n` if `μ(h_i) = -n`. -/
theorem power_inj {i : ι} (top : locally (V := V) (e i) (f i) = ⊤) (n : ℕ) {x : V} :
    (⁅(cow hL hH (a i) : L), x⁆ = (n : ℂ) • x → (toEnd ℂ L V (f i) ^ n) x = 0 → x = 0) ∧
    (⁅(cow hL hH (a i) : L), x⁆ = (-(n : ℂ)) • x → (toEnd ℂ L V (e i) ^ n) x = 0 → x = 0) := by
  have m : x ∈ locally (V := V) (e i) (f i) := by rw [top]; trivial
  obtain ⟨W, fg, m, s⟩ := m
  exact Opposite.pow_ne_local (E := toEnd ℂ L V (e i)) (F := toEnd ℂ L V (f i))
    (H := toEnd ℂ L V (cow hL hH (a i) : L)) (r1 hL hH hb g i) (r2 hL hH hb g i) (relEF hL hH g i)
    fg (fun z hz => (s z hz).1) (fun z hz => (s z hz).2) n m

include hL hH hb g in
/-- Every weight space has finite dimension. -/
lemma wt_finite {v : V} {l : Dual ℂ H} (hv : IsHighest P v l) (μ : Dual ℂ H) :
    FiniteDimensional ℂ (wt H V μ) := by
  by_cases h : wt H V μ = ⊥
  · rw [h]; infer_instance
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨k, hk, -⟩ := weight_form hL hH hb g hv nx hx
  have := layer_finite (f := f) v k
  refine Submodule.finiteDimensional_of_le (S₂ := layer f v k) fun y hy => ?_
  by_cases ny : y = 0
  · rw [ny]; exact zero_mem _
  obtain ⟨m, hm, my⟩ := weight_form hL hH hb g hv ny hy
  have : k = m := hb.injective (by rw [hk] at hm; exact sub_right_injective hm)
  rw [this]; exact my

omit [DecidableEq ι] in
include hL hH hb in
lemma simple_int (i j : ι) : ∃ w : ℤ, a i (cow hL hH (a j)) = w := by
  obtain ⟨w, hw, -⟩ := reflect hL hH (hb.sub (hb.mem j)) (hb.sub (hb.mem i))
  exact ⟨w, hw⟩

include hL hH hb g in
/-- The weights are integers on the `h_i`. -/
lemma weight_int {v : V} {l : Dual ℂ H} (hv : IsHighest P v l)
    (dom : ∀ i, ∃ m : ℕ, l (cow hL hH (a i)) = m) {μ : Dual ℂ H} (h : wt H V μ ≠ ⊥) (j : ι) :
    ∃ z : ℤ, μ (cow hL hH (a j)) = z := by
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨k, rfl, -⟩ := weight_form hL hH hb g hv nx hx
  obtain ⟨m, hm⟩ := dom j
  choose w hw using fun i => simple_int hL hH hb i j
  refine ⟨m - ∑ i, k i * w i, ?_⟩
  simp [LinearMap.sum_apply, hm, hw]

include hL hH hb g in
/-- `μ` and `s_i μ` have the same multiplicity. -/
theorem multiplicity {v : V} {l : Dual ℂ H} (hv : IsHighest P v l)
    (dom : ∀ i, ∃ m : ℕ, l (cow hL hH (a i)) = m) (i : ι) (μ : Dual ℂ H) :
    finrank ℂ (wt H V (s hL hH (a i) μ)) = finrank ℂ (wt H V μ) := by
  obtain ⟨m, hm⟩ := dom i
  have top := locally_top hL hH hb g hv hm
  have le (μ : Dual ℂ H) : finrank ℂ (wt H V μ) ≤ finrank ℂ (wt H V (s hL hH (a i) μ)) := by
    by_cases h : wt H V μ = ⊥
    · rw [h, finrank_bot]; exact Nat.zero_le _
    obtain ⟨z, hz⟩ := weight_int hL hH hb g hv dom h i
    have := wt_finite hL hH hb g hv (s hL hH (a i) μ)
    rw [s_apply, hz] at this ⊢
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · have maps : ∀ x ∈ wt H V μ, (toEnd ℂ L V (f i) ^ n) x ∈ wt H V (μ - ((n : ℤ) : ℂ) • a i) := by
        intro x hx
        have := chain_wt (g.hf i) hx n
        rw [Opposite.chain_pow] at this
        convert this using 2
        push_cast
        rw [Nat.cast_smul_eq_nsmul, smul_neg]; abel
      refine LinearMap.finrank_le_finrank_of_injective
        (f := (toEnd ℂ L V (f i) ^ n).restrict maps) ?_
      rw [injective_iff_map_eq_zero]
      intro x hx
      refine Subtype.ext ((power_inj hL hH hb g top n).1 ?_ (congrArg Subtype.val hx))
      rw [x.2, hz]; push_cast; rfl
    · have maps : ∀ x ∈ wt H V μ,
          (toEnd ℂ L V (e i) ^ n) x ∈ wt H V (μ - ((-(n : ℤ) : ℤ) : ℂ) • a i) := by
        intro x hx
        have := chain_wt (g.he i) hx n
        rw [Opposite.chain_pow] at this
        convert this using 2
        push_cast
        rw [neg_smul, Nat.cast_smul_eq_nsmul]; abel
      refine LinearMap.finrank_le_finrank_of_injective
        (f := (toEnd ℂ L V (e i) ^ n).restrict maps) ?_
      rw [injective_iff_map_eq_zero]
      intro x hx
      refine Subtype.ext ((power_inj hL hH hb g top n).2 ?_ (congrArg Subtype.val hx))
      rw [x.2, hz]; push_cast; rfl
  refine le_antisymm ((le _).trans_eq ?_) (le μ)
  rw [show s hL hH (a i) (s hL hH (a i) μ) = μ from refl_refl hL hH (a i) μ]
end Irr

end Arche.Lessons.LieStructure.Finiteness
