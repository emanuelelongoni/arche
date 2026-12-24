import Arche.Lessons.Blocks.Shared

/-! Steps 1 to 3 of the proof of Brauer's first main theorem: the Brauer map, its values on traces,
and the blocks with the defect group `D`. The map `br D` is regarded as a map from `K[G]` to the
elements of `K[G]` that are supported in `C_G(D)`. -/

namespace Arche.Lessons.Blocks.BrauerMap

open MonoidAlgebra Shared
open scoped Pointwise
noncomputable section
attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] {G : Type*} [Group G]

/-- The elements of `K[G]` that are supported in `C_G(D)`, that is, `K[C_G(D)]`. -/
def Supp (D : Subgroup G) (a : K[G]) : Prop :=
  ∀ x, a.coeff x ≠ 0 → x ∈ Subgroup.centralizer (D : Set G)

/-- `Br(a) = ∑_{g ∈ C_G(D)} a_g g`. -/
def br (D : Subgroup G) : K[G] →ₗ[K] K[G] where
  toFun a := ofCoeff (a.coeff.filter (· ∈ Subgroup.centralizer (D : Set G)))
  map_add' a b := by ext x; simp [Finsupp.filter_apply]
  map_smul' c a := by ext x; simp [Finsupp.filter_apply]

theorem coeff_br (D : Subgroup G) (a : K[G]) (x : G) :
    (br D a).coeff x = if x ∈ Subgroup.centralizer (D : Set G) then a.coeff x else 0 := by
  simp [br, Finsupp.filter_apply]

theorem br_supp (D : Subgroup G) (a : K[G]) : Supp D (br D a) := fun x h => by
  rw [coeff_br] at h; by_contra n; simp [n] at h

theorem br_of_supp {D : Subgroup G} {a : K[G]} (h : Supp D a) : br D a = a := by
  ext x; rw [coeff_br]; split_ifs with c
  · rfl
  · by_contra n; exact c (h x (Ne.symm n))

theorem mem_cent {D : Subgroup G} {x : G} :
    x ∈ Subgroup.centralizer (D : Set G) ↔ ∀ d ∈ D, d⁻¹ * x * d = x := by
  rw [Subgroup.mem_centralizer_iff]
  refine forall₂_congr fun d _ => ?_
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]

/-- `N_G(D)` normalises `C_G(D)`. -/
theorem conj_mem_cent {D : Subgroup G} {g x : G} (hg : g ∈ Subgroup.normalizer (D : Set G))
    (hx : g⁻¹ * x * g ∈ Subgroup.centralizer (D : Set G)) : x ∈ Subgroup.centralizer (D : Set G) := by
  rw [mem_cent] at *
  intro d hd
  have := hx (g⁻¹ * d * g) (by
    have := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hg) d).1 hd
    simpa using this)
  have e : g * ((g⁻¹ * d * g)⁻¹ * (g⁻¹ * x * g) * (g⁻¹ * d * g)) * g⁻¹ = d⁻¹ * x * d := by group
  rw [← e, this]; group

theorem cj_supp {D : Subgroup G} {g : G} (hg : g ∈ Subgroup.normalizer (D : Set G)) {a : K[G]}
    (h : Supp D a) : Supp D (cj g a) := fun x hx => by
  rw [coeff_cj] at hx; exact conj_mem_cent hg (h _ hx)

/-- `Br(g a g⁻¹) = g Br(a) g⁻¹` for `g ∈ N`. -/
theorem br_cj {D : Subgroup G} {g : G} (hg : g ∈ Subgroup.normalizer (D : Set G)) (a : K[G]) :
    br D (cj g a) = cj g (br D a) := by
  ext x
  rw [coeff_br, coeff_cj, coeff_cj, coeff_br]
  have : g⁻¹ * x * g ∈ Subgroup.centralizer (D : Set G) ↔ x ∈ Subgroup.centralizer (D : Set G) :=
    ⟨conj_mem_cent hg, fun h => conj_mem_cent (Subgroup.inv_mem _ hg) (by simpa [mul_assoc] using h)⟩
  simp [this]

/-- Only the orbits of length `1` count: the length of an orbit of a `p`-group is a power of `p`. -/
theorem sum_fixed (p : ℕ) [Fact p.Prime] [CharP K p] {P X : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) [MulAction P X] [Fintype X] (f : X → K) (hf : ∀ (g : P) x, f (g • x) = f x) :
    ∑ x, f x = ∑ x ∈ Finset.univ.filter (fun x => ∀ g : P, g • x = x), f x := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => ∀ g : P, g • x = x), add_eq_left]
  let _ : Fintype (Quotient (MulAction.orbitRel P X)) := Fintype.ofFinite _
  rw [← Finset.sum_fiberwise _ (Quotient.mk (MulAction.orbitRel P X))]
  refine Finset.sum_eq_zero fun ω _ => ?_
  induction ω using Quotient.inductionOn with | h x =>
  have e (y : X) : Quotient.mk (MulAction.orbitRel P X) y = Quotient.mk _ x ↔
      y ∈ MulAction.orbit P x := Quotient.eq
  by_cases hx : ∀ g : P, g • x = x
  · refine Finset.sum_eq_zero fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e] at hy
    obtain ⟨g, rfl⟩ := hy.2
    exact absurd (fun h => by change h • g • x = g • x; rw [smul_smul, hx, hx]) hy.1
  · have es : (Finset.univ.filter fun x => ¬ ∀ g : P, g • x = x).filter
        (fun y => Quotient.mk (MulAction.orbitRel P X) y = Quotient.mk _ x) =
        Finset.univ.filter (· ∈ MulAction.orbit P x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, and_iff_right_iff_imp]
      rintro ⟨g, rfl⟩ h
      refine hx fun k => ?_
      have := h (g * k * g⁻¹)
      simpa [mul_smul] using this
    rw [es, Finset.sum_congr rfl (g := fun _ => f x), Finset.sum_const, nsmul_eq_mul]
    · obtain ⟨n, hn⟩ := hP.card_orbit x
      have hc : (Finset.univ.filter (· ∈ MulAction.orbit P x)).card = p ^ n := by
        rw [← hn, ← Nat.card_eq_finsetCard]
        exact Nat.card_congr (Equiv.subtypeEquivRight (by simp))
      rcases n with _ | n
      · exfalso
        rw [pow_zero] at hn
        have := (Nat.card_eq_one_iff_unique.1 hn).1
        exact hx fun g => congrArg Subtype.val
          (Subsingleton.elim (⟨g • x, g, rfl⟩ : MulAction.orbit P x) ⟨x, 1, one_smul _ _⟩)
      · rw [hc, pow_succ, Nat.cast_mul, CharP.cast_eq_zero K p, mul_zero, zero_mul]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨g, rfl⟩ := hy
      exact hf g x

omit [Group G] in
theorem coeff_sum' {ι : Type*} (s : Finset ι) (f : ι → K[G]) (z : G) :
    (∑ i ∈ s, f i).coeff z = ∑ i ∈ s, (f i).coeff z := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s h ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

variable [Finite G]

omit [Finite G] in
theorem coeff_mul_sum [Fintype G] (a b : K[G]) (z : G) :
    (a * b).coeff z = ∑ g, a.coeff g * b.coeff (g⁻¹ * z) := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]

/-- Step 1. `Br(aa') = Br(a)Br(a')` for `a, a' ∈ A^D`. -/
theorem br_mul (p : ℕ) [Fact p.Prime] [CharP K p] {D : Subgroup G} (hD : IsPGroup p D) {a b : K[G]}
    (ha : Fixed D a) (hb : Fixed D b) : br D (a * b) = br D a * br D b := by
  let _ : Fintype G := Fintype.ofFinite G
  ext z
  rw [coeff_br, coeff_mul_sum, coeff_mul_sum]
  split_ifs with hz
  · let _ : MulAction D G := MulAction.compHom G (MulAut.conj.comp D.subtype)
    have act (d : D) (g : G) : d • g = d * g * (d : G)⁻¹ := rfl
    have inv {a : K[G]} (ha : Fixed D a) (d : D) (g : G) : a.coeff (d * g * (d : G)⁻¹) = a.coeff g := by
      conv_lhs => rw [← ha d d.2, coeff_cj]
      congr 1; group
    rw [sum_fixed p hD (fun g => a.coeff g * b.coeff (g⁻¹ * z)) (fun d g => ?_), Finset.sum_filter]
    · refine Finset.sum_congr rfl fun g _ => ?_
      have hg : (∀ d : D, d • g = g) ↔ g ∈ Subgroup.centralizer (D : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        simp only [Subtype.forall, act, mul_inv_eq_iff_eq_mul]; rfl
      rw [coeff_br, coeff_br]
      by_cases h : g ∈ Subgroup.centralizer (D : Set G)
      · rw [ite_eq_left (hg.2 h), ite_eq_left h, ite_eq_left (Subgroup.mul_mem _ (Subgroup.inv_mem _ h) hz)]
      · rw [ite_eq_right (mt hg.1 h), ite_eq_right h, zero_mul]
    · have e : ((d • g)⁻¹ * z : G) = d * (g⁻¹ * z) * (d : G)⁻¹ := by
        have := Subgroup.mem_centralizer_iff.1 hz _ (D.inv_mem d.2)
        rw [act]
        calc _ = (d : G) * g⁻¹ * ((d : G)⁻¹ * z) := by group
          _ = _ := by rw [this]; group
      rw [e, act, inv ha, inv hb]
  · symm
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [coeff_br, coeff_br]
    by_cases h : g ∈ Subgroup.centralizer (D : Set G)
    · have : g⁻¹ * z ∉ Subgroup.centralizer (D : Set G) := fun h' =>
        hz (by simpa using Subgroup.mul_mem _ h h')
      rw [ite_eq_right this, mul_zero]
    · rw [ite_eq_right h, zero_mul]

/-- The coefficient of `Tr_Q^G(a)` at an element of `C_G(D)` is a sum over the cosets `gQ` that are
fixed by `D`: the orbits of `D` of length `> 1` contribute `0`. -/
theorem coeff_tr (p : ℕ) [Fact p.Prime] [CharP K p] {D : Subgroup G} (hD : IsPGroup p D)
    {Q : Subgroup G} {a : K[G]} (ha : Fixed Q a) {z : G}
    (hz : z ∈ Subgroup.centralizer (D : Set G)) : (tr Q ⊤ a).coeff z =
      ∑ x ∈ Finset.univ.filter (fun x : G ⧸ Q => ∀ d : D, d • x = x), (cj x.out a).coeff z := by
  rw [tr, cosets_top, coeff_sum']
  refine sum_fixed p hD _ fun d x => ?_
  induction x using QuotientGroup.induction_on with | H g =>
  have e : (cj (d • (g : G ⧸ Q)).out a) = cj (d : G) (cj g a) := by
    rw [cj_cj]; exact cj_out ha (d * g)
  rw [e, coeff_cj, mem_cent.1 hz d d.2, cj_out ha]

/-- Step 1. `Br` is `0` on the traces from proper subgroups of `D`. -/
theorem br_tr_proper (p : ℕ) [Fact p.Prime] [CharP K p] {D Q : Subgroup G} (hD : IsPGroup p D)
    (l : Q < D) {a : K[G]} (ha : Fixed Q a) : br D (tr Q D a) = 0 := by
  ext z
  rw [coeff_br, coeff_zero, zero_apply]
  split_ifs with hz
  · have : (tr Q D a).coeff z = ((cosets Q D).card : K) * a.coeff z := by
      rw [tr, coeff_sum', Finset.sum_congr rfl (g := fun _ => a.coeff z),
        Finset.sum_const, nsmul_eq_mul]
      intro x hx
      obtain ⟨d, hd, rfl⟩ := mem_cosets.1 hx
      rw [cj_out ha, coeff_cj, mem_cent.1 hz d hd]
    rw [this, card_cosets]
    obtain ⟨n, hn⟩ := (hD.index (Q.subgroupOf D))
    have n0 : n ≠ 0 := by
      rintro rfl
      rw [pow_zero, Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top] at hn
      exact absurd hn (not_le_of_gt l)
    rw [Subgroup.relIndex, hn, Nat.cast_pow, CharP.cast_eq_zero, zero_pow n0, zero_mul]
  · rfl

/-- Step 2. If `|Q| < |D|`, then `Br` is `0` on `A_Q^G`. -/
theorem br_tr_small (p : ℕ) [Fact p.Prime] [CharP K p] {D Q : Subgroup G} (hD : IsPGroup p D)
    (l : Nat.card Q < Nat.card D) {a : K[G]} (ha : Fixed Q a) : br D (tr Q ⊤ a) = 0 := by
  ext z
  rw [coeff_br, coeff_zero, zero_apply]
  split_ifs with hz
  · rw [coeff_tr p hD ha hz]
    refine Finset.sum_eq_zero fun x hx => ?_
    exfalso
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    induction x using QuotientGroup.induction_on with | H g =>
    have : D ≤ MulAut.conj g • Q := fun d hd => smul_coset_eq.1 (hx ⟨d, hd⟩)
    have := Subgroup.card_le_of_le this
    rw [← Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) Q).toEquiv] at this
    omega
  · rfl

/-- The cosets `gD` that are fixed by `D` are those with `g ∈ N_G(D)`. -/
theorem fixed_cosets (D : Subgroup G) :
    Finset.univ.filter (fun x : G ⧸ D => ∀ d : D, d • x = x) =
      cosets D (Subgroup.normalizer (D : Set G)) := by
  ext x
  rw [mem_cosets]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    induction x using QuotientGroup.induction_on with | H g =>
    have l : D ≤ MulAut.conj g • D := fun d hd => smul_coset_eq.1 (h ⟨d, hd⟩)
    have e : D = MulAut.conj g • D := Subgroup.eq_of_le_of_card_ge l
      (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) D).toEquiv).ge
    refine ⟨g, ?_, rfl⟩
    refine (Subgroup.normalizer (D : Set G)).inv_mem_iff.1 (Subgroup.mem_normalizer_iff.2 fun h => ?_)
    rw [inv_inv, ← mem_conj (Q := D), ← e]
  · rintro ⟨g, hg, rfl⟩ d
    refine smul_coset_eq.2 (mem_conj.2 ?_)
    simpa using (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hg) d).1 d.2

theorem tr_supp {D : Subgroup G} {a : K[G]} (ha : Fixed D a) (h : Supp D a) :
    Supp D (tr D (Subgroup.normalizer (D : Set G)) a) := by
  intro z hz
  by_contra n
  apply hz
  rw [tr, coeff_sum']
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := mem_cosets.1 hx
  rw [cj_out ha]
  by_contra m
  exact n (cj_supp hg h z m)

omit [Finite G] in
theorem br_fixed {D H : Subgroup G} (l : H ≤ Subgroup.normalizer (D : Set G)) {a : K[G]}
    (ha : Fixed H a) : Fixed H (br D a) := fun h hh => by rw [← br_cj (l hh), ha h hh]

/-- Step 2. `Br(Tr_D^G(a)) = Tr_D^N(Br(a))`. -/
theorem br_tr (p : ℕ) [Fact p.Prime] [CharP K p] {D : Subgroup G} (hD : IsPGroup p D)
    {a : K[G]} (ha : Fixed D a) :
    br D (tr D ⊤ a) = tr D (Subgroup.normalizer (D : Set G)) (br D a) := by
  have hb := br_fixed (D := D) Subgroup.le_normalizer ha
  ext z
  rw [coeff_br]
  split_ifs with hz
  · rw [coeff_tr p hD ha hz, fixed_cosets, tr, coeff_sum']
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨g, hg, rfl⟩ := mem_cosets.1 hx
    rw [cj_out ha, cj_out hb, ← br_cj hg, coeff_br, ite_eq_left hz]
  · by_contra n
    exact hz (tr_supp hb (br_supp D a) z (Ne.symm n))

/-! ### Step 3 -/

/-- The sum over the orbit of `x` under `D`, times `c`, is a trace from `C_D(x)`. -/
theorem coeff_orbit {D : Subgroup G} (x : G) (c : K) (g : G) :
    (tr (D ⊓ Subgroup.centralizer {x}) D (single x c)).coeff g =
      if ∃ d ∈ D, d * x * d⁻¹ = g then c else 0 := by
  have hf : Fixed (D ⊓ Subgroup.centralizer {x}) (single x c : K[G]) := by
    intro h hh
    rw [cj_single]; congr 1
    rw [mul_inv_eq_iff_eq_mul]; exact (Subgroup.mem_centralizer_singleton_iff.1 hh.2)
  split_ifs with h
  · obtain ⟨d, hd, rfl⟩ := h
    have e := tr_fixed (H := D) hf d⁻¹ (D.inv_mem hd)
    have e' := coeff_cj d⁻¹ (tr (D ⊓ Subgroup.centralizer {x}) D (single x c : K[G])) x
    rw [e, inv_inv] at e'
    rw [← e', tr, coeff_sum']
    rw [Finset.sum_eq_single ((1 : G) : G ⧸ (D ⊓ Subgroup.centralizer {x}))]
    · rw [cj_out hf, cj_one]; simp
    · intro y hy ne
      obtain ⟨k, hk, rfl⟩ := mem_cosets.1 hy
      rw [cj_out hf, cj_single, coeff_single, Finsupp.single_apply, ite_eq_right]
      intro e
      refine ne (QuotientGroup.eq.2 ?_)
      rw [mul_one, Subgroup.inv_mem_iff]
      exact ⟨hk, Subgroup.mem_centralizer_singleton_iff.2 (mul_inv_eq_iff_eq_mul.1 e.symm)⟩
    · intro h; exact absurd (mem_cosets.2 ⟨1, D.one_mem, rfl⟩) h
  · rw [tr, coeff_sum']
    refine Finset.sum_eq_zero fun y hy => ?_
    obtain ⟨k, hk, rfl⟩ := mem_cosets.1 hy
    rw [cj_out hf, cj_single, coeff_single, Finsupp.single_apply, ite_eq_right]
    exact fun e => h ⟨k, hk, e.symm⟩

/-- The sum `J` of the ideals `A_Q^G` with `Q ⊊ D`. -/
def J (K : Type*) [Field K] (D : Subgroup G) : Ideal (Subalgebra.center K K[G]) :=
  ⨆ Q ∈ (Set.toFinite {Q : Subgroup G | Q < D}).toFinset, I K Q

/-- An element of `A^D` without coefficients in `C_G(D)` is a sum of multiples of the elements
`Tr_{C_D(x)}^D(x)` with `x ∉ C_G(D)`, so its trace lies in `J`. -/
theorem tr_mem_J {D : Subgroup G} : ∀ (n : ℕ) (a : K[G]), a.coeff.support.card = n → Fixed D a →
    br D a = 0 → ∃ z ∈ J K D, (z : K[G]) = tr D ⊤ a := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro a hn ha h0
  by_cases h : a = 0
  · exact ⟨0, zero_mem _, by simp [h, tr]⟩
  obtain ⟨x, hx⟩ : ∃ x, a.coeff x ≠ 0 := by
    by_contra hc; push Not at hc; exact h (by ext x; simp [hc x])
  have hxC : x ∉ Subgroup.centralizer (D : Set G) := fun m => hx (by
    have := coeff_br D a x
    rw [h0, ite_eq_left m] at this; exact this.symm)
  let E := D ⊓ Subgroup.centralizer {x}
  have hE : E < D := by
    refine lt_of_le_of_ne inf_le_left fun e => hxC ?_
    rw [Subgroup.mem_centralizer_iff]
    exact fun d hd => Subgroup.mem_centralizer_singleton_iff.1 ((inf_eq_left.1 e) hd)
  have hf : Fixed E (single x (a.coeff x) : K[G]) := by
    intro h hh
    rw [cj_single]; congr 1
    rw [mul_inv_eq_iff_eq_mul]; exact (Subgroup.mem_centralizer_singleton_iff.1 hh.2)
  let t := tr E D (single x (a.coeff x))
  have ht : Fixed D t := tr_fixed hf
  have orb (d) (hd : d ∈ D) : a.coeff (d * x * d⁻¹) = a.coeff x := by
    conv_lhs => rw [← ha d hd, coeff_cj]
    congr 1; group
  have hc (g : G) : (a - t).coeff g = if ∃ d ∈ D, d * x * d⁻¹ = g then 0 else a.coeff g := by
    rw [coeff_sub_apply, coeff_orbit]
    split_ifs with h
    · obtain ⟨d, hd, rfl⟩ := h; rw [orb d hd, sub_self]
    · rw [sub_zero]
  obtain ⟨z, hz, ez⟩ := ih _ (by
    rw [← hn]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨x, ?_, ?_⟩)
    · intro g hg
      rw [Finsupp.mem_support_iff, hc] at hg
      rw [Finsupp.mem_support_iff]
      split_ifs at hg with h
      · exact absurd rfl hg
      · exact hg
    · exact Finsupp.mem_support_iff.2 hx
    · rw [Finsupp.mem_support_iff, hc, ite_eq_left ⟨1, D.one_mem, by simp⟩]; simp) (a - t) rfl
    (fun d hd => by rw [map_sub, ha d hd, ht d hd]) (by
      ext g
      rw [coeff_br, hc]
      have := coeff_br D a g
      rw [h0] at this
      split_ifs with h1 h2
      · rfl
      · rw [ite_eq_left h1] at this; exact this.symm
      · rfl)
  let w : Subalgebra.center K K[G] := ⟨tr E ⊤ (single x (a.coeff x)), fixed_top.1 (tr_fixed hf)⟩
  refine ⟨z + w, add_mem hz (Submodule.mem_iSup_of_mem E (Submodule.mem_iSup_of_mem
    ((Set.Finite.mem_toFinset _).2 hE) ⟨_, hf, rfl⟩)), ?_⟩
  change (z : K[G]) + tr E ⊤ _ = _
  rw [ez, ← tr_tr inf_le_left le_top hf, ← tr_add, sub_add_cancel]

/-- Step 3. A block `b` has the defect group `D` if and only if `b ∈ I` and `Br(b) ≠ 0`. -/
theorem defect_iff (p : ℕ) [Fact p.Prime] [CharP K p] {D : Subgroup G} (hD : IsPGroup p D)
    {b : Subalgebra.center K K[G]} (hb : Primitive b) :
    (b ∈ I K D ∧ ∀ E : Subgroup G, E < D → b ∉ I K E) ↔ b ∈ I K D ∧ br D (b : K[G]) ≠ 0 := by
  have small (E : Subgroup G) (hE : E < D) (z : Subalgebra.center K K[G]) (hz : z ∈ I K E) :
      br D (z : K[G]) = 0 := by
    obtain ⟨a, ha, ea⟩ := hz
    rw [← ea]
    exact br_tr_small p hD (Set.Finite.card_lt_card (Set.toFinite _) hE) ha
  refine and_congr_right fun hI => ⟨fun hm h0 => ?_, fun h E hE hbE => h (small E hE b hbE)⟩
  obtain ⟨a, ha, ea⟩ := hI
  have hba := br_fixed (D := D) Subgroup.le_normalizer ha
  -- `b = y + w`, with `y ∈ J` and `w` supported on the conjugates of elements of `C_G(D)`
  obtain ⟨y, hy, ey⟩ := tr_mem_J (D := D) _ (a - br D a) rfl
    (fun d hd => by rw [map_sub, ha d hd, hba d hd])
    (by rw [map_sub, br_of_supp (br_supp D a), sub_self])
  let w := tr D ⊤ (br D a)
  have e : (b : K[G]) = y + w := by rw [ey, ← tr_add, sub_add_cancel, ea]
  have y0 : br D (y : K[G]) = 0 := by
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hy
    rw [← hμ, AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Finset.sum_eq_zero fun E hE => small E ((Set.Finite.mem_toFinset _).1 hE) _ (μ E).2
  have w0 : br D w = 0 := by rw [e, map_add, y0, zero_add] at h0; exact h0
  have : w = 0 := by
    ext g
    by_contra n
    have : ∃ k, k⁻¹ * g * k ∈ Subgroup.centralizer (D : Set G) := by
      by_contra hc
      push Not at hc
      apply n
      change (tr D ⊤ (br D a)).coeff g = 0
      rw [tr, coeff_sum']
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [coeff_cj, coeff_br, ite_eq_right (hc _)]
    obtain ⟨k, hk⟩ := this
    have h1 := coeff_br D w (k⁻¹ * g * k)
    rw [w0, ite_eq_left hk, ← coeff_cj k w g, show cj k w = w from tr_fixed hba k trivial] at h1
    exact n h1.symm
  have : b = y := Subtype.ext (by rw [e, this, add_zero])
  obtain ⟨E, hE, hbE⟩ := hb.mem_of_mem_sum _ _ (this ▸ hy)
  exact hm E ((Set.Finite.mem_toFinset _).1 hE) hbE

end
end Arche.Lessons.Blocks.BrauerMap
