import Arche.Lessons.Nilpotent.CentralModuloN
import Arche.Lessons.Nilpotent.CommutatorsOfSeriesTerms
import Mathlib.Tactic

/-!
# The lower central series and its factors

`gamma G i` is the lower series numbered from `γ_1 = G`, `rcomm a b = a⁻¹ b⁻¹ a b` and
`cj a g = g⁻¹ a g`.
-/

namespace Arche.Lessons.Nilpotent.LowerSeriesFactors

open Subgroup CommutatorSubgroupBasics CommutatorsOfSeriesTerms

variable {G : Type*} [Group G]

/-- A conjugate of `[a, g]`, for `a` in a normal subgroup `H`, is again such a commutator; so
`[H, G]` is normal. -/
theorem normal_step (H : Subgroup G) (hH : H.Normal) : ⁅H, (⊤ : Subgroup G)⁆.Normal := by
  have le (h : G) : cjSub ⁅H, (⊤ : Subgroup G)⁆ h ≤ ⁅H, (⊤ : Subgroup G)⁆ :=
    cjSub_commutator_le fun a ha g _ => by
      rw [cj_comm]
      exact comm_mem (by simpa [cj] using hH.conj_mem a ha h⁻¹) (mem_top _)
  exact ⟨fun n hn g => by simpa [cj] using cjSub_le_iff.1 (le g⁻¹) n hn⟩

theorem step_le (H : Subgroup G) (hH : H.Normal) : ⁅H, (⊤ : Subgroup G)⁆ ≤ H :=
  commutator_le_iff.2 fun a ha g _ => by
    have := mul_mem (inv_mem ha) (hH.conj_mem a ha g⁻¹)
    simpa [rcomm, mul_assoc] using this

/-- Certifies `grp.nilpotent.lower-central-series.proof-commutators-with-a-normal-subgroup`. -/
theorem commutators_with_a_normal_subgroup (G : Type*) [Group G] :
    -- the recursion that defines the series
    (gamma G 1 = ⊤ ∧ ∀ i, 1 ≤ i → gamma G (i + 1) = ⁅gamma G i, (⊤ : Subgroup G)⁆) ∧
    -- 1
    ((∀ i, 1 ≤ i → (gamma G i).Normal) ∧ gamma G 2 = commutator G ∧
      ∀ i, 1 ≤ i → gamma G (i + 1) ≤ gamma G i) ∧
    -- 2
    (∀ i, 1 ≤ i → (gamma G i).map (QuotientGroup.mk' (gamma G (i + 1))) ≤
      center (G ⧸ gamma G (i + 1))) ∧
    -- 3
    (∀ k, 1 ≤ k → gamma G k = gamma G (k + 1) → ∀ i, k ≤ i → gamma G i = gamma G k) := by
  have normal (i : ℕ) (hi : 1 ≤ i) : (gamma G i).Normal := by
    induction i, hi using Nat.le_induction with
    | base => rw [gamma_one]; infer_instance
    | succ i hi ih => rw [gamma_succ hi]; exact normal_step _ ih
  have le (i : ℕ) (hi : 1 ≤ i) : gamma G (i + 1) ≤ gamma G i := by
    rw [gamma_succ hi]; exact step_le _ (normal i hi)
  refine ⟨⟨gamma_one, fun i => gamma_succ⟩, ⟨normal, rfl, le⟩, fun i hi => ?_, fun k hk e i hi => ?_⟩
  · exact (((CentralModuloN.centralModuloN (gamma G (i + 1))).2 (gamma G i)).2 (le i hi)).2
      (gamma_succ hi).ge
  · induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => rw [gamma_succ (hk.trans hi), ih, ← gamma_succ hk, ← e]

/-! ### The factors -/

/-- The factor `γ_i / γ_{i+1}`. -/
abbrev Factor (G : Type*) [Group G] (i : ℕ) : Type _ :=
  gamma G i ⧸ (gamma G (i + 1)).subgroupOf (gamma G i)

/-- The coset `c γ_{i+1}` of an element `c` of `γ_i`. -/
def coset {i : ℕ} (c : G) (hc : c ∈ gamma G i) : Factor G i := QuotientGroup.mk ⟨c, hc⟩

/-- The left-normed commutator `[x, y_1, …, y_k] = [… [[x, y_1], y_2], …, y_k]`. -/
def leftNormed (x : G) (l : List G) : G := l.foldl rcomm x

theorem coset_surjective {i : ℕ} (q : Factor G i) : ∃ c, ∃ hc : c ∈ gamma G i, coset c hc = q := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨c, hc, rfl⟩

theorem coset_eq_one {i : ℕ} {c : G} (hc : c ∈ gamma G i) :
    coset c hc = 1 ↔ c ∈ gamma G (i + 1) := by
  rw [coset, QuotientGroup.eq_one_iff, mem_subgroupOf]

theorem coset_mul {i : ℕ} {c d : G} (hc : c ∈ gamma G i) (hd : d ∈ gamma G i) :
    coset (c * d) (mul_mem hc hd) = coset c hc * coset d hd := rfl

theorem coset_congr {i : ℕ} {c d : G} (e : c = d) (hc : c ∈ gamma G i) (hd : d ∈ gamma G i) :
    coset c hc = coset d hd := by subst e; rfl

theorem gamma_le {i : ℕ} (hi : 1 ≤ i) : gamma G (i + 1) ≤ gamma G i := by
  rw [gamma_succ hi]; exact commutator_le_left _ _

theorem comm_mem_succ {i : ℕ} (hi : 1 ≤ i) {a : G} (ha : a ∈ gamma G i) (g : G) :
    rcomm a g ∈ gamma G (i + 1) := by
  rw [gamma_succ hi]; exact comm_mem ha (mem_top g)

theorem factor_comm {i : ℕ} (hi : 1 ≤ i) (p q : Factor G i) : p * q = q * p := by
  obtain ⟨c, hc, rfl⟩ := coset_surjective p
  obtain ⟨d, hd, rfl⟩ := coset_surjective q
  have e : c * d = d * c * rcomm c d := by simp [rcomm, mul_assoc]
  have h := comm_mem_succ hi hc d
  rw [← coset_mul, coset_congr e _ (mul_mem (mul_mem hd hc) (gamma_le hi h)),
    coset_mul (mul_mem hd hc) (gamma_le hi h), (coset_eq_one _).2 h, mul_one, coset_mul]

/-- Conjugation does not change a coset. -/
theorem coset_cj {i : ℕ} (hi : 1 ≤ i) {c : G} (hc : c ∈ gamma G i) (g : G)
    (h : cj c g ∈ gamma G i) : coset (cj c g) h = coset c hc := by
  have hr := comm_mem_succ hi hc g
  rw [coset_congr (cj_eq c g) h (mul_mem hc (gamma_le hi hr)), coset_mul hc (gamma_le hi hr),
    (coset_eq_one _).2 hr, mul_one]

theorem cj_mem {i : ℕ} {c : G} (hc : c ∈ gamma G i) (g : G) : cj c g ∈ gamma G i := by
  simpa [cj] using (gamma_normal i).conj_mem c hc g⁻¹

section Pairing

variable {i : ℕ} (hi : 1 ≤ i)

/-- The coset of `[a, g]`. -/
def value (a : gamma G i) (g : G) : Factor G (i + 1) := coset (rcomm a.1 g) (comm_mem_succ hi a.2 g)

theorem value_mul_left (a a' : gamma G i) (g : G) :
    value hi (a * a') g = value hi a g * value hi a' g := by
  have h := comm_mem_succ hi a.2 g
  have h' := comm_mem_succ hi a'.2 g
  change coset (rcomm (a.1 * a'.1) g) _ = _
  rw [coset_congr (comm_mul_left a.1 a'.1 g) _ (mul_mem (cj_mem h a'.1) h'),
    coset_mul (cj_mem h a'.1) h', coset_cj (by omega) h]
  rfl

theorem value_mul_right (a : gamma G i) (g g' : G) :
    value hi a (g * g') = value hi a g * value hi a g' := by
  have h := comm_mem_succ hi a.2 g
  have h' := comm_mem_succ hi a.2 g'
  rw [value, coset_congr (comm_mul_right a.1 g g') _ (mul_mem h' (cj_mem h g')),
    coset_mul h' (cj_mem h g'), coset_cj (by omega) h, factor_comm (by omega)]
  rfl

/-- The value depends on the cosets only: `[γ_{i+1}, G] ≤ γ_{i+2}` and `[γ_i, G'] ≤ γ_{i+2}`. -/
theorem value_congr {a b : gamma G i} {g h : G}
    (hab : a⁻¹ * b ∈ (gamma G (i + 1)).subgroupOf (gamma G i)) (hgh : g⁻¹ * h ∈ commutator G) :
    value hi a g = value hi b h := by
  have left : value hi (a⁻¹ * b) h = 1 :=
    (coset_eq_one _).2 (comm_mem_succ (by omega) (mem_subgroupOf.1 hab) h)
  have right : value hi a (g⁻¹ * h) = 1 :=
    (coset_eq_one _).2 (inductWithThreeSubgroups G i 2 hi (by omega) (comm_mem a.2 hgh))
  calc value hi a g = value hi a (g * (g⁻¹ * h)) := by rw [value_mul_right, right, mul_one]
    _ = value hi (a * (a⁻¹ * b)) h := by rw [value_mul_left, left, mul_one, mul_inv_cancel_left]
    _ = value hi b h := by rw [mul_inv_cancel_left]

/-- The map `β_i` on pairs of cosets. -/
def beta (p : Factor G i) (q : G ⧸ commutator G) : Factor G (i + 1) :=
  Quotient.liftOn₂' p q (value hi) fun _ _ _ _ h h' =>
    value_congr hi (QuotientGroup.leftRel_apply.1 h) (QuotientGroup.leftRel_apply.1 h')

theorem beta_coset {a : G} (ha : a ∈ gamma G i) (g : G) :
    beta hi (coset a ha) (g : G ⧸ commutator G) = coset (rcomm a g) (comm_mem_succ hi ha g) := rfl

theorem beta_mul_left (p p' : Factor G i) (q : G ⧸ commutator G) :
    beta hi (p * p') q = beta hi p q * beta hi p' q := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective p'
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact value_mul_left hi a a' g

theorem beta_mul_right (p : Factor G i) (q q' : G ⧸ commutator G) :
    beta hi p (q * q') = beta hi p q * beta hi p q' := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective q'
  exact value_mul_right hi a g g'

/-- A set of elements of `γ_i` that generates `γ_i` gives cosets that generate the factor. -/
theorem cosets_generate {j : ℕ} {S : Set G} (hS : closure S = gamma G j) (L : Subgroup (Factor G j))
    (h : ∀ c ∈ S, ∀ hc : c ∈ gamma G j, coset c hc ∈ L) : L = ⊤ := by
  refine eq_top_iff.2 fun q _ => ?_
  obtain ⟨c, hc, rfl⟩ := coset_surjective q
  have le : closure S ≤ (L.comap (QuotientGroup.mk' _)).map (gamma G j).subtype := by
    rw [closure_le]
    intro c hcS
    have hc : c ∈ gamma G j := hS ▸ subset_closure hcS
    exact ⟨⟨c, hc⟩, h c hcS hc, rfl⟩
  obtain ⟨d, hd, e⟩ := le (hS ▸ hc)
  obtain rfl : d = ⟨c, hc⟩ := Subtype.ext e
  exact hd

theorem beta_generates : closure (Set.range fun x : Factor G i × (G ⧸ commutator G) =>
    beta hi x.1 x.2) = ⊤ := by
  refine cosets_generate (S := {x | ∃ a ∈ gamma G i, ∃ g ∈ (⊤ : Subgroup G), rcomm a g = x})
    (by rw [gamma_succ hi, CommutatorSubgroupBasics.commutator_eq_closure]) _ ?_
  rintro _ ⟨a, ha, g, -, rfl⟩ _
  exact subset_closure ⟨(coset a ha, (g : G ⧸ commutator G)), rfl⟩

/-- A map that is a homomorphism in each variable takes its values on `⟨P⟩ × ⟨Q⟩` in any subgroup
that contains its values on `P × Q`. -/
theorem beta_mem {P : Set (Factor G i)} {Q : Set (G ⧸ commutator G)} (L : Subgroup (Factor G (i + 1)))
    (h : ∀ p ∈ P, ∀ q ∈ Q, beta hi p q ∈ L) {p : Factor G i} (hp : p ∈ closure P)
    {q : G ⧸ commutator G} (hq : q ∈ closure Q) : beta hi p q ∈ L := by
  let left (q : G ⧸ commutator G) : Factor G i →* Factor G (i + 1) :=
    MonoidHom.mk' (fun p => beta hi p q) fun p p' => beta_mul_left hi p p' q
  let right (p : Factor G i) : G ⧸ commutator G →* Factor G (i + 1) :=
    MonoidHom.mk' (beta hi p) (beta_mul_right hi p)
  have one : ∀ p ∈ P, closure Q ≤ L.comap (right p) := fun p hp =>
    (closure_le _).2 fun q hq => h p hp q hq
  have two : closure P ≤ L.comap (left q) := (closure_le _).2 fun p hp => one p hp hq
  exact two hp

end Pairing

/-- The left-normed commutators `[x_1, …, x_i]` with entries in `X`. -/
def brackets (X : Set G) (i : ℕ) : Set G :=
  {c | ∃ x ∈ X, ∃ l : List G, (∀ y ∈ l, y ∈ X) ∧ l.length + 1 = i ∧ leftNormed x l = c}

theorem brackets_one (X : Set G) : brackets X 1 = X := by
  ext c
  constructor
  · rintro ⟨x, hx, l, -, hl, rfl⟩
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    exact hx
  · exact fun hc => ⟨c, hc, [], by simp, rfl, rfl⟩

theorem brackets_succ {X : Set G} {i : ℕ} {c x : G} (hc : c ∈ brackets X i) (hx : x ∈ X) :
    rcomm c x ∈ brackets X (i + 1) := by
  obtain ⟨y, hy, l, hl, rfl, rfl⟩ := hc
  refine ⟨y, hy, l ++ [x], ?_, by simp, by simp [leftNormed]⟩
  intro z hz
  rcases List.mem_append.1 hz with hz | hz
  · exact hl z hz
  · rwa [List.mem_singleton.1 hz]

theorem leftNormed_mem (x : G) (l : List G) : leftNormed x l ∈ gamma G (l.length + 1) := by
  induction l using List.reverseRecOn with
  | nil => exact mem_top x
  | append_singleton l y ih =>
    rw [leftNormed, List.foldl_append, List.length_append]
    exact comm_mem_succ (by omega) ih y

theorem brackets_mem {X : Set G} {i : ℕ} {c : G} (hc : c ∈ brackets X i) : c ∈ gamma G i := by
  obtain ⟨x, -, l, -, rfl, rfl⟩ := hc
  exact leftNormed_mem x l

/-- Part 2, by induction on `i`. -/
theorem brackets_generate {X : Set G} (hX : closure X = ⊤) (i : ℕ) (hi : 1 ≤ i) :
    closure {q : Factor G i | ∃ c ∈ brackets X i, ∃ hc : c ∈ gamma G i, coset c hc = q} = ⊤ := by
  induction i, hi using Nat.le_induction with
  | base =>
    refine cosets_generate (S := X) (hX.trans gamma_one.symm) _ fun c hc h => ?_
    exact subset_closure ⟨c, (brackets_one X).symm ▸ hc, h, rfl⟩
  | succ i hi ih =>
    have hQ : closure (QuotientGroup.mk' (commutator G) '' X) = ⊤ := by
      rw [← MonoidHom.map_closure, hX, map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
    rw [eq_top_iff, ← beta_generates hi, closure_le]
    rintro _ ⟨⟨p, q⟩, rfl⟩
    refine beta_mem hi _ ?_ (ih ▸ mem_top p) (hQ ▸ mem_top q)
    rintro _ ⟨c, hc, hc', rfl⟩ _ ⟨x, hx, rfl⟩
    exact subset_closure ⟨rcomm c x, brackets_succ hc hx, comm_mem_succ hi hc' x, rfl⟩

/-- Certifies
`grp.nilpotent.lower-factors-from-generators.proof-commutators-are-bilinear-modulo-the-next-term`. -/
theorem bilinear_modulo_the_next_term (G : Type*) [Group G] (i : ℕ) (hi : 1 ≤ i) :
    -- the factor is central, and abelian
    ((gamma G i).map (QuotientGroup.mk' (gamma G (i + 1))) ≤ center (G ⧸ gamma G (i + 1)) ∧
      ∀ p q : Factor G i, p * q = q * p) ∧
    -- 1
    (∃ β : Factor G i → G ⧸ commutator G → Factor G (i + 1),
      (∀ (a : G) (ha : a ∈ gamma G i) (g : G), ∃ h : rcomm a g ∈ gamma G (i + 1),
        β (coset a ha) (g : G ⧸ commutator G) = coset (rcomm a g) h) ∧
      (∀ p p' q, β (p * p') q = β p q * β p' q) ∧
      (∀ p q q', β p (q * q') = β p q * β p q') ∧
      closure {r | ∃ p q, β p q = r} = ⊤) ∧
    -- 2
    (∀ X : Set G, closure X = ⊤ →
      (∀ c ∈ brackets X i, c ∈ gamma G i) ∧
      closure {q : Factor G i | ∃ c ∈ brackets X i, ∃ hc : c ∈ gamma G i, coset c hc = q} = ⊤) := by
  refine ⟨⟨(commutators_with_a_normal_subgroup G).2.2.1 i hi, factor_comm hi⟩,
    ⟨beta hi, fun a ha g => ⟨comm_mem_succ hi ha g, beta_coset hi ha g⟩, beta_mul_left hi,
      beta_mul_right hi, ?_⟩, fun X hX => ⟨fun c => brackets_mem, brackets_generate hX i hi⟩⟩
  rw [← beta_generates hi]
  congr 1
  ext r
  simp

end Arche.Lessons.Nilpotent.LowerSeriesFactors
