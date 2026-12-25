import Arche.Developments.SettlingDown.Claim1
import Arche.Developments.SettlingDown.Claim4
import Arche.Lessons.First.W4Topology.ExtendFromDense

set_option autoImplicit false

namespace Arche.Developments.SettlingDown.Claim6

/-!
Certificate for the claim `m6` of `dev.top.filters.extend.settling-down`: the note "Fill the gaps
once, and for all maps".

The completion of the integers is built by hand, as the third part of the problem "All remainders at
once" describes it: a point is a choice of remainders that fit together. Mathlib's completions are
not used.
-/

open Set Topology Arche.Lessons.First.W4Topology
open Neighbourhoods Uniformities Entourages

/-- A part `D` is dense if it meets every non-empty open set. -/
def Dense {X : Type*} (𝒰 : Uniformity X) (D : Set X) : Prop :=
  ∀ U, IsOpen[𝒰.top] U → U.Nonempty → ∃ d ∈ D, d ∈ U

/-- The restriction of a uniformly continuous map to a part is uniformly continuous. -/
theorem ucont_restrict {X Z : Type*} {𝒰 : Uniformity X} {𝒱 : Uniformity Z} (D : Set X) {F : X → Z}
    (hF : UCont 𝒰 𝒱 F) : UCont (restrict 𝒰 D) 𝒱 fun d : D => F d :=
  fun E hE => ⟨_, hF E hE, rfl⟩

/-- Restriction to a dense part, from uniformly continuous maps to uniformly continuous maps. -/
def restriction {X Z : Type*} (𝒰 : Uniformity X) (𝒱 : Uniformity Z) (D : Set X)
    (F : {F : X → Z // UCont 𝒰 𝒱 F}) : {f : D → Z // UCont (restrict 𝒰 D) 𝒱 f} :=
  ⟨fun d => F.1 d, ucont_restrict D F.2⟩

theorem restriction_bijective {X Z : Type*} (𝒰 : Uniformity X) (𝒱 : Uniformity Z) (D : Set X)
    (hD : Dense 𝒰 D) (hc : Complete 𝒱) (hT : @T2Space Z 𝒱.top) :
    Function.Bijective (restriction 𝒰 𝒱 D) := by
  constructor
  · intro F G h
    obtain ⟨_, _, hu⟩ := (ExtendFromDense.extend 𝒰 𝒱 D hD hc hT _ (restriction 𝒰 𝒱 D G).2).1
    exact Subtype.ext ((hu F.1 ⟨F.2.continuous, fun d => congrFun (congrArg Subtype.val h) d⟩).trans
      (hu G.1 ⟨G.2.continuous, fun _ => rfl⟩).symm)
  · intro f
    obtain ⟨⟨F, hF, _⟩, h, _⟩ := ExtendFromDense.extend 𝒰 𝒱 D hD hc hT f.1 f.2
    exact ⟨⟨F, h F hF.1 hF.2⟩, Subtype.ext (funext hF.2)⟩

/-- The closeness that `D` gets as a part of `X` by way of `i`. -/
def Induced {D X : Type*} (𝒰 : Uniformity X) (i : D → X) (S : Set (D × D)) : Prop :=
  ∃ E ∈ 𝒰.ent, S = {p | (i p.1, i p.2) ∈ E}

/-- One direction of the isomorphism: a uniformly continuous map that leaves `D` where it is. -/
theorem exists_map {D X X' : Type*} {𝒰 : Uniformity X} {𝒰' : Uniformity X'} {i : D → X}
    {i' : D → X'} (hi : Function.Injective i) (hd : Dense 𝒰 (range i)) (hc : Complete 𝒰')
    (hT : @T2Space X' 𝒰'.top) (h : ∀ S, Induced 𝒰' i' S → Induced 𝒰 i S) :
    ∃ F : X → X', UCont 𝒰 𝒰' F ∧ ∀ d, F (i d) = i' d := by
  let e := Equiv.ofInjective i hi
  have he : ∀ x : range i, i (e.symm x) = x := fun x => congrArg Subtype.val (e.apply_symm_apply x)
  have hf : UCont (restrict 𝒰 (range i)) 𝒰' fun x => i' (e.symm x) := by
    intro E hE
    obtain ⟨A, hA, hAE⟩ := h _ ⟨E, hE, rfl⟩
    refine ⟨A, hA, ?_⟩
    ext p
    have : (e.symm p.1, e.symm p.2) ∈ {p : D × D | (i' p.1, i' p.2) ∈ E} ↔
      (e.symm p.1, e.symm p.2) ∈ {p : D × D | (i p.1, i p.2) ∈ A} := by rw [hAE]
    simp only [mem_ofPred_eq, he] at this
    exact this
  obtain ⟨F, hF⟩ := (restriction_bijective 𝒰 𝒰' _ hd hc hT).2 ⟨_, hf⟩
  refine ⟨F.1, F.2, fun d => ?_⟩
  have := congrFun (congrArg Subtype.val hF) (e d)
  simpa [restriction, e] using this

/-- Continuous maps into a Hausdorff space that agree on a dense part are equal. -/
theorem eq_of_agree {D X Z : Type*} {𝒰 : Uniformity X} {𝒱 : Uniformity Z} {i : D → X}
    (hd : Dense 𝒰 (range i)) (hT : @T2Space Z 𝒱.top) {F G : X → Z} (hF : UCont 𝒰 𝒱 F)
    (hG : UCont 𝒰 𝒱 G) (h : ∀ d, F (i d) = G (i d)) : F = G := by
  let := 𝒰.top
  let := 𝒱.top
  have := hT
  refine Diagonals.eq_of_agree hF.continuous hG.continuous hd ?_
  rintro _ ⟨d, rfl⟩
  exact h d

theorem ucont_id {X : Type*} (𝒰 : Uniformity X) : UCont 𝒰 𝒰 id := fun _ hE => hE

theorem ucont_comp {X Y Z : Type*} {𝒰 : Uniformity X} {𝒱 : Uniformity Y} {𝒲 : Uniformity Z}
    {G : Y → Z} {F : X → Y} (hG : UCont 𝒱 𝒲 G) (hF : UCont 𝒰 𝒱 F) : UCont 𝒰 𝒲 (G ∘ F) :=
  fun E hE => hF _ (hG E hE)

/-- Two completions of `D` have exactly one isomorphism that leaves the points of `D` fixed. -/
theorem unique_completion {D X X' : Type*} {𝒰 : Uniformity X} {𝒰' : Uniformity X'} {i : D → X}
    {i' : D → X'} (hi : Function.Injective i) (hi' : Function.Injective i')
    (hd : Dense 𝒰 (range i)) (hd' : Dense 𝒰' (range i')) (hc : Complete 𝒰) (hc' : Complete 𝒰')
    (hT : @T2Space X 𝒰.top) (hT' : @T2Space X' 𝒰'.top)
    (h : ∀ S, Induced 𝒰 i S ↔ Induced 𝒰' i' S) :
    ∃! e : X ≃ X', (UCont 𝒰 𝒰' e ∧ UCont 𝒰' 𝒰 e.symm) ∧ ∀ d, e (i d) = i' d := by
  obtain ⟨F, hF, hFi⟩ := exists_map hi hd hc' hT' fun S => (h S).2
  obtain ⟨G, hG, hGi⟩ := exists_map hi' hd' hc hT fun S => (h S).1
  have h1 : G ∘ F = id := eq_of_agree hd hT (ucont_comp hG hF) (ucont_id _) fun d => by
    simp [hFi, hGi]
  have h2 : F ∘ G = id := eq_of_agree hd' hT' (ucont_comp hF hG) (ucont_id _) fun d => by
    simp [hFi, hGi]
  refine ⟨⟨F, G, congrFun h1, congrFun h2⟩, ⟨⟨hF, hG⟩, hFi⟩, fun e he => ?_⟩
  exact Equiv.ext (congrFun (eq_of_agree hd hT' he.1.1 hF fun d => (he.2 d).trans (hFi d).symm))

/-! ### The integers with `k`-closeness -/

/-- The remainders `r k`, one for each `k ≥ 1`, fit together. -/
def Fit (r : ℕ+ → ℤ) : Prop :=
  (∀ k, 0 ≤ r k ∧ r k < k) ∧ ∀ k l : ℕ+, (k : ℤ) ∣ r (k * l) - r k

/-- The completion: all choices of remainders that fit together. -/
def K : Type := {r : ℕ+ → ℤ // Fit r}

theorem K.coord (r : K) (k l : ℕ+) : r.1 (k * l) % k = r.1 k :=
  (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (r.2.2 k l))).trans
    (Int.emod_eq_of_lt (r.2.1 k).1 (r.2.1 k).2)

/-- Two points are `k`-close if they have the same remainder `r k`. -/
def degree (k : ℕ+) : Set (K × K) := {p | p.1.1 k = p.2.1 k}

/-- The uniformity of the completion. -/
def closeness : Uniformity K :=
  Claim2.ofDegrees degree
    (fun k l => ⟨k * l, fun p hp => ⟨by
      change p.1.1 k = p.2.1 k
      rw [← p.1.coord k l, ← p.2.coord k l, show p.1.1 (k * l) = p.2.1 (k * l) from hp], by
      change p.1.1 l = p.2.1 l
      rw [← p.1.coord l k, ← p.2.coord l k, mul_comm l k,
        show p.1.1 (k * l) = p.2.1 (k * l) from hp]⟩⟩)
    (fun _ _ => rfl) (fun k => ⟨k, fun _ hp => Eq.symm hp⟩)
    (fun k => ⟨k, fun _ ⟨_, h1, h2⟩ => Eq.trans h1 h2⟩)

theorem mem_closeness (E : Set (K × K)) : E ∈ closeness.ent ↔ ∃ k, degree k ⊆ E := Iff.rfl

/-- An integer with its own remainders. -/
def ofInt (a : ℤ) : K :=
  ⟨fun k => a % k, fun k => ⟨Int.emod_nonneg _ (by simp), Int.emod_lt_of_pos _ (by simp)⟩,
    fun k l => Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 (by
      rw [Int.emod_emod_of_dvd _ (by simp), Int.emod_emod_of_dvd _ (dvd_refl _)]))⟩

theorem ofInt_close (a b : ℤ) (k : ℕ+) : (ofInt a, ofInt b) ∈ degree k ↔ (k : ℤ) ∣ a - b :=
  (Int.emod_eq_emod_iff_emod_sub_eq_zero (m := a) (n := k) (k := b)).trans
    ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩

theorem ofInt_injective : Function.Injective ofInt := by
  intro a b h
  have h1 := (ofInt_close a b ⟨(a - b).natAbs + 1, by omega⟩).1 (by rw [h]; rfl)
  rw [PNat.mk_coe] at h1
  have := Int.eq_zero_of_abs_lt_dvd h1 (by push_cast; omega)
  omega

/-- The set of all points with a given remainder on division by `k` is open. -/
theorem isOpen_coord (k : ℕ+) (c : ℤ) : IsOpen[closeness.top] {x : K | x.1 k = c} :=
  fun _ hx => ⟨degree k, ⟨k, Subset.rfl⟩, fun _ hy => (Eq.symm hy).trans hx⟩

theorem dense_ofInt : Dense closeness (range ofInt) := by
  rintro U hU ⟨r, hr⟩
  obtain ⟨E, ⟨k, hk⟩, hE⟩ := hU r hr
  exact ⟨ofInt (r.1 k), ⟨_, rfl⟩, hE (hk (Int.emod_eq_of_lt (r.2.1 k).1 (r.2.1 k).2).symm)⟩

theorem hausdorff : @T2Space K closeness.top := by
  let := closeness.top
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, x.1 k ≠ y.1 k := by
    by_contra h
    push Not at h
    exact hxy (Subtype.ext (funext h))
  exact ⟨_, _, isOpen_coord k (x.1 k), isOpen_coord k (y.1 k), rfl, rfl,
    disjoint_left.2 fun z h1 h2 => hk (Eq.trans (Eq.symm h1) h2)⟩

theorem complete : Complete closeness := by
  rintro 𝓕 ⟨hp, hc⟩
  have hne : ∀ B ∈ 𝓕, B.Nonempty := fun B hB => ne_empty_iff_nonempty.1 fun e => hp (e ▸ hB)
  have h1 : ∀ k, ∃ a : K, {x : K | x.1 k = a.1 k} ∈ 𝓕 := by
    intro k
    obtain ⟨A, hA, hs⟩ := hc (degree k) ⟨k, Subset.rfl⟩
    obtain ⟨a, ha⟩ := hne A hA
    exact ⟨a, Filter.mem_of_superset hA fun x hx => hs (mk_mem_prod hx ha)⟩
  choose a ha using h1
  refine ⟨⟨fun k => (a k).1 k, fun k => (a k).2.1 k, fun k l => ?_⟩, fun U hU hx => ?_⟩
  · obtain ⟨x, h1, h2⟩ := hne _ (Filter.inter_mem (ha (k * l)) (ha k))
    have := x.2.2 k l
    rwa [show x.1 (k * l) = _ from h1, show x.1 k = _ from h2] at this
  · obtain ⟨E, ⟨k, hk⟩, hE⟩ := hU _ hx
    exact Filter.mem_of_superset (ha k) fun x hx => hE (hk (Eq.symm hx))

/-- The integers get back their own closeness. -/
theorem induced_iff (S : Set (ℤ × ℤ)) :
    Induced closeness ofInt S ↔ ∃ k : ℕ, 1 ≤ k ∧ {p : ℤ × ℤ | (k : ℤ) ∣ p.1 - p.2} ⊆ S := by
  constructor
  · rintro ⟨E, ⟨k, hk⟩, rfl⟩
    exact ⟨k, k.pos, fun p hp => hk ((ofInt_close _ _ k).2 hp)⟩
  · rintro ⟨k, hk, h⟩
    refine ⟨degree ⟨k, hk⟩ ∪ {q | ∃ p ∈ S, q = (ofInt p.1, ofInt p.2)},
      ⟨⟨k, hk⟩, subset_union_left⟩, ?_⟩
    ext p
    constructor
    · exact fun hp => .inr ⟨p, hp, rfl⟩
    · rintro (hp | ⟨q, hq, e⟩)
      · exact h ((ofInt_close _ _ ⟨k, hk⟩).1 hp)
      · obtain ⟨h1, h2⟩ := Prod.mk.inj e
        rwa [show p = q from Prod.ext (ofInt_injective h1) (ofInt_injective h2)]

/-- The sum of all factorials: its remainder on division by `k` is that of `s k`. -/
def sumOfAll : K := by
  refine ⟨fun k => (ofInt (SumOfFactorials.s k)).1 k, fun k => (ofInt _).2.1 k, fun k l => ?_⟩
  have h := (ofInt (SumOfFactorials.s (k * l : ℕ+))).2.2 k l
  have e : (ofInt (SumOfFactorials.s (k * l : ℕ+))).1 k = (ofInt (SumOfFactorials.s k)).1 k := by
    have hle : (k : ℕ) ≤ (k * l : ℕ+) := by
      rw [PNat.mul_coe]
      exact Nat.le_mul_of_pos_right _ l.pos
    exact (Claim1.final_remainder k.pos (by omega)).trans
      (Claim1.final_remainder k.pos (by omega)).symm
  rwa [e] at h

theorem sums_converge :
    SeqTo closeness.top (fun n => ofInt (SumOfFactorials.s n)) sumOfAll := by
  intro U hU hx
  obtain ⟨E, ⟨k, hk⟩, hE⟩ := hU _ hx
  exact ⟨k, fun n hn => hE (hk ((Claim1.final_remainder k.pos (n := k) (by omega)).trans
    (Claim1.final_remainder k.pos (by omega)).symm))⟩

/-! ### The real numbers -/

theorem line_complete : Complete Claim2.lineUniformity := by
  refine Claim4.complete_of_distance Claim2.isMetric_line fun a ha => ?_
  obtain ⟨x, hx⟩ := Squeeze.squeeze.2.2.2.2.2.2.2 a fun ε hε =>
    ha _ ((Claim2.mem_ofDistance _ _).2 ⟨ε, hε, Subset.rfl⟩)
  refine ⟨x, fun U hU hxU => ?_⟩
  obtain ⟨E, hE, h⟩ := hU x hxU
  obtain ⟨r, hr, hrE⟩ := (Claim2.mem_ofDistance _ E).1 hE
  obtain ⟨N, hN⟩ := hx r hr
  exact ⟨N, fun n hn => h (hrE (show |x - a n| < r by rw [abs_sub_comm]; exact hN n hn))⟩

theorem line_hausdorff : @T2Space ℝ Claim2.lineUniformity.top := by
  rw [Claim2.top_line]
  infer_instance

theorem rational_dense : Dense Claim2.lineUniformity (range ((↑) : ℚ → ℝ)) := by
  intro U hU hne
  rw [Claim2.top_line] at hU
  obtain ⟨_, hx, hq⟩ := Rat.denseRange_cast.inter_open_nonempty U hU hne
  exact ⟨_, hq, hx⟩

/-- The claim `m6`. -/
theorem certificate :
    -- restriction is a bijection between the uniformly continuous maps
    (∀ (X Z : Type*) (𝒰 : Uniformity X) (𝒱 : Uniformity Z) (D : Set X), Dense 𝒰 D →
      Complete 𝒱 → @T2Space Z 𝒱.top →
      Function.Bijective fun F : {F : X → Z // UCont 𝒰 𝒱 F} =>
        (⟨fun d => F.1 d, ucont_restrict D F.2⟩ : {f : D → Z // UCont (restrict 𝒰 D) 𝒱 f})) ∧
    -- two complete Hausdorff spaces in which `D` lies densely, with the same closeness on `D`
    (∀ (D X X' : Type*) (𝒰 : Uniformity X) (𝒰' : Uniformity X') (i : D → X) (i' : D → X'),
      Function.Injective i → Function.Injective i' → Dense 𝒰 (range i) → Dense 𝒰' (range i') →
      Complete 𝒰 → Complete 𝒰' → @T2Space X 𝒰.top → @T2Space X' 𝒰'.top →
      (∀ S : Set (D × D), (∃ E ∈ 𝒰.ent, S = {p | (i p.1, i p.2) ∈ E}) ↔
        ∃ E ∈ 𝒰'.ent, S = {p | (i' p.1, i' p.2) ∈ E}) →
      ∃! e : X ≃ X', (UCont 𝒰 𝒰' e ∧ UCont 𝒰' 𝒰 e.symm) ∧ ∀ d, e (i d) = i' d) ∧
    -- the integers with `k`-closeness have such a space, and the sums of the factorials converge
    (∃ (Y : Type) (𝒴 : Uniformity Y) (i : ℤ → Y), Complete 𝒴 ∧ @T2Space Y 𝒴.top ∧
      Function.Injective i ∧ Dense 𝒴 (range i) ∧
      (∀ S : Set (ℤ × ℤ), (∃ E ∈ 𝒴.ent, S = {p | (i p.1, i p.2) ∈ E}) ↔
        ∃ k : ℕ, 1 ≤ k ∧ {p : ℤ × ℤ | (k : ℤ) ∣ p.1 - p.2} ⊆ S) ∧
      ∃ z, SeqTo 𝒴.top (fun n => i (∑ j ∈ Finset.Icc 1 n, (j.factorial : ℤ))) z) ∧
    -- the real numbers are such a space for the rational numbers
    (Complete Claim2.lineUniformity ∧ @T2Space ℝ Claim2.lineUniformity.top ∧
      Dense Claim2.lineUniformity (range ((↑) : ℚ → ℝ))) :=
  ⟨fun _ _ 𝒰 𝒱 D hD hc hT => restriction_bijective 𝒰 𝒱 D hD hc hT,
    fun _ _ _ _ _ _ _ hi hi' hd hd' hc hc' hT hT' h =>
      unique_completion hi hi' hd hd' hc hc' hT hT' h,
    ⟨K, closeness, ofInt, complete, hausdorff, ofInt_injective, dense_ofInt, induced_iff, sumOfAll,
      sums_converge⟩,
    line_complete, line_hausdorff, rational_dense⟩

end Arche.Developments.SettlingDown.Claim6
