import Arche.Lessons.Next.N10Walls.CutNet
import Arche.Lessons.Polytopes.Kalai

/-! geo.walls.eg-hexagon: six corners of a cube that look like a face in the net. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.Hexagon
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections Cube KalaiDirections

/-- The net of the cube. -/
abbrev G : SimpleGraph ((cube 3).extremePoints ℝ) := edgeGraph (cube 3)

/-- The corner with the coordinates `1` at `B`. -/
noncomputable def c (B : Finset (Fin 3)) : (cube 3).extremePoints ℝ :=
  ⟨CubeNumbers.corner B, by rw [CubeNumbers.vertices]; exact mem_range_self B⟩

lemma c_bij : Function.Bijective c := by
  refine ⟨fun B B' e => CubeNumbers.corner_inj (congrArg Subtype.val e), fun ⟨v, hv⟩ => ?_⟩
  have hv' := hv
  rw [CubeNumbers.vertices] at hv'
  obtain ⟨B, rfl⟩ := hv'
  exact ⟨B, rfl⟩

/-- The sets `B` and `B'` differ in one place. -/
abbrev Near (B B' : Finset (Fin 3)) : Prop :=
  ∃ i, ¬(i ∈ B ↔ i ∈ B') ∧ ∀ j, j ≠ i → (j ∈ B ↔ j ∈ B')

lemma adj_iff (B B' : Finset (Fin 3)) : G.Adj (c B) (c B') ↔ Near B B' := by
  have val (i : Fin 3) : (c B : Fin 3 → ℝ) i = (c B' : Fin 3 → ℝ) i ↔ (i ∈ B ↔ i ∈ B') := by
    change CubeNumbers.corner B i = CubeNumbers.corner B' i ↔ _
    rw [CubeNumbers.corner_apply, CubeNumbers.corner_apply]
    by_cases h : i ∈ B <;> by_cases h' : i ∈ B' <;> simp [h, h']
  refine (CutNet.cube_adj (c B).2 (c B').2).trans ?_
  simp only [ne_eq, val]

/-- The other six corners, if the opposite corners `B` and `Bᶜ` are taken away. -/
def H (B : Finset (Fin 3)) : Set ((cube 3).extremePoints ℝ) := {v | v ≠ c B ∧ v ≠ c Bᶜ}

/-- The six corners in the order of the closed path. -/
def w (B : Finset (Fin 3)) (j : Fin 6) : Finset (Fin 3) :=
  symmDiff B ((![{0}, {0, 1}, {1}, {1, 2}, {2}, {0, 2}] : Fin 6 → Finset (Fin 3)) j)

lemma w_inj : ∀ B, Function.Injective (w B) := by decide +kernel

lemma w_all : ∀ B B', (B' ≠ B ∧ B' ≠ Bᶜ) ↔ ∃ j, w B j = B' := by decide +kernel

lemma w_near : ∀ B j k, Near (w B j) (w B k) ↔ k = j + 1 ∨ k = j - 1 := by decide +kernel

lemma univ_split : ∀ B : Finset (Fin 3), Finset.univ =
    insert B (insert Bᶜ (Finset.univ.image (w B))) := by decide +kernel

lemma opposite : ∀ B : Finset (Fin 3), B ≠ Bᶜ := by decide +kernel

lemma ends_out : ∀ B B' : Finset (Fin 3), (Near B B' → B' ≠ B ∧ B' ≠ Bᶜ) ∧
    (Near Bᶜ B' → B' ≠ B ∧ B' ≠ Bᶜ) := by decide +kernel

lemma three_near : ∀ B : Finset (Fin 3), (Finset.univ.filter (Near B)).card = 3 := by
  decide +kernel

lemma mem_H {B B' : Finset (Fin 3)} : c B' ∈ H B ↔ B' ≠ B ∧ B' ≠ Bᶜ := by
  rw [H, mem_ofPred_eq, c_bij.1.ne_iff, c_bij.1.ne_iff]

lemma H_eq (B : Finset (Fin 3)) : H B = range fun j => c (w B j) := by
  ext v
  obtain ⟨B', rfl⟩ := c_bij.2 v
  rw [mem_H, w_all]
  exact ⟨fun ⟨j, e⟩ => ⟨j, congrArg c e⟩, fun ⟨j, e⟩ => ⟨j, c_bij.1 e⟩⟩

/-- Some corner of a nonempty set has no arriving edge from the set, because there is no circle. -/
lemma first {V : Type*} {G : SimpleGraph V} [Finite V] (O : Direction G) {S : Set V}
    (ne : S.Nonempty) : ∃ v ∈ S, ∀ u ∈ S, ¬ O.rel u v := by
  let O' : Direction G :=
    { rel := fun x y => O.rel y x
      adj := fun x y => (O.adj x y).trans or_comm
      acyclic := fun x k => O.acyclic x (Relation.transGen_swap.mp k) }
  obtain ⟨v, hv, h⟩ := last O' ne
  refine ⟨v, hv, fun u hu k => ?_⟩
  exact O.acyclic v (.tail (.single (h u hu ((O.adj u v).mpr (.inl k)))) k)

/-- For two joined corners exactly one of the two directions holds. -/
lemma one_way {V : Type*} {G : SimpleGraph V} (O : Direction G) {x y : V} (a : G.Adj x y) :
    O.rel x y ↔ ¬ O.rel y x :=
  ⟨fun k k' => O.acyclic x (.tail (.single k) k'), fun n => ((O.adj x y).mp a).resolve_right n⟩

section Count
variable (B : Finset (Fin 3)) (O : Direction G) (out : ∀ u ∉ H B, ∀ v ∈ H B, ¬ O.rel u v)
include out

/-- All three edges at one of the two corners outside `H` arrive there. -/
lemma three_arrive {B' : Finset (Fin 3)} (no : c B' ∉ H B) (near : ∀ D, Near B' D → c D ∈ H B) :
    {u | O.rel u (c B')}.ncard = 3 := by
  have : {u | O.rel u (c B')} = c '' (Finset.univ.filter (Near B') : Finset _) := by
    ext u
    obtain ⟨D, rfl⟩ := c_bij.2 u
    rw [c_bij.1.mem_set_image, Finset.coe_filter, mem_ofPred_eq, mem_ofPred_eq]
    simp only [Finset.mem_univ, true_and]
    constructor
    · exact fun k => (adj_iff B' D).mp ((O.adj _ _).mpr (.inr k))
    · exact fun a => ((O.adj _ _).mp ((adj_iff B' D).mpr a)).resolve_left (out _ no _ (near D a))
  rw [this, ncard_image_of_injective _ c_bij.1, ncard_coe_finset, three_near]

open Classical in
/-- At a corner of `H` only the edges of `H` can arrive, from the two neighbours in `H`. -/
lemma arrive (j : Fin 6) : {u | O.rel u (c (w B j))}.ncard =
    (if O.rel (c (w B (j - 1))) (c (w B j)) then 1 else 0) +
      (if O.rel (c (w B (j + 1))) (c (w B j)) then 1 else 0) := by
  have mem (k) : c (w B k) ∈ H B := by rw [H_eq]; exact mem_range_self k
  have eq : {u | O.rel u (c (w B j))} = (fun k => c (w B k)) ''
      (({j - 1, j + 1} : Finset (Fin 6)).filter fun k => O.rel (c (w B k)) (c (w B j)) :
        Finset _) := by
    ext u
    constructor
    · intro k
      have hu : u ∈ H B := by
        by_contra n
        exact out u n _ (mem j) k
      rw [H_eq] at hu
      obtain ⟨l, rfl⟩ := hu
      have := (w_near B j l).mp ((adj_iff _ _).mp ((O.adj _ _).mpr (.inr k)))
      exact ⟨l, by simpa [or_comm] using ⟨this, k⟩, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact (Finset.mem_filter.mp hl).2
  have ne : ∀ j : Fin 6, j - 1 ≠ j + 1 := by decide
  have inj : Function.Injective fun k => c (w B k) := c_bij.1.comp (w_inj B)
  rw [eq, ncard_image_of_injective _ inj, ncard_coe_finset,
    Finset.card_filter, Finset.sum_pair (ne j)]

/-- The count: `8 + 8` from the two corners outside, and `12 + z` with `z ≥ 1` from the corners of
`H`. Here `z` and `t` count the corners of `H` with no and with two arriving edges. -/
lemma count : 29 ≤ weight O := by
  classical
  have := ((twoDescriptions _).2 (cube_polytope (d := 3))).1.to_subtype
  let i : Finset (Fin 3) → ℕ := fun D => {u | O.rel u (c D)}.ncard
  have ha : i B = 3 := three_arrive B O out (fun h => h.1 rfl) fun D k => mem_H.mpr ((ends_out B D).1 k)
  have hb : i Bᶜ = 3 := three_arrive B O out (fun h => h.2 rfl) fun D k => mem_H.mpr ((ends_out B D).2 k)
  have hw (j) : i (w B j) = _ := arrive B O out j
  have total : weight O = 8 + (8 + ∑ j, 2 ^ i (w B j)) := by
    have e : weight O = ∑ D, 2 ^ i D := by
      rw [weight, ← finsum_comp_equiv (Equiv.ofBijective c c_bij), finsum_eq_sum_of_fintype]
      rfl
    have n2 : Bᶜ ∉ Finset.univ.image (w B) := fun h => by
      obtain ⟨j, -, e⟩ := Finset.mem_image.mp h
      exact ((w_all B Bᶜ).mpr ⟨j, e⟩).2 rfl
    have n1 : B ∉ insert Bᶜ (Finset.univ.image (w B)) := fun h => by
      rcases Finset.mem_insert.mp h with e | h
      · exact opposite B e
      · obtain ⟨j, -, e⟩ := Finset.mem_image.mp h
        exact ((w_all B B).mpr ⟨j, e⟩).1 rfl
    rw [e, univ_split B, Finset.sum_insert n1, Finset.sum_insert n2,
      Finset.sum_image fun _ _ _ _ e => w_inj B e, ha, hb]
    norm_num
  -- each of the six edges of `H` arrives at one end
  have six : ∑ j, i (w B j) = 6 := by
    have flip (j : Fin 6) : (if O.rel (c (w B (j + 1))) (c (w B j)) then 1 else 0) =
        1 - (if O.rel (c (w B j)) (c (w B (j + 1))) then 1 else 0) := by
      have := one_way O ((adj_iff _ _).mpr ((w_near B j (j + 1)).mpr (.inl rfl)))
      by_cases k : O.rel (c (w B j)) (c (w B (j + 1)))
      · simp [k, this.mp k]
      · simp [k, not_not.mp fun n => k (this.mpr n)]
    simp only [hw, flip, Fin.sum_univ_six]
    simp only [show (0 : Fin 6) - 1 = 5 from rfl, show (1 : Fin 6) - 1 = 0 from rfl,
      show (2 : Fin 6) - 1 = 1 from rfl, show (3 : Fin 6) - 1 = 2 from rfl,
      show (4 : Fin 6) - 1 = 3 from rfl, show (5 : Fin 6) - 1 = 4 from rfl,
      show (0 : Fin 6) + 1 = 1 from rfl, show (1 : Fin 6) + 1 = 2 from rfl,
      show (2 : Fin 6) + 1 = 3 from rfl, show (3 : Fin 6) + 1 = 4 from rfl,
      show (4 : Fin 6) + 1 = 5 from rfl, show (5 : Fin 6) + 1 = 0 from rfl]
    split_ifs <;> rfl
  have le (j) : i (w B j) ≤ 2 := by
    rw [hw]
    split_ifs <;> norm_num
  let z := (Finset.univ.filter fun j => i (w B j) = 0).card
  let t := (Finset.univ.filter fun j => i (w B j) = 2).card
  have zt : 6 + t = 6 + z := by
    have : ∑ j : Fin 6, (1 + if i (w B j) = 2 then 1 else 0) =
        ∑ j, (i (w B j) + if i (w B j) = 0 then 1 else 0) :=
      Finset.sum_congr rfl fun j _ => by
        have := le j
        interval_cases i (w B j) <;> rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, six, ← Finset.card_filter,
      ← Finset.card_filter] at this
    simpa using this
  have pow : ∑ j, 2 ^ i (w B j) = 12 + t := by
    have : ∑ j, 2 ^ i (w B j) = ∑ j, (1 + i (w B j) + if i (w B j) = 2 then 1 else 0) :=
      Finset.sum_congr rfl fun j _ => by
        have := le j
        interval_cases i (w B j) <;> rfl
    rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, six, ← Finset.card_filter]
    simp [t]
  have pos : 1 ≤ z := by
    obtain ⟨v, hv, no⟩ := first O (S := H B) ⟨_, by rw [H_eq]; exact mem_range_self 0⟩
    have hv' := hv
    rw [H_eq] at hv'
    obtain ⟨j, rfl⟩ := hv'
    refine Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
    refine (ncard_eq_zero (toFinite _)).mpr (eq_empty_of_forall_notMem fun u k => ?_)
    by_cases hu : u ∈ H B
    · exact no u hu k
    · exact out u hu _ hv k
  rw [total, pow]
  omega

end Count

/-- The cube has `8 + 12 + 6 + 1` faces. -/
lemma face_total : {F | IsFace (cube 3) F}.ncard = 8 + 12 + 6 + 1 := by
  classical
  have h := cube_polytope (d := 3)
  have : {F | IsFace (cube 3) F}.ncard = (faceSet (cube 3)).card := by
    rw [← ncard_coe_finset]
    congr 1
    ext F
    exact (mem_faceSet h).symm
  have fib (k) : ((faceSet (cube 3)).filter fun F => dim F = k).card = 2 ^ (3 - k) * Nat.choose 3 k := by
    rw [← face_count, faceNumber, ← ncard_coe_finset]
    congr 1
    ext F
    simp [mem_faceSet h]
  rw [this, Finset.card_eq_sum_card_fiberwise (f := dim) (t := Finset.range 4) fun F hF => by
    have := dim_mono ((mem_faceSet h).mp hF).subset
    rw [CubeNumbers.dim_cube] at this
    exact Finset.mem_coe.mpr (Finset.mem_range_succ_iff.mpr this)]
  simp only [fib, Finset.sum_range_succ]
  rfl

/-- The six corners do not lie in a common plane. -/
lemma no_plane (B : Finset (Fin 3)) (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (r : ℝ)
    (h : ∀ v ∈ H B, f (v : Fin 3 → ℝ) = r) : f = 0 := by
  -- for each `k` two of the corners differ exactly in the coordinate `k`
  have key : ∀ (B : Finset (Fin 3)) (k : Fin 3), ∃ j j', k ∉ w B j ∧ w B j' = insert k (w B j) := by
    decide +kernel
  refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
  obtain ⟨j, j', hk, e⟩ := key B k
  have m (l) : f (CubeNumbers.corner (w B l)) = r :=
    h (c (w B l)) (by rw [H_eq]; exact mem_range_self l)
  have d : (Pi.single k 1 : Fin 3 → ℝ) = CubeNumbers.corner (w B j') - CubeNumbers.corner (w B j) := by
    ext l
    rw [Pi.sub_apply, CubeNumbers.corner_apply, CubeNumbers.corner_apply, e]
    by_cases hl : l = k
    · subst hl
      simp [hk]
    · simp [hl]
  change f (Pi.single k 1) = 0
  rw [d, map_sub, m, m, sub_self]

/-- geo.walls.eg-hexagon. The two corners taken away are `c B` and `c Bᶜ`, for any `B`. In this
order: the closed path of the other six corners, in which each corner is joined with exactly its two
neighbours; they lie in no plane; the least value of the sum is the number `27` of the faces; a
direction without circles in which no edge arrives at `H` from outside has at least the value `29`;
so no face has these six corners. -/
theorem hexagon (B : Finset (Fin 3)) :
    (Function.Injective (fun j => c (w B j)) ∧ H B = range (fun j => c (w B j)) ∧
      (∀ j k, G.Adj (c (w B j)) (c (w B k)) ↔ k = j + 1 ∨ k = j - 1) ∧
      ∀ v ∈ H B, {u | u ∈ H B ∧ G.Adj v u}.ncard = 2) ∧
    (¬ ∃ (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (r : ℝ), f ≠ 0 ∧ ∀ v ∈ H B, f (v : Fin 3 → ℝ) = r) ∧
    ((∃ O : Direction G, Good O) ∧ ∀ O : Direction G, 27 ≤ weight O ∧ (Good O → weight O = 27)) ∧
    (∀ O : Direction G, (∀ u ∉ H B, ∀ v ∈ H B, ¬ O.rel u v) → 29 ≤ weight O) ∧
    ¬ ∃ F, IsFace (cube 3) F ∧ inside (cube 3) F = H B := by
  have h := cube_polytope (d := 3)
  have hS := CubeNumbers.simple (d := 3)
  have inj : Function.Injective fun j => c (w B j) := c_bij.1.comp (w_inj B)
  have adj (j k) : G.Adj (c (w B j)) (c (w B k)) ↔ k = j + 1 ∨ k = j - 1 :=
    (adj_iff _ _).trans (w_near B j k)
  have least (O : Direction G) (g : Good O) : weight O = 27 :=
    ((good_iff h hS O).2 g).trans face_total
  obtain ⟨O₀, g₀⟩ : ∃ O : Direction G, Good O := by
    obtain ⟨f, hf⟩ := generic ((twoDescriptions _).2 h).1
    exact ⟨linear f hf, (good_iff h hS _).1.mpr fun F hF => linear_sink h hf hF⟩
  refine ⟨⟨inj, H_eq B, adj, ?_⟩, ?_, ⟨⟨O₀, g₀⟩, fun O => ⟨least O₀ g₀ ▸ g₀ O, least O⟩⟩,
    count B, ?_⟩
  · rw [H_eq]
    rintro _ ⟨j, rfl⟩
    have : {u | u ∈ range (fun j => c (w B j)) ∧ G.Adj (c (w B j)) u} =
        (fun j => c (w B j)) '' ({j + 1, j - 1} : Finset (Fin 6)) := by
      ext u
      constructor
      · rintro ⟨⟨k, rfl⟩, a⟩
        exact ⟨k, by simpa using (adj j k).mp a, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨mem_range_self k, (adj j k).mpr (by simpa using hk)⟩
    have two : ∀ j : Fin 6, ({j + 1, j - 1} : Finset (Fin 6)).card = 2 := by decide
    rw [this, ncard_image_of_injective _ inj, ncard_coe_finset, two]
  · rintro ⟨f, r, ne, e⟩
    exact ne (no_plane B f r e)
  · rintro ⟨F, hF, e⟩
    obtain ⟨-, -, O, g, out⟩ := Kalai.face_criterion h hS hF
    rw [e] at out
    have := count B O out
    rw [least O g] at this
    omega

end Arche.Lessons.Next.N10Walls.Hexagon
