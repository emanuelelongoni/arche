import Arche.Lessons.GeneralMatchings.Shared

/-!
Gallai's lemma. The argument is carried out for the graph `G[U]` on a set `U` of vertices, so that
it can be used for the components of a graph; the lemma itself is the case in which `U` contains
all vertices.
-/

namespace Arche.Lessons.GeneralMatchings.Gallai
open SimpleGraph Shared

variable {V : Type*} [Finite V] {G : SimpleGraph V} {U : Set V}

/-- Step 1. Between two missed vertices with the smallest distance there is a vertex `t` that no
maximum matching misses together with one of them. -/
lemma between (hr : ∀ x ∈ U, ∀ y ∈ U, (on G U).Reachable x y)
    (h : ∃ M, IsMaximum (on G U) M ∧ ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ ¬ Covers M u ∧ ¬ Covers M v) :
    ∃ u ∈ U, ∃ t ∈ U, ∃ v ∈ U, u ≠ v ∧ t ≠ u ∧ t ≠ v ∧
      (∃ M, IsMaximum (on G U) M ∧ ¬ Covers M u ∧ ¬ Covers M v) ∧
      ∀ M, IsMaximum (on G U) M → ¬ Covers M t → Covers M u ∧ Covers M v := by
  classical
  let P : ℕ → Prop := fun d => ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
    (∃ M, IsMaximum (on G U) M ∧ ¬ Covers M u ∧ ¬ Covers M v) ∧ (on G U).dist u v = d
  have hP : ∃ d, P d := by
    obtain ⟨M, hM, u, hu, v, hv, hne, h1, h2⟩ := h
    exact ⟨_, u, hu, v, hv, hne, ⟨M, hM, h1, h2⟩, rfl⟩
  obtain ⟨u, hu, v, hv, hne, ⟨M, hM, h1, h2⟩, hd⟩ := Nat.find_spec hP
  have closest : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (on G U).dist a b < (on G U).dist u v →
      ∀ N, IsMaximum (on G U) N → ¬ Covers N a → Covers N b := by
    intro a ha b hb hab hlt N hN h3
    by_contra h4
    exact Nat.find_min hP (hd ▸ hlt) ⟨a, ha, b, hb, hab, ⟨N, hN, h3, h4⟩, rfl⟩
  -- The vertices `u` and `v` are not neighbours, so the distance is at least two.
  have hadj : ¬ (on G U).Adj u v := fun ha => h2 (not_missed_adj hM ha h1)
  obtain ⟨p, hp⟩ := (hr u hu v hv).exists_walk_length_eq_dist
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ t _ hut q =>
    have ht : t ∈ U := hut.2.2
    have htv : t ≠ v := fun e => hadj (e ▸ hut)
    have hq : (on G U).dist t v ≤ q.length := dist_le q
    have hq0 : 0 < q.length := by
      rcases Nat.eq_zero_or_pos q.length with h0 | h0
      exacts [(htv (Walk.eq_of_length_eq_zero h0)).elim, h0]
    have hut' : (on G U).dist t u = 1 := dist_eq_one_iff_adj.2 hut.symm
    rw [Walk.length_cons] at hp
    exact ⟨u, hu, t, ht, v, hv, hne, hut.ne.symm, htv, ⟨M, hM, h1, h2⟩, fun N hN h3 =>
      ⟨closest t ht u hu hut.ne.symm (by omega) N hN h3,
        closest t ht v hv htv (by omega) N hN h3⟩⟩

/-- Step 2. No maximum matching misses two vertices. -/
lemma not_two (hr : ∀ x ∈ U, ∀ y ∈ U, (on G U).Reachable x y)
    (hm : ∀ v ∈ U, ∃ M, IsMaximum (on G U) M ∧ ¬ Covers M v) :
    ¬ ∃ M, IsMaximum (on G U) M ∧ ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ ¬ Covers M u ∧ ¬ Covers M v := by
  intro h
  obtain ⟨u, hu, t, ht, v, hv, huv, htu, htv, ⟨M₀, hM₀⟩, hno⟩ := between hr h
  obtain ⟨N₀, hN₀⟩ := hm t ht
  -- Choose `M` and `N` with as many common edges as possible.
  obtain ⟨⟨M, N⟩, ⟨⟨hM, hMu, hMv⟩, hN, hNt⟩, hmax⟩ := Set.exists_max_image
    {p : SimpleGraph V × SimpleGraph V | (IsMaximum (on G U) p.1 ∧ ¬ Covers p.1 u ∧ ¬ Covers p.1 v)
      ∧ IsMaximum (on G U) p.2 ∧ ¬ Covers p.2 t} (fun p => size (p.1 ⊓ p.2)) (Set.toFinite _)
    ⟨(M₀, N₀), hM₀, hN₀⟩
  dsimp only at hM hMu hMv hN hNt hmax
  obtain ⟨hNu, hNv⟩ := hno N hN hNt
  -- Both cover the same number of vertices, so `M` covers `x ≠ t` that `N` misses.
  obtain ⟨x, ⟨hMx, hNx⟩, hxt⟩ : ∃ x ∈ {x | Covers M x} \ {x | Covers N x}, x ≠ t := by
    have e1 := two_size hM.1
    have e2 := two_size hN.1
    have e3 := (isMaximum_iff.1 hM).2.trans (isMaximum_iff.1 hN).2.symm
    have e4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard {x | Covers M x} {x | Covers N x}
    have e5 := Set.ncard_inter_add_ncard_sdiff_eq_ncard {x | Covers N x} {x | Covers M x}
    rw [Set.inter_comm] at e5
    have e6 : ({u, v} : Set V).ncard ≤ ({x | Covers N x} \ {x | Covers M x}).ncard := by
      refine Set.ncard_le_ncard ?_
      rintro a (rfl | rfl)
      exacts [⟨hNu, hMu⟩, ⟨hNv, hMv⟩]
    rw [Set.ncard_pair huv] at e6
    exact Set.exists_ne_of_one_lt_ncard (by omega) t
  obtain ⟨y, hxy⟩ := hMx
  -- `N` covers the partner `y` of `x`.
  obtain ⟨z, hyz⟩ : Covers N y := not_missed_adj hN (hM.1.le hxy) hNx
  have hzx : z ≠ x := fun e => hNx ⟨y, e ▸ hyz.symm⟩
  have hyt : y ≠ t := fun e => hNt ⟨z, e ▸ hyz⟩
  -- Replace `yz` by `xy` in `N`.
  have c0 := fun a => drop_covers hN.1 hyz (a := a)
  have hx0 : ¬ Covers (drop N y z) x := fun h => hNx ((c0 x).1 h).1
  have hy0 : ¬ Covers (drop N y z) y := fun h => ((c0 y).1 h).2.1 rfl
  have hN0 : IsMatching (on G U) (drop N y z) := drop_matching hN.1
  obtain ⟨hN1, c1⟩ := add_edge hN0 (hM.1.le hxy) hx0 hy0
  have s1 := size_add_edge hN0 (hM.1.le hxy) hx0 hy0
  have s0 := drop_size hN.1 hyz
  have hN' : IsMaximum (on G U) (drop N y z ⊔ edge x y) :=
    isMaximum_iff.2 ⟨hN1, by rw [s1, s0]; exact (isMaximum_iff.1 hN).2⟩
  have ht' : ¬ Covers (drop N y z ⊔ edge x y) t := by
    rw [c1]
    rintro (h | h | h)
    exacts [hNt ((c0 t).1 h).1, hxt h.symm, hyt h.symm]
  -- The new matching has one more edge in common with `M`.
  have hMyz : ¬ M.Adj y z := fun h => hzx (hM.1.unique h hxy.symm)
  have e : M ⊓ (drop N y z ⊔ edge x y) = (M ⊓ N) ⊔ edge x y := by
    ext a b
    rw [inf_adj, sup_edge_adj hxy.ne, sup_edge_adj hxy.ne, inf_adj, drop_adj hN.1 hyz]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      exacts [.inl ⟨h1, h2.1⟩, .inr h2]
    · rintro (⟨h1, h2⟩ | h2)
      · refine ⟨h1, .inl ⟨h2, ?_, ?_⟩⟩
        · rintro rfl; exact hMyz (hN.1.unique h2 hyz ▸ h1)
        · rintro rfl; exact hMyz (hN.1.unique h2 hyz.symm ▸ h1).symm
      · refine ⟨?_, .inr h2⟩
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hxy, hxy.symm]
  have s2 : size (M ⊓ (drop N y z ⊔ edge x y)) = size (M ⊓ N) + 1 := by
    rw [e]
    refine size_add_edge (hM.1.mono inf_le_left) (hM.1.le hxy) (fun ⟨b, h⟩ => hNx ⟨b, h.2⟩) ?_
    rintro ⟨b, h1, h2⟩
    exact hMyz (hN.1.unique h2 hyz ▸ h1)
  have := hmax (M, drop N y z ⊔ edge x y) ⟨⟨hM, hMu, hMv⟩, hN', ht'⟩
  dsimp only at this
  omega

/-- Step 3. Every maximum matching of `G[U]` misses exactly one vertex of `U`. -/
theorem missed_one (hr : ∀ x ∈ U, ∀ y ∈ U, (on G U).Reachable x y) (hU : U.Nonempty)
    (hm : ∀ v ∈ U, ∃ M, IsMaximum (on G U) M ∧ ¬ Covers M v) {M : SimpleGraph V}
    (hM : IsMaximum (on G U) M) : (missed M U).ncard = 1 := by
  obtain ⟨w, hw⟩ := hU
  obtain ⟨N, hN, hNw⟩ := hm w hw
  have e1 := missed_maximum hM
  have e2 := missed_maximum hN
  have h1 : 0 < (missed N U).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨w, hw, hNw⟩
  have h2 : ¬ 1 < (missed M U).ncard := by
    rw [Set.one_lt_ncard (Set.toFinite _)]
    rintro ⟨a, ha, b, hb, hab⟩
    exact not_two hr hm ⟨M, hM, a, ha.1, b, hb.1, hab, ha.2, hb.2⟩
  omega

/-- **Gallai's lemma**, `comb.matchings.gallai`, by the proof `comb.matchings.gallai.proof`. -/
theorem gallai (hG : G.Connected) (hm : ∀ v, ∃ M, IsMaximum G M ∧ ¬ Covers M v) :
    (∀ M, IsMaximum G M → ∃! x, ¬ Covers M x) ∧ FactorCritical G ∧ Odd (Nat.card V) := by
  have one : ∀ M, IsMaximum G M → (missed M Set.univ).ncard = 1 := by
    have := hG.nonempty
    refine fun M hM => missed_one (G := G) ?_ Set.univ_nonempty ?_ (by rwa [on_univ])
    · rw [on_univ]; exact fun x _ y _ => hG.preconnected x y
    · rw [on_univ]; exact fun v _ => hm v
  have all : ∀ M, IsMaximum G M → ∃! x, ¬ Covers M x := by
    intro M hM
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 (one M hM)
    have h1 : ∀ y, ¬ Covers M y ↔ y = x := fun y => by
      have := Set.ext_iff.1 hx y
      simpa [missed] using this
    exact ⟨x, (h1 x).2 rfl, fun y hy => (h1 y).1 hy⟩
  refine ⟨all, fun v => ?_, ?_⟩
  · obtain ⟨M, hM, hv⟩ := hm v
    obtain ⟨x, -, hx⟩ := all M hM
    refine ⟨_, perfect_comap Subtype.val_injective hM.1 fun y => ?_⟩
    refine Iff.trans ?_ (show y ≠ v ↔ _ by simp)
    refine ⟨fun hy (e : y = v) => hv (e ▸ hy), fun hy => by_contra fun h => hy ?_⟩
    exact (hx y h).trans (hx v hv).symm
  · obtain ⟨M, hM, -⟩ := exists_maximum G
    have h1 := one M hM
    obtain ⟨h2, h3⟩ := missed_deficiency hM
    rw [← h3, ← h2, h1, add_comm]
    exact odd_two_mul_add_one _

end Arche.Lessons.GeneralMatchings.Gallai
