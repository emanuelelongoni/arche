import TauCeti.GroupTheory.CompositionSeries.JordanHolder
import Mathlib.Tactic

/-! # Cutting a composition series by a normal subgroup

Auxiliary to `Arche.Lessons.Next.N2Pieces.NoCopy`, whose prose cites `grp.series.length-additive`.
Groups may be infinite here. The route is that of the proof
`grp.series.length-additive.proof-cut-a-composition-series-by-n`. -/

namespace Arche.Lessons.Next.N2Pieces.Cut

open TauCeti Subgroup

universe u v
variable {G : Type u} [Group G]

/-! ### Cutting a series by a normal subgroup (`grp.series.length-additive`) -/

/-- A map of `Y` onto a simple group with kernel `X` makes `X < Y` a composition step. -/
theorem step_of_hom {Q : Type*} [Group Q] [IsSimpleGroup Q] {X Y : Subgroup G} (le : X ≤ Y)
    (g : Y →* Q) (surj : Function.Surjective g) (ker : g.ker = X.subgroupOf Y) :
    X.IsCompositionStep Y := by
  have nor : (X.subgroupOf Y).Normal := ker ▸ inferInstance
  refine ⟨lt_of_le_of_ne le ?_, nor, ?_⟩
  · rintro rfl
    rw [subgroupOf_self, MonoidHom.ker_eq_top_iff] at ker
    obtain ⟨q, hq⟩ := exists_ne (1 : Q)
    obtain ⟨x, rfl⟩ := surj q
    exact hq (by rw [ker]; rfl)
  · exact ((QuotientGroup.quotientMulEquivOfEq ker).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective g surj)).isSimpleGroup

/-- Each step `H < K` of a series of `G` goes to exactly one side: it stays a step after cutting
with `N`, and the images in `G / N` agree, or the other way round. -/
theorem cut_step (N : Subgroup G) [N.Normal] {H K : Subgroup G} (h : H.IsCompositionStep K) :
    ((H.subgroupOf N).IsCompositionStep (K.subgroupOf N) ∧
      H.map (QuotientGroup.mk' N) = K.map (QuotientGroup.mk' N)) ∨
    (H.subgroupOf N = K.subgroupOf N ∧
      (H.map (QuotientGroup.mk' N)).IsCompositionStep (K.map (QuotientGroup.mk' N))) := by
  have nor := h.normal
  have simple := h.isSimpleGroup_quotient
  have le := h.lt.le
  let q := QuotientGroup.mk' (H.subgroupOf K)
  have q_one (k : K) : q k = 1 ↔ (k : G) ∈ H := QuotientGroup.eq_one_iff k
  have image : ((N.subgroupOf K).map q).Normal :=
    (inferInstance : (N.subgroupOf K).Normal).map _ (QuotientGroup.mk'_surjective _)
  rcases image.eq_bot_or_eq_top with bot | top
  · -- `K ∩ N ≤ H`
    have small : ∀ x ∈ K, x ∈ N → x ∈ H := fun x hK hN =>
      (q_one ⟨x, hK⟩).1 (mem_bot.1 (bot ▸ mem_map_of_mem q (x := ⟨x, hK⟩) hN))
    refine .inr ⟨?_, ?_⟩
    · ext x
      exact ⟨fun hx => le hx, fun hx => small x hx x.2⟩
    · let X := H.map (QuotientGroup.mk' N)
      let Y := K.map (QuotientGroup.mk' N)
      have in_X (k : K) : ((k : G) : G ⧸ N) ∈ X ↔ (k : G) ∈ H := by
        constructor
        · rintro ⟨y, hy, e⟩
          have hN : y⁻¹ * k ∈ N := QuotientGroup.eq.1 e
          have := mul_mem hy (small _ (mul_mem (inv_mem (le hy)) k.2) hN)
          rwa [mul_inv_cancel_left] at this
        · exact fun hk => ⟨k, hk, rfl⟩
      have norX : (X.subgroupOf Y).Normal := by
        refine ⟨?_⟩
        rintro ⟨_, y, hy, rfl⟩ hx ⟨_, z, hz, rfl⟩
        have hy' : y ∈ H := (in_X ⟨y, hy⟩).1 hx
        exact (in_X ⟨z * y * z⁻¹, mul_mem (mul_mem hz hy) (inv_mem hz)⟩).2
          (nor.conj_mem ⟨y, hy⟩ hy' ⟨z, hz⟩)
      let g : K →* Y ⧸ X.subgroupOf Y :=
        (QuotientGroup.mk' (X.subgroupOf Y)).comp ((QuotientGroup.mk' N).subgroupMap K)
      have surj : Function.Surjective g := (QuotientGroup.mk'_surjective _).comp
        ((QuotientGroup.mk' N).subgroupMap_surjective K)
      have ker : g.ker = H.subgroupOf K := by
        ext k
        rw [MonoidHom.mem_ker]
        exact (QuotientGroup.eq_one_iff _).trans (in_X k)
      have : IsSimpleGroup (Y ⧸ X.subgroupOf Y) :=
        ((QuotientGroup.quotientMulEquivOfEq ker).symm.trans
          (QuotientGroup.quotientKerEquivOfSurjective g surj)).symm.isSimpleGroup
      refine step_of_hom (map_mono le) (QuotientGroup.mk' (X.subgroupOf Y))
        (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _)
  · -- `K = H (K ∩ N)`
    have reach (k : K) : ∃ n : G, n ∈ K ∧ n ∈ N ∧ n⁻¹ * k ∈ H := by
      obtain ⟨n, hn, e⟩ := (top ▸ mem_top (q k) : q k ∈ (N.subgroupOf K).map q)
      have e' : (QuotientGroup.mk n : K ⧸ H.subgroupOf K) = QuotientGroup.mk k := e
      exact ⟨n, n.2, hn, (QuotientGroup.eq (s := H.subgroupOf K)).1 e'⟩
    refine .inl ⟨?_, le_antisymm (map_mono le) ?_⟩
    · let g : K.subgroupOf N →* K ⧸ H.subgroupOf K :=
        q.comp { toFun := fun x => ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
      refine step_of_hom (comap_mono le) g (fun y => ?_) ?_
      · obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective _ y
        obtain ⟨n, hK, hN, hH⟩ := reach k
        exact ⟨⟨⟨n, hN⟩, hK⟩, QuotientGroup.eq.2 hH⟩
      · ext x
        rw [MonoidHom.mem_ker]
        exact q_one _
    · rintro _ ⟨k, hk, rfl⟩
      obtain ⟨n, hK, hN, hH⟩ := reach ⟨k, hk⟩
      refine ⟨n⁻¹ * k, hH, ?_⟩
      have one : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).2 hN
      rw [map_mul, map_inv, one, inv_one, one_mul]

/-- If `G` has a composition series and `N` is normal, then `N` and `G / N` have composition series,
and `l(G) = l(N) + l(G / N)`. -/
theorem cut (s : GroupCompositionSeries G) (N : Subgroup G) [N.Normal] :
    ∃ (t : GroupCompositionSeries N) (w : GroupCompositionSeries (G ⧸ N)),
      s.length = t.length + w.length := by
  have all : ∀ i : Fin (s.length + 1),
      ∃ (t : RelSeries {p : Subgroup N × Subgroup N | p.1.IsCompositionStep p.2})
        (w : RelSeries {p : Subgroup (G ⧸ N) × Subgroup (G ⧸ N) | p.1.IsCompositionStep p.2}),
        t.head = ⊥ ∧ t.last = (s i).subgroupOf N ∧ w.head = ⊥ ∧
        w.last = (s i).map (QuotientGroup.mk' N) ∧ (i : ℕ) = t.length + w.length := by
    intro i
    induction i using Fin.induction with
    | zero =>
      refine ⟨RelSeries.singleton _ ⊥, RelSeries.singleton _ ⊥, rfl, ?_, rfl, ?_, rfl⟩
      · rw [s.apply_zero, bot_subgroupOf]; rfl
      · rw [s.apply_zero, Subgroup.map_bot]; rfl
    | succ i ih =>
      obtain ⟨t, w, t0, t1, w0, w1, len⟩ := ih
      rw [Fin.val_castSucc] at len
      rcases cut_step N (s.step i) with ⟨st, same⟩ | ⟨same, st⟩
      · refine ⟨t.snoc _ (t1.symm ▸ st : t.last.IsCompositionStep ((s i.succ).subgroupOf N)), w,
          (RelSeries.head_snoc ..).trans t0, RelSeries.last_snoc .., w0, w1.trans same, ?_⟩
        rw [Fin.val_succ, len]
        change _ = t.length + 0 + 1 + w.length
        omega
      · refine ⟨t, w.snoc _ (w1.symm ▸ st :
          w.last.IsCompositionStep ((s i.succ).map (QuotientGroup.mk' N))), t0, t1.trans same,
          (RelSeries.head_snoc ..).trans w0, RelSeries.last_snoc .., ?_⟩
        rw [Fin.val_succ, len]
        change _ = t.length + (w.length + 0 + 1)
        omega
  obtain ⟨t, w, t0, t1, w0, w1, len⟩ := all (Fin.last s.length)
  rw [s.apply_last] at t1 w1
  exact ⟨⟨t, t0, t1.trans (top_subgroupOf N)⟩, ⟨w, w0, w1.trans (by
    rw [← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective N))⟩, len⟩

/-- Isomorphic groups have the same `l`. -/
theorem transport {H : Type v} [Group H] (e : G ≃* H) (s : GroupCompositionSeries H) :
    ∃ t : GroupCompositionSeries G, t.length = s.length := by
  refine ⟨⟨s.toRelSeries.map (GroupCompositionSeries.comapHom e.toMonoidHom e.surjective), ?_, ?_⟩,
    rfl⟩
  · change s.toRelSeries.head.comap e.toMonoidHom = ⊥
    rw [s.head_eq_bot]
    exact (MonoidHom.ker_eq_bot_iff e.toMonoidHom).2 e.injective
  · change s.toRelSeries.last.comap e.toMonoidHom = ⊤
    rw [s.last_eq_top, comap_top]

/-- Only the trivial group has `l = 0`. -/
theorem trivial_of_length (s : GroupCompositionSeries G) (h : s.length = 0) : Subsingleton G := by
  have : (⊥ : Subgroup G) = ⊤ := by
    rw [← s.apply_zero, ← s.apply_last]
    exact congrArg s (Fin.ext (by simp [h]))
  exact ⟨fun a b => (mem_bot.1 (this ▸ mem_top a)).trans (mem_bot.1 (this ▸ mem_top b)).symm⟩

end Arche.Lessons.Next.N2Pieces.Cut
