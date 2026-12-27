import Arche.Lessons.GroupSeries.NormalClosureSeries

namespace Arche.Lessons.Astra.SeriesSubnormalSeries1.Chains

open Arche.Lessons.GroupSeries.NormalClosureSeries Arche.Lessons.GroupSeries.Tools Subgroup

variable {G F : Type*} [Group G] [Group F] {H K : Subgroup G} {d e : ℕ}

lemma push (f : G →* F) (hf : Function.Surjective f) (h : HasChain H ⊤ d) :
    HasChain (H.map f) ⊤ d := by
  obtain ⟨C,c,z,s⟩ := h
  refine ⟨fun i => (C i).map f, by beta_reduce; rw [c, map_top_of_surjective f hf],
    by beta_reduce; rw [z], fun i hi => ⟨map_mono (s i hi).1, normalIn_iff.mpr ?_⟩⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _
  exact ⟨_, normalIn_iff.mp (s i hi).2 x hx y hy ((s i hi).1 hy), by simp⟩

lemma pull (f : F →* G) (h : HasChain H ⊤ d) : HasChain (H.comap f) ⊤ d := by
  obtain ⟨C,c,z,s⟩ := h
  refine ⟨fun i => (C i).comap f, by beta_reduce; rw [c, comap_top], by beta_reduce; rw [z],
    fun i hi => ⟨comap_mono (s i hi).1, normalIn_iff.mpr ?_⟩⟩
  intro x hx y hy hy'
  rw [mem_comap, map_mul, map_mul, map_inv]
  exact normalIn_iff.mp (s i hi).2 _ hx _ hy hy'

lemma append (a : HasChain H K d) (b : HasChain K ⊤ e) : HasChain H ⊤ (d + e) := by
  obtain ⟨A,a0,ad,sa⟩ := a
  obtain ⟨B,b0,be,sb⟩ := b
  let C := fun i => if i < e then B i else A (i - e)
  have l (i : ℕ) (hi : i ≤ e) : C i = B i := by
    rcases hi.eq_or_lt with rfl | lt
    · simp [C, a0, be]
    · simp [C, lt]
  have r (i : ℕ) (hi : e ≤ i) : C i = A (i-e) := ite_eq_right (not_lt.mpr hi)
  refine ⟨C, (l 0 (Nat.zero_le _)).trans b0, by rw [r _ (by omega), Nat.add_sub_cancel, ad],
    fun i hi => ?_⟩
  by_cases t : i < e
  · rw [l i t.le, l _ t]
    exact sb i t
  · rw [r i (by omega), r _ (by omega), show i+1-e = i-e+1 by omega]
    exact sa _ (by omega)

lemma pad (h : HasChain H K d) (le : d ≤ e) : HasChain H K e := by
  obtain ⟨C,c,z,s⟩ := h
  refine ⟨fun i => C (min i d), by simpa using c, by simpa [min_eq_right le] using z,
    fun i _ => ?_⟩
  by_cases t : i < d
  · beta_reduce
    rw [min_eq_left t.le, min_eq_left (show i + 1 ≤ d from t)]
    exact s i t
  · beta_reduce
    rw [min_eq_right (show d ≤ i by omega), min_eq_right (show d ≤ i+1 by omega)]
    exact ⟨le_rfl, by rw [subgroupOf_self]; infer_instance⟩

lemma meet {A B : Subgroup G} (h : HasChain H A d) (k : HasChain K B d) :
    HasChain (H ⊓ K) (A ⊓ B) d := by
  obtain ⟨C,c,z,s⟩ := h
  obtain ⟨D,b,y,t⟩ := k
  refine ⟨fun i => C i ⊓ D i, by beta_reduce; rw [c,b], by beta_reduce; rw [z,y],
    fun i hi => ⟨inf_le_inf (s i hi).1 (t i hi).1, normalIn_iff.mpr ?_⟩⟩
  intro x hx w hw hw'
  exact ⟨normalIn_iff.mp (s i hi).2 x hx.1 w hw.1 hw'.1,
    normalIn_iff.mp (t i hi).2 x hx.2 w hw.2 hw'.2⟩

lemma auto (a : MulAut G) (h : IsDefect H d) : IsDefect (H.map a.toMonoidHom) d := by
  refine ⟨push _ a.surjective h.1, fun i hi => h.2 ?_⟩
  have t := pull a.toMonoidHom (show HasChain (H.map a.toMonoidHom) ⊤ i from hi)
  rwa [comap_map_eq_self_of_injective a.injective] at t

/-- All length bounds hold even for chains which do not realise the least length. -/
theorem certificate (H K : Subgroup G) (L : Subgroup F) (d e : ℕ) :
    (HasChain H K d → HasChain K ⊤ e → HasChain H ⊤ (d + e)) ∧
    (HasChain H ⊤ d → HasChain (H ⊓ K) K d ∧ (H ≤ K → HasChain H K d)) ∧
    (HasChain H ⊤ d → HasChain K ⊤ e → HasChain (H ⊓ K) ⊤ (max d e)) ∧
    (∀ f : G →* F, Function.Surjective f → HasChain H ⊤ d → HasChain (H.map f) ⊤ d) ∧
    (IsDefect H d → (∀ a : MulAut G, IsDefect (H.map a.toMonoidHom) d) ∧
      ∀ g : G, IsDefect (H.map (MulAut.conj g).toMonoidHom) d) ∧
    (∀ f : G →* F, HasChain L ⊤ d → HasChain (L.comap f) ⊤ d) := by
  refine ⟨append, fun h => ?_, fun h k => ?_, push, fun h =>
    ⟨fun a => auto a h, fun g => auto (MulAut.conj g) h⟩, pull⟩
  · have c : HasChain K K d := ⟨fun _ => K, rfl, rfl, fun _ _ =>
      ⟨le_rfl, by rw [subgroupOf_self]; infer_instance⟩⟩
    have m := meet h c
    rw [top_inf_eq] at m
    exact ⟨m, fun le => by rwa [inf_eq_left.mpr le] at m⟩
  · simpa using meet (pad h (le_max_left d e)) (pad k (le_max_right d e))

end Arche.Lessons.Astra.SeriesSubnormalSeries1.Chains
