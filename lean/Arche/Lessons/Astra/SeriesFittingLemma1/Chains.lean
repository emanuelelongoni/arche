import Arche.Lessons.GroupSeries.NormalEndomorphismDichotomy

namespace Arche.Lessons.Astra.SeriesFittingLemma1.Chains

open Arche.Lessons.GroupSeries.Defs
open Arche.Lessons.GroupSeries.NormalEndomorphismDichotomy

variable {G : Type*} [Group G] (f : G →* G)

abbrev K (n : ℕ) := (iter f n).ker
abbrev I (n : ℕ) := (iter f n).range

lemma kerMono : Monotone (K f) := by
  apply monotone_nat_of_le_succ
  intro i x hx
  change f (iter f i x) = 1
  rw [MonoidHom.mem_ker.mp hx,map_one]

lemma imageAnti : Antitone (I f) := by
  apply antitone_nat_of_succ_le
  rintro i _ ⟨x,rfl⟩
  exact ⟨f x,(iter_add f i 1 x).symm⟩

lemma kerStep (i : ℕ) : K f (i+1) = (K f i).comap f := by
  ext x
  change iter f (i+1) x = 1 ↔ iter f i (f x) = 1
  rw [iter_add]
  rfl

lemma imageStep (i : ℕ) : I f (i+1) = (I f i).map f := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,⟨y,rfl⟩,rfl⟩
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨y,rfl⟩

theorem kerStable {n : ℕ} (h : K f n = K f (n+1)) : ∀ m ≥ n, K f m = K f n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [kerStep,ih,← kerStep,h.symm]

theorem imageStable {n : ℕ} (h : I f n = I f (n+1)) : ∀ m ≥ n, I f m = I f n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [imageStep,ih,← imageStep,h.symm]

theorem kerStops (hmax : MaxOn G fun H => H.Normal) : ∃ n, K f n = K f (n+1) := by
  obtain ⟨n,hn⟩ := hmax (K f) (fun _ => MonoidHom.normal_ker _) (kerMono f)
  exact ⟨n,(hn _ n.le_succ).symm⟩

theorem imageStops (hmin : MinOn G fun H => H.Normal) (hf : NormalEnd f) :
    ∃ n, I f n = I f (n+1) := by
  obtain ⟨n,hn⟩ := hmin (I f) (fun i => range_normal (iter_normal hf i)) (imageAnti f)
  exact ⟨n,(hn _ n.le_succ).symm⟩

theorem imageStopsAll (hmin : MinOn G fun _ => True) : ∃ n, I f n = I f (n+1) := by
  obtain ⟨n,hn⟩ := hmin (I f) (fun _ => trivial) (imageAnti f)
  exact ⟨n,(hn _ n.le_succ).symm⟩

theorem split (n : ℕ) : I f n = I f (2*n) ↔
    ∀ x : G, ∃ y ∈ I f n, ∃ k ∈ K f n, y*k = x := by
  rw [two_mul]
  constructor
  · intro h x
    have m : iter f n x ∈ I f (n+n) := h ▸ (show iter f n x ∈ I f n from ⟨x,rfl⟩)
    obtain ⟨y,hy⟩ := m
    rw [iter_add] at hy
    refine ⟨iter f n y,⟨y,rfl⟩,(iter f n y)⁻¹*x,?_,mul_inv_cancel_left _ _⟩
    rw [K,MonoidHom.mem_ker,map_mul,map_inv,hy,inv_mul_cancel]
  · intro h
    refine le_antisymm ?_ (imageAnti f (Nat.le_add_right _ _))
    rintro _ ⟨x,rfl⟩
    obtain ⟨_,⟨y,rfl⟩,k,hk,rfl⟩ := h x
    exact ⟨y,by rw [iter_add,map_mul,MonoidHom.mem_ker.mp hk,mul_one]⟩

theorem meet (n : ℕ) : K f n = K f (2*n) ↔ I f n ⊓ K f n = ⊥ := by
  rw [two_mul]
  constructor
  · intro h
    apply (Subgroup.eq_bot_iff_forall _).mpr
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    have m : x ∈ K f (n+n) := (iter_add f n n x).trans hx
    rw [← h] at m
    exact m
  · intro h
    refine le_antisymm (kerMono f (Nat.le_add_right _ _)) ?_
    intro x hx
    have hk : iter f n x ∈ K f n := (iter_add f n n x).symm.trans hx
    exact (Subgroup.eq_bot_iff_forall _).mp h _ ⟨⟨x,rfl⟩,hk⟩

theorem certificate :
    (K f 0 = ⊥ ∧ I f 0 = ⊤ ∧ Monotone (K f) ∧ Antitone (I f) ∧
      (∀ n, (K f n).Normal) ∧ (NormalEnd f → ∀ n, (I f n).Normal)) ∧
    ((∀ {n}, K f n = K f (n+1) → ∀ m ≥ n, K f m = K f n) ∧
      (∀ {n}, I f n = I f (n+1) → ∀ m ≥ n, I f m = I f n)) ∧
    ((MaxOn G (fun H => H.Normal) → ∃ n, K f n = K f (n+1)) ∧
      (MinOn G (fun H => H.Normal) → NormalEnd f → ∃ n, I f n = I f (n+1)) ∧
      (MinOn G (fun _ => True) → ∃ n, I f n = I f (n+1))) ∧
    ∀ n, (I f n = I f (2*n) ↔ ∀ x : G, ∃ y ∈ I f n, ∃ k ∈ K f n, y*k = x) ∧
      (K f n = K f (2*n) ↔ I f n ⊓ K f n = ⊥) :=
  ⟨⟨(Subgroup.eq_bot_iff_forall _).mpr (fun _ h => h), MonoidHom.range_eq_top.mpr (fun x => ⟨x,rfl⟩),
    kerMono f,imageAnti f,fun _ => MonoidHom.normal_ker _,fun hf n => range_normal (iter_normal hf n)⟩,
    ⟨fun {_} => kerStable f,fun {_} => imageStable f⟩,
    ⟨kerStops f,imageStops f,imageStopsAll f⟩,fun n => ⟨split f n,meet f n⟩⟩

end Arche.Lessons.Astra.SeriesFittingLemma1.Chains
