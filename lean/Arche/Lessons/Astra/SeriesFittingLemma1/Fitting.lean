import Arche.Lessons.Astra.SeriesFittingLemma1.Chains

namespace Arche.Lessons.Astra.SeriesFittingLemma1.Fitting
open Arche.Lessons.GroupSeries.Defs
open Arche.Lessons.GroupSeries.NormalEndomorphismDichotomy
open Arche.Lessons.Astra.SeriesFittingLemma1.Chains
open Subgroup

variable {G W : Type*} [Group G] (f : G →* G)

def Stable (n : ℕ) := ∀ m ≥ n, K f m = K f n ∧ I f m = I f n

def Result (n : ℕ) : Prop :=
  IsDirectProduct (I f n) (K f n) ∧ Set.BijOn f (I f n) (I f n) ∧
  Set.MapsTo f (K f n) (K f n) ∧ (∀ x ∈ K f n, iter f n x = 1) ∧
  (∀ x, x ∈ I f n ↔ ∀ k, x ∈ I f k) ∧
  (∀ x, x ∈ K f n ↔ ∃ k, x ∈ K f k) ∧
  ∀ H L : Subgroup G, IsDirectProduct H L → Set.BijOn f H H → Set.MapsTo f L L →
    (∃ m, ∀ x ∈ L, iter f m x = 1) → H = I f n ∧ L = K f n

lemma common {a b : ℕ} (ha : ∀ m ≥ a, K f m = K f a) (hb : ∀ m ≥ b, I f m = I f b) :
    ∃ n, Stable f n :=
  ⟨max a b,fun m hm => ⟨(ha m (by omega)).trans (ha _ (by omega)).symm,
    (hb m (by omega)).trans (hb _ (by omega)).symm⟩⟩

lemma decompose (hf : NormalEnd f) (n : ℕ) (s : Stable f n) : Result f n := by
  have kl (m : ℕ) : K f m ≤ K f n := by
    rcases le_total m n with h|h
    · exact kerMono f h
    · exact le_of_eq (s _ h).1
  have il (m : ℕ) : I f n ≤ I f m := by
    rcases le_total m n with h|h
    · exact imageAnti f h
    · exact le_of_eq (s _ h).2.symm
  have dec := (Chains.split f n).mp (s (2*n) (by omega)).2.symm
  have dis := (meet f n).mp (s (2*n) (by omega)).1.symm
  have zero (x : G) (hi : x ∈ I f n) (hk : x ∈ K f n) : x = 1 :=
    mem_bot.mp (dis ▸ (show x ∈ I f n ⊓ K f n from ⟨hi,hk⟩))
  have onto : I f (n+1) = I f n := (s _ (Nat.le_succ n)).2
  refine ⟨⟨range_normal (iter_normal hf n),MonoidHom.normal_ker _,
    eq_top_iff.mpr (fun x _ => mem_sup_of_normal_right.mpr (dec x)),dis⟩,
    ⟨?_,?_,?_⟩,?_,fun _ hx => hx,fun x => ⟨fun h k => il k h,fun h => h n⟩,
    fun x => ⟨fun h => ⟨n,h⟩,by rintro ⟨k,h⟩; exact kl k h⟩,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact imageAnti f (Nat.le_succ n) (show f (iter f n x) ∈ I f (n+1) from ⟨x,rfl⟩)
  · intro x hx y hy e
    apply inv_mul_eq_one.mp
    apply zero _ (mul_mem (inv_mem hx) hy)
    apply kl 1
    change f (x⁻¹*y) = 1
    rw [map_mul,map_inv,e,inv_mul_cancel]
  · intro x hx
    change x ∈ I f n at hx
    rw [← onto] at hx
    obtain ⟨y,rfl⟩ := hx
    exact ⟨iter f n y,⟨y,rfl⟩,rfl⟩
  · intro x hx
    apply kl n.succ
    change f (iter f n (f x)) = 1
    have e : iter f n (f x) = f (iter f n x) := by
      change iter f n (iter f 1 x) = iter f 1 (iter f n x)
      rw [← iter_add,← iter_add,add_comm]
    rw [e,show iter f n x = 1 from hx,map_one,map_one]
  · rintro H L hd bj _ ⟨m,hm⟩
    have l : L ≤ K f n := fun x hx => kl m (show x ∈ K f m from hm x hx)
    have into (k : ℕ) : H ≤ I f k := by
      induction k with
      | zero => exact fun x _ => ⟨x,rfl⟩
      | succ k ih =>
        intro x hx
        obtain ⟨y,hy,rfl⟩ := bj.surjOn hx
        obtain ⟨z,rfl⟩ := ih hy
        exact ⟨z,rfl⟩
    have h := into n
    have : L.Normal := hd.2.1
    have pair (x : G) : ∃ y ∈ H, ∃ z ∈ L, y*z = x :=
      mem_sup_of_normal_right.mp (by rw [hd.2.2.1]; trivial)
    refine ⟨le_antisymm h ?_,le_antisymm l ?_⟩
    · intro x hx
      obtain ⟨y,hy,z,hz,rfl⟩ := pair x
      have zh : z ∈ I f n := by simpa using (I f n).mul_mem ((I f n).inv_mem (h hy)) hx
      rwa [zero z zh (l hz),mul_one]
    · intro x hx
      obtain ⟨y,hy,z,hz,rfl⟩ := pair x
      have yk : y ∈ K f n := by simpa using (K f n).mul_mem hx ((K f n).inv_mem (l hz))
      rwa [zero y (h hy) yk,one_mul]

theorem certificate (hf : NormalEnd f) (mx : MaxOn G fun H => H.Normal)
    (mn : MinOn G fun H => H.Normal) :
    (∃ n, Stable f n) ∧ ∀ n, Stable f n → Result f n := by
  obtain ⟨a,ha⟩ := kerStops f mx
  obtain ⟨b,hb⟩ := imageStops f mn hf
  exact ⟨common f (kerStable f ha) (imageStable f hb),decompose f hf⟩

theorem operators (op : W → G →* G) (f : G →* G) (hf : NormalEnd f)
    (hw : ∀ w x, f (op w x) = op w (f x))
    (mx : MaxOn G fun H => H.Normal ∧ Admissible op H)
    (mn : MinOn G fun H => H.Normal ∧ Admissible op H) :
    (∃ n, Stable f n) ∧ ∀ n, Stable f n → Result f n ∧
      Admissible op (I f n) ∧ Admissible op (K f n) := by
  have comm (w : W) (k : ℕ) (x : G) : iter f k (op w x) = op w (iter f k x) := by
    induction k with
    | zero => rfl
    | succ k ih => change f (iter f k _) = _; rw [ih,hw]; rfl
  have ker (k : ℕ) : Admissible op (K f k) := by
    intro w x hx
    change iter f k (op w x) = 1
    rw [comm,show iter f k x = 1 from hx,map_one]
  have im (k : ℕ) : Admissible op (I f k) := by
    rintro w _ ⟨x,rfl⟩
    exact ⟨op w x,comm w k x⟩
  obtain ⟨a,ha⟩ := mx (K f) (fun k => ⟨MonoidHom.normal_ker _,ker k⟩) (kerMono f)
  obtain ⟨b,hb⟩ := mn (I f) (fun k => ⟨range_normal (iter_normal hf k),im k⟩) (imageAnti f)
  exact ⟨common f ha hb,fun n s => ⟨decompose f hf n s,im n,ker n⟩⟩

end Arche.Lessons.Astra.SeriesFittingLemma1.Fitting
