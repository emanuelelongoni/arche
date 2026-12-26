import Arche.Lessons.GroupSeries.Defs

/-!
In an indecomposable group with Max-n and Min-n a normal endomorphism is nilpotent or an
automorphism; and the projection onto a factor of a proper decomposition is neither.
-/

namespace Arche.Lessons.GroupSeries.NormalEndomorphismDichotomy

open Arche.Lessons.GroupSeries.Defs

universe u

variable {G : Type u} [Group G]

/-- The power `fⁿ`, as an endomorphism. -/
def iter (f : G →* G) : ℕ → (G →* G)
  | 0 => MonoidHom.id G
  | n + 1 => f.comp (iter f n)

theorem iter_apply (f : G →* G) (n : ℕ) (x : G) : iter f n x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem iter_add (f : G →* G) (m n : ℕ) (x : G) : iter f (m + n) x = iter f m (iter f n x) := by
  simp only [iter_apply, Function.iterate_add_apply]

theorem iter_normal {f : G →* G} (hf : NormalEnd f) (n : ℕ) : NormalEnd (iter f n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => intro g x; change f (iter f n _) = _; rw [ih, hf]; rfl

theorem range_normal {f : G →* G} (hf : NormalEnd f) : f.range.Normal :=
  ⟨by rintro _ ⟨x, rfl⟩ g; exact ⟨g * x * g⁻¹, hf g x⟩⟩

/-- Fitting's lemma (grp.series.fitting-lemma), as far as it is used here: for some `n`, `G` is the
direct product of `im fⁿ` and `ker fⁿ`, and `f` restricts to a bijection of `im fⁿ`. -/
theorem fitting (hmax : MaxOn G fun H => H.Normal) (hmin : MinOn G fun H => H.Normal)
    {f : G →* G} (hf : NormalEnd f) : ∃ n, IsDirectProduct (iter f n).range (iter f n).ker ∧
      Set.BijOn f (iter f n).range (iter f n).range := by
  obtain ⟨a, ha⟩ := hmax (fun k => (iter f k).ker) (fun _ => MonoidHom.normal_ker _)
    (monotone_nat_of_le_succ fun k x hx => by
      change f (iter f k x) = 1
      rw [(MonoidHom.mem_ker).1 hx, map_one])
  obtain ⟨b, hb⟩ := hmin (fun k => (iter f k).range) (fun k => range_normal (iter_normal hf k))
    (antitone_nat_of_succ_le fun k => by
      rintro _ ⟨x, rfl⟩
      exact ⟨f x, by rw [iter_add f k 1 x]; rfl⟩)
  let n := max a b
  have hK : ∀ m ≥ n, (iter f m).ker = (iter f n).ker := fun m hm =>
    (ha m ((le_max_left a b).trans hm)).trans (ha n (le_max_left a b)).symm
  have hI : ∀ m ≥ n, (iter f m).range = (iter f n).range := fun m hm =>
    (hb m ((le_max_right a b).trans hm)).trans (hb n (le_max_right a b)).symm
  have meet : ∀ x ∈ (iter f n).range, x ∈ (iter f n).ker → x = 1 := by
    rintro _ ⟨x, rfl⟩ hx
    have : x ∈ (iter f (n + n)).ker := (iter_add f n n x).trans hx
    rwa [hK _ (Nat.le_add_left n n)] at this
  refine ⟨n, ⟨range_normal (iter_normal hf n), MonoidHom.normal_ker _, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- correct `x` by an element of the image, so that it falls into the kernel
    refine eq_top_iff.2 fun x _ => ?_
    have : iter f n x ∈ (iter f (n + n)).range := hI _ (Nat.le_add_left n n) ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := this
    rw [iter_add] at hy
    have hk : (iter f n y)⁻¹ * x ∈ (iter f n).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hy, inv_mul_cancel]
    have hi : iter f n y ∈ (iter f n).range := ⟨y, rfl⟩
    simpa using mul_mem (Subgroup.mem_sup_left (T := (iter f n).ker) hi)
      (Subgroup.mem_sup_right (S := (iter f n).range) hk)
  · exact (Subgroup.eq_bot_iff_forall _).2 fun x hx => meet x hx.1 hx.2
  · rintro _ ⟨x, rfl⟩
    exact ⟨f x, by
      change iter f n (iter f 1 x) = iter f 1 (iter f n x)
      rw [← iter_add, ← iter_add, add_comm]⟩
  · intro x hx y hy hxy
    have hk : x⁻¹ * y ∈ (iter f n).ker := by
      rw [← hK (n + 1) n.le_succ, MonoidHom.mem_ker, iter_add f n 1]
      change iter f n (f (x⁻¹ * y)) = 1
      rw [map_mul, map_inv, hxy, inv_mul_cancel, map_one]
    exact inv_mul_eq_one.1 (meet _ (mul_mem (inv_mem hx) hy) hk)
  · rintro x hx
    rw [SetLike.mem_coe, ← hI (n + 1) n.le_succ] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨iter f n y, ⟨y, rfl⟩, rfl⟩

/-- A nilpotent endomorphism of a group other than `1` is not injective. -/
theorem not_injective_of_nilpotent [Nontrivial G] {f : G →* G} (h : NilpotentEnd f) :
    ¬ Function.Injective f := fun hi => by
  obtain ⟨m, _, hm⟩ := h
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact hx (hi.iterate m ((hm x).trans (hm 1).symm))

/-- grp.series.eg-projections-and-their-sum: the projection `ab ↦ a` of `G = A × B` is a normal
endomorphism, neither nilpotent nor an automorphism if `A ≠ 1` and `B ≠ 1`. -/
theorem projection {A B : Subgroup G} (h : IsDirectProduct A B) (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    ∃ f : G →* G, (∀ a ∈ A, ∀ b ∈ B, f (a * b) = a) ∧ NormalEnd f ∧ ¬ NilpotentEnd f ∧
      ¬ Function.Bijective f := by
  obtain ⟨nA, nB, hs, hi⟩ := h
  have comm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := fun a ha b hb =>
    Subgroup.commute_of_normal_of_disjoint A B nA nB (disjoint_iff.2 hi) a b ha hb
  have dec : ∀ x : G, ∃ a ∈ A, ∃ b ∈ B, a * b = x := fun x => by
    have hx : x ∈ ((A ⊔ B : Subgroup G) : Set G) := hs ▸ Set.mem_univ x
    rwa [Subgroup.mul_normal] at hx
  have uniq : ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, a * b = a' * b' → a = a' :=
    fun a ha b hb a' ha' b' hb' e => by
      have e' : a'⁻¹ * a = b' * b⁻¹ := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e]; group
      have : a'⁻¹ * a ∈ (A ⊓ B : Subgroup G) :=
        ⟨A.mul_mem (A.inv_mem ha') ha, e' ▸ B.mul_mem hb' (B.inv_mem hb)⟩
      rw [hi, Subgroup.mem_bot] at this
      exact (inv_mul_eq_one.1 this).symm
  choose p hp q hq hpq using dec
  have val : ∀ a ∈ A, ∀ b ∈ B, p (a * b) = a := fun a ha b hb =>
    uniq _ (hp _) _ (hq _) a ha b hb (hpq _)
  let f : G →* G := MonoidHom.mk' p fun x y => by
    have e : x * y = (p x * p y) * (q x * q y) := by
      conv_lhs => rw [← hpq x, ← hpq y]
      rw [mul_assoc, ← mul_assoc (q x), ← comm _ (hp y) _ (hq x)]; group
    rw [e, val _ (mul_mem (hp x) (hp y)) _ (mul_mem (hq x) (hq y))]
  have hf : ∀ a ∈ A, ∀ b ∈ B, f (a * b) = a := val
  have fA : ∀ a ∈ A, f a = a := fun a ha => by simpa using hf a ha 1 B.one_mem
  have fB : ∀ b ∈ B, f b = 1 := fun b hb => by simpa using hf 1 A.one_mem b hb
  refine ⟨f, hf, fun g x => ?_, ?_, fun h => ?_⟩
  · have e : g * x * g⁻¹ = (g * p x * g⁻¹) * (g * q x * g⁻¹) := by
      conv_lhs => rw [← hpq x]
      group
    rw [e, hf _ (nA.conj_mem _ (hp x) g) _ (nB.conj_mem _ (hq x) g)]
    change g * f x * g⁻¹ = _
    rfl
  · rintro ⟨m, _, hm⟩
    obtain ⟨a, ha⟩ := (Subgroup.ne_bot_iff_exists_ne_one (H := A)).1 hA
    exact ha (Subtype.ext ((Function.iterate_fixed (fA a a.2) m).symm.trans (hm a)))
  · obtain ⟨b, hb⟩ := (Subgroup.ne_bot_iff_exists_ne_one (H := B)).1 hB
    exact hb (Subtype.ext (h.1 ((fB b b.2).trans (map_one f).symm)))

/-- The dichotomy, and its two consequences. -/
theorem dichotomy (hG : Indecomposable G) (hmax : MaxOn G fun H => H.Normal)
    (hmin : MinOn G fun H => H.Normal) (f : G →* G) (hf : NormalEnd f) :
    Xor (NilpotentEnd f) (Function.Bijective f) ∧
      (¬ Function.Injective f → NilpotentEnd f) ∧ (¬ Function.Surjective f → NilpotentEnd f) := by
  have := hG.1
  have h : NilpotentEnd f ∨ Function.Bijective f := by
    obtain ⟨n, hd, hb⟩ := fitting hmax hmin hf
    by_cases hH : (iter f n).range = ⊥
    · refine .inl ⟨n, ?_, fun x => ?_⟩
      · by_contra h0
        obtain rfl : n = 0 := by omega
        have : (iter f 0).range = ⊤ := MonoidHom.range_eq_top.2 fun x => ⟨x, rfl⟩
        exact top_ne_bot (this.symm.trans hH)
      · rw [← iter_apply]
        exact (Subgroup.eq_bot_iff_forall _).1 hH _ ⟨x, rfl⟩
    · have hK : (iter f n).ker = ⊥ := by
        by_contra hK
        exact hG.2 ⟨_, _, hH, hK, hd⟩
      have hT : (iter f n).range = ⊤ := by have := hd.2.2.1; rwa [hK, sup_bot_eq] at this
      rw [hT, Subgroup.coe_top] at hb
      exact .inr (Set.bijOn_univ.1 hb)
  refine ⟨?_, fun hi => h.resolve_right fun h' => hi h'.1, fun hs => h.resolve_right fun h' =>
    hs h'.2⟩
  rcases h with h | h
  · exact .inl ⟨h, fun h' => not_injective_of_nilpotent h h'.1⟩
  · exact .inr ⟨h, fun h' => not_injective_of_nilpotent h' h.1⟩

/-- grp.series.indecomposable-normal-endomorphisms.proof-one-factor-must-be-trivial: the dichotomy
with its consequences, the converse without chain conditions, and the resulting equivalence. -/
theorem normal_endomorphisms_of_indecomposable (G : Type u) [Group G] :
    (Indecomposable G → MaxOn G (fun H => H.Normal) → MinOn G (fun H => H.Normal) →
      ∀ f : G →* G, NormalEnd f → Xor (NilpotentEnd f) (Function.Bijective f) ∧
        (¬ Function.Injective f → NilpotentEnd f) ∧ (¬ Function.Surjective f → NilpotentEnd f)) ∧
    (∀ A B : Subgroup G, IsDirectProduct A B → A ≠ ⊥ → B ≠ ⊥ →
      ∃ f : G →* G, (∀ a ∈ A, ∀ b ∈ B, f (a * b) = a) ∧ NormalEnd f ∧ ¬ NilpotentEnd f ∧
        ¬ Function.Bijective f) ∧
    (Nontrivial G → MaxOn G (fun H => H.Normal) → MinOn G (fun H => H.Normal) →
      (Indecomposable G ↔
        ∀ f : G →* G, NormalEnd f → NilpotentEnd f ∨ Function.Bijective f)) := by
  refine ⟨dichotomy, fun A B => projection, fun hn hmax hmin => ⟨fun h f hf => ?_, fun h => ?_⟩⟩
  · exact (dichotomy h hmax hmin f hf).1.or
  · refine ⟨hn, ?_⟩
    rintro ⟨A, B, hA, hB, hd⟩
    obtain ⟨f, _, hf, h1, h2⟩ := projection hd hA hB
    exact (h f hf).elim h1 h2

end Arche.Lessons.GroupSeries.NormalEndomorphismDichotomy
