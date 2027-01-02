import Arche.Lessons.Permutations.FinitaryInSymmetric
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic

/-! # The normal subgroups of the group of all permutations of `ℕ`

Certificate for `grp.renaming.normal-in-sym.proof`. The groups `FSym(ℕ)` and `FAlt(ℕ)` are `finitary ℕ`
and `evenFinitary ℕ` of `Arche.Lessons.Permutations.FinitaryInSymmetric`. -/

namespace Arche.Lessons.Next.N2Renaming.NormalInSym

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.FinitaryInSymmetric
open Arche.Lessons.Permutations

/-- An exchange with room: `t² = e`, and `t` moves infinitely many numbers and leaves infinitely many
alone. -/
def Room (t : Perm ℕ) : Prop := t * t = 1 ∧ (moved t).Infinite ∧ (moved t)ᶜ.Infinite

/-- On the indices: exchange `4k + 1` and `4k + 2` for all `k ≥ 0`. -/
def quarter : Perm ℕ where
  toFun i := if i % 4 = 1 then i + 1 else if i % 4 = 2 then i - 1 else i
  invFun i := if i % 4 = 1 then i + 1 else if i % 4 = 2 then i - 1 else i
  left_inv i := by grind
  right_inv i := by grind

theorem quarter_apply (i : ℕ) :
    quarter i = if i % 4 = 1 then i + 1 else if i % 4 = 2 then i - 1 else i := rfl

theorem quarter_one (k : ℕ) : quarter (4 * k + 1) = 4 * k + 2 := by rw [quarter_apply]; grind

theorem quarter_three (k : ℕ) : quarter (4 * k + 3) = 4 * k + 3 := by rw [quarter_apply]; grind

theorem quarter_sq : quarter * quarter = 1 := Equiv.ext quarter.left_inv

/-- `quarter` on the numbers `a 0, a 1, …`. -/
noncomputable def along (a : ℕ ↪ ℕ) : Perm ℕ := viaEmbeddingHom a quarter

theorem along_apply (a : ℕ ↪ ℕ) (i : ℕ) : along a (a i) = a (quarter i) := viaEmbedding_apply _ _ _

theorem along_off (a : ℕ ↪ ℕ) {z : ℕ} (hz : z ∉ Set.range a) : along a z = z :=
  viaEmbedding_apply_of_notMem _ _ _ hz

theorem along_sq (a : ℕ ↪ ℕ) : along a * along a = 1 := by
  unfold along; rw [← map_mul, quarter_sq, map_one]

/-- A permutation with square `e` that does the same as `quarter` on numbers `a i` has room. -/
theorem room_of {t : Perm ℕ} (sq : t * t = 1) (a : ℕ ↪ ℕ) (h : ∀ i, t (a i) = a (quarter i)) :
    Room t := by
  refine ⟨sq, ?_, ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun k => a (4 * k + 1))
      (fun j k e => by have := a.injective e; omega) fun k => ?_
    change t (a (4 * k + 1)) ≠ a (4 * k + 1)
    rw [h, quarter_one, a.injective.ne_iff]
    omega
  · refine Set.infinite_of_injective_forall_mem (f := fun k => a (4 * k + 3))
      (fun j k e => by have := a.injective e; omega) fun k => ?_
    exact not_not.2 (by rw [h, quarter_three])

/-- Step 1: the numbers `a 0, a 1, …`, chosen one after the other. -/
theorem choose_numbers {σ : Perm ℕ} (inf : (moved σ).Infinite) :
    ∃ a : ℕ ↪ ℕ, ∀ i j, a i ≠ σ (a j) := by
  classical
  obtain ⟨a, ha, later⟩ := exists_seq_of_forall_finset_exists (fun v => σ v ≠ v)
    (fun u v => v ≠ u ∧ v ≠ σ u ∧ v ≠ σ⁻¹ u) (fun s _ => by
      obtain ⟨v, hv, out⟩ := inf.exists_notMem_finset (s ∪ s.image σ ∪ s.image fun u => σ⁻¹ u)
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at out
      exact ⟨v, hv, fun u hu => ⟨fun e => out.1.1 (e ▸ hu), fun e => out.1.2 u hu e.symm,
        fun e => out.2 u hu e.symm⟩⟩)
  have inj : Function.Injective a := fun i j e => by
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e.symm (later i j h).1
    · exact h
    · exact absurd e (later j i h).1
  refine ⟨⟨a, inj⟩, fun i j e => ?_⟩
  change a i = σ (a j) at e
  rcases lt_trichotomy i j with h | rfl | h
  · exact (later i j h).2.2 (by rw [e]; exact (σ.symm_apply_apply _).symm)
  · exact ha i e.symm
  · exact (later j i h).2.1 e

/-- Step 1: a normal subgroup with a permutation that moves infinitely many numbers contains an
exchange with room. -/
theorem step1 {N : Subgroup (Perm ℕ)} (hN : N.Normal) {σ : Perm ℕ} (hσ : σ ∈ N)
    (inf : (moved σ).Infinite) : ∃ t ∈ N, Room t := by
  obtain ⟨a, apart⟩ := choose_numbers inf
  let g := along a
  let b := σ * g⁻¹ * σ⁻¹
  have gg : g * g = 1 := along_sq a
  have gi : g⁻¹ = g := inv_eq_of_mul_eq_one_left gg
  have bb : b * b = 1 := by
    calc b * b = σ * (g * g)⁻¹ * σ⁻¹ := by simp only [b]; group
      _ = 1 := by rw [gg]; group
  -- the second factor leaves the numbers `a i` alone
  have ba (i : ℕ) : b (a i) = a i := by
    change σ (g⁻¹ (σ⁻¹ (a i))) = a i
    rw [gi, show g (σ⁻¹ (a i)) = σ⁻¹ (a i) from along_off a ?_]
    · exact σ.apply_symm_apply _
    · rintro ⟨j, hj⟩
      exact apart i j (by rw [hj]; exact (σ.apply_symm_apply _).symm)
  have commute : b * g = g * b := by
    ext z
    change b (g z) = g (b z)
    by_cases hz : z ∈ Set.range a
    · obtain ⟨i, rfl⟩ := hz
      rw [ba, show g (a i) = a (quarter i) from along_apply a i, ba]
    · rw [show g z = z from along_off a hz, show g (b z) = b z from along_off a ?_]
      rintro ⟨j, hj⟩
      exact hz ⟨j, b.injective (by rw [ba, hj])⟩
  refine ⟨g * b, ?_, room_of ?_ a fun i => ?_⟩
  · -- the second form
    have : g * b = g * σ * g⁻¹ * σ⁻¹ := by simp only [b]; group
    rw [this]
    exact mul_mem (hN.conj_mem σ hσ g) (inv_mem hσ)
  · calc g * b * (g * b) = g * (b * g) * b := by group
      _ = (g * g) * (b * b) := by rw [commute]; group
      _ = 1 := by rw [gg, bb, one_mul]
  · change g (b (a i)) = _
    rw [ba]
    exact along_apply a i

theorem sq_apply {t : Perm ℕ} (sq : t * t = 1) (z : ℕ) : t (t z) = z :=
  congrArg (fun p : Perm ℕ => p z) sq

/-- The smaller numbers of the pairs of `t`. -/
def smaller (t : Perm ℕ) : Set ℕ := {z | z < t z}

theorem smaller_infinite {t : Perm ℕ} (sq : t * t = 1) (inf : (moved t).Infinite) :
    (smaller t).Infinite := by
  intro fin
  refine inf ((fin.union (fin.image t)).subset fun z hz => ?_)
  rcases lt_or_gt_of_ne (show t z ≠ z from hz) with h | h
  · exact .inr ⟨t z, by change t z < t (t z); rwa [sq_apply sq], sq_apply sq z⟩
  · exact .inl h

theorem enumerate {S : Set ℕ} (h : S.Infinite) : Nonempty (ℕ ≃ S) :=
  have := h.to_subtype
  nonempty_equiv_of_countable

/-- Step 2: an exchange with room consists of infinitely many pairs, with names `(k, false)` and
`(k, true)`, and of infinitely many fixed numbers, with names `k`. -/
theorem form {t : Perm ℕ} (room : Room t) : ∃ f : (ℕ × Bool) ⊕ ℕ ≃ ℕ,
    (∀ k b, t (f (.inl (k, b))) = f (.inl (k, !b))) ∧ ∀ k, t (f (.inr k)) = f (.inr k) := by
  obtain ⟨sq, inf, fixed⟩ := room
  obtain ⟨p⟩ := enumerate (smaller_infinite sq inf)
  obtain ⟨q⟩ := enumerate fixed
  have hp (k : ℕ) : (p k : ℕ) < t (p k) := (p k).property
  have hq (k : ℕ) : t (q k) = q k := not_not.1 (q k).property
  let f : (ℕ × Bool) ⊕ ℕ → ℕ :=
    Sum.elim (fun x => bif x.2 then t (p x.1) else p x.1) fun k => q k
  have inj : Function.Injective f := by
    have pin {j k : ℕ} (e : (p j : ℕ) = p k) : j = k := p.injective (Subtype.ext e)
    rintro (⟨j, _ | _⟩ | j) (⟨k, _ | _⟩ | k) e
    · obtain rfl := pin e; rfl
    · have e : (p j : ℕ) = t (p k) := e
      have h1 := hp j
      rw [e, sq_apply sq] at h1
      have := hp k
      omega
    · have e : (p j : ℕ) = q k := e
      have := hp j
      rw [e, hq] at this
      omega
    · have e : t (p j) = (p k : ℕ) := e
      have h1 := hp k
      rw [← e, sq_apply sq] at h1
      have := hp j
      omega
    · obtain rfl := pin (t.injective e); rfl
    · have e : t (p j) = q k := e
      have h1 := hq k
      rw [← e, sq_apply sq] at h1
      have := hp j
      omega
    · have e : (q j : ℕ) = p k := e
      have := hp k
      rw [← e, hq] at this
      omega
    · have e : (q j : ℕ) = t (p k) := e
      have h1 := hq j
      rw [e, sq_apply sq] at h1
      have := hp k
      omega
    · have e : (q j : ℕ) = q k := e
      rw [q.injective (Subtype.ext e)]
  have onto : Function.Surjective f := by
    intro z
    rcases lt_trichotomy (t z) z with h | h | h
    · obtain ⟨k, hk⟩ := p.surjective ⟨t z, by change t z < t (t z); rwa [sq_apply sq]⟩
      refine ⟨.inl (k, true), ?_⟩
      change t (p k) = z
      rw [hk, sq_apply sq]
    · obtain ⟨k, hk⟩ := q.surjective ⟨z, not_not.2 h⟩
      exact ⟨.inr k, congrArg Subtype.val hk⟩
    · obtain ⟨k, hk⟩ := p.surjective ⟨z, h⟩
      exact ⟨.inl (k, false), congrArg Subtype.val hk⟩
  refine ⟨Equiv.ofBijective f ⟨inj, onto⟩, ?_, hq⟩
  rintro k (_ | _)
  · rfl
  · exact sq_apply sq _

/-- Step 2: a normal subgroup with one exchange with room contains all of them. -/
theorem step2 {N : Subgroup (Perm ℕ)} (hN : N.Normal) {t t' : Perm ℕ} (ht : t ∈ N) (room : Room t)
    (room' : Room t') : t' ∈ N := by
  obtain ⟨f, f1, f2⟩ := form room
  obtain ⟨f', f1', f2'⟩ := form room'
  let h : Perm ℕ := f.symm.trans f'
  have hf (x) : h (f x) = f' x := congrArg f' (f.symm_apply_apply x)
  have conj : h * t * h⁻¹ = t' := by
    rw [mul_inv_eq_iff_eq_mul]
    ext z
    obtain ⟨x, rfl⟩ := f.surjective z
    change h (t (f x)) = t' (h (f x))
    rcases x with ⟨k, b⟩ | k
    · rw [f1, hf, hf, f1']
    · rw [f2, hf, f2']
  exact conj ▸ hN.conj_mem t ht h

open scoped Classical in
/-- The part of `t` on a set `Q` that `t` keeps. -/
noncomputable def part (t : Perm ℕ) (sq : t * t = 1) (Q : Set ℕ) (keep : ∀ z ∈ Q, t z ∈ Q) :
    Perm ℕ :=
  Function.Involutive.toPerm (fun z => if z ∈ Q then t z else z) fun z => by
    by_cases h : z ∈ Q
    · simp only [ite_eq_left h, ite_eq_left (keep z h), sq_apply sq]
    · simp only [ite_eq_right h]

/-- Step 3: then it contains every `t` with `t² = e`. -/
theorem step3 {N : Subgroup (Perm ℕ)} (all : ∀ t, Room t → t ∈ N) {t : Perm ℕ} (sq : t * t = 1) :
    t ∈ N := by
  by_cases inf : (moved t).Infinite
  · -- divide the pairs into two infinite parts
    obtain ⟨p⟩ := enumerate (smaller_infinite sq inf)
    have hp (k : ℕ) : (p k : ℕ) < t (p k) := (p k).property
    let Q : Set ℕ := {z | ∃ k, z = p (2 * k) ∨ z = t (p (2 * k))}
    have keep : ∀ z ∈ Q, t z ∈ Q := by
      rintro z ⟨k, rfl | rfl⟩
      · exact ⟨k, .inr rfl⟩
      · exact ⟨k, .inl (sq_apply sq _)⟩
    have keep' : ∀ z ∈ Qᶜ, t z ∈ Qᶜ := fun z hz h => hz (sq_apply sq z ▸ keep _ h)
    have evenIn (k : ℕ) : (p (2 * k) : ℕ) ∈ Q := ⟨k, .inl rfl⟩
    have oddOut (k : ℕ) : (p (2 * k + 1) : ℕ) ∉ Q := by
      rintro ⟨j, e | e⟩
      · have := p.injective (Subtype.ext e); omega
      · have h1 := hp (2 * k + 1)
        rw [e, sq_apply sq] at h1
        have := hp (2 * j)
        omega
    have inj0 : Function.Injective fun k => (p (2 * k) : ℕ) := fun j k e => by
      have := p.injective (Subtype.ext e); omega
    have inj1 : Function.Injective fun k => (p (2 * k + 1) : ℕ) := fun j k e => by
      have := p.injective (Subtype.ext e); omega
    have in1 {z : ℕ} (h : z ∈ Q) : part t sq Q keep z = t z := ite_eq_left h
    have out1 {z : ℕ} (h : z ∉ Q) : part t sq Q keep z = z := ite_eq_right h
    have in2 {z : ℕ} (h : z ∉ Q) : part t sq Qᶜ keep' z = t z := ite_eq_left h
    have out2 {z : ℕ} (h : z ∈ Q) : part t sq Qᶜ keep' z = z := ite_eq_right (not_not.2 h)
    have r1 : Room (part t sq Q keep) := by
      refine ⟨Equiv.ext (part t sq Q keep).left_inv,
        Set.infinite_of_injective_forall_mem inj0 fun k => ?_,
        Set.infinite_of_injective_forall_mem inj1 fun k => not_not.2 (out1 (oddOut k))⟩
      change part t sq Q keep _ ≠ _
      rw [in1 (evenIn k)]
      exact (hp _).ne'
    have r2 : Room (part t sq Qᶜ keep') := by
      refine ⟨Equiv.ext (part t sq Qᶜ keep').left_inv,
        Set.infinite_of_injective_forall_mem inj1 fun k => ?_,
        Set.infinite_of_injective_forall_mem inj0 fun k => not_not.2 (out2 (evenIn k))⟩
      change part t sq Qᶜ keep' _ ≠ _
      rw [in2 (oddOut k)]
      exact (hp _).ne'
    have product : t = part t sq Q keep * part t sq Qᶜ keep' := by
      ext z
      rw [Perm.mul_apply]
      by_cases h : z ∈ Q
      · rw [out2 h, in1 h]
      · rw [in2 h, out1 (keep' z h)]
    rw [product]
    exact mul_mem (all _ r1) (all _ r2)
  · -- exchange infinitely many fixed numbers of `t`
    have fixed : (moved t)ᶜ.Infinite := (Set.not_infinite.1 inf).infinite_compl
    obtain ⟨q⟩ := enumerate fixed
    let a : ℕ ↪ ℕ := q.toEmbedding.trans (Function.Embedding.subtype _)
    have ta (i : ℕ) : t (a i) = a i := not_not.1 (q i).property
    let v := along a
    have vv : v * v = 1 := along_sq a
    have tv : t * v = v * t := by
      ext z
      change t (v z) = v (t z)
      by_cases hz : z ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hz
        rw [ta, show v (a i) = a (quarter i) from along_apply a i, ta]
      · rw [show v z = z from along_off a hz, show v (t z) = t z from along_off a ?_]
        rintro ⟨j, hj⟩
        exact hz ⟨j, t.injective (by rw [ta, hj])⟩
    have r1 : Room v := room_of vv a (along_apply a)
    have r2 : Room (t * v) := by
      refine room_of ?_ a fun i => ?_
      · calc t * v * (t * v) = t * (v * t) * v := by group
          _ = (t * t) * (v * v) := by rw [← tv]; group
          _ = 1 := by rw [sq, vv, one_mul]
      · change t (v (a i)) = _
        rw [show v (a i) = a (quarter i) from along_apply a i, ta]
    have product : t = t * v * v := by rw [mul_assoc, vv, mul_one]
    rw [product]
    exact mul_mem (all _ r2) (all _ r1)

/-- Step 4: every permutation is a product of two permutations whose squares are `e`. In each cycle
one point `x₀` is chosen, `xᵢ = ρ^i(x₀)`, and the two factors are `xᵢ ↦ x₋ᵢ` and `xᵢ ↦ x₁₋ᵢ`. -/
theorem two_reversals {X : Type*} (ρ : Perm X) :
    ∃ r r' : Perm X, r * r = 1 ∧ r' * r' = 1 ∧ ρ = r' * r := by
  let S := SameCycle.setoid ρ
  let c (n : X) : X := (Quotient.mk S n).out
  have hc (n : X) : ρ.SameCycle (c n) n := Quotient.mk_out (s := S) n
  choose i hi using hc
  let R (n : X) : X := (ρ ^ (-i n)) (c n)
  -- `R` is well defined on the names
  have key (j : ℤ) (n : X) : R ((ρ ^ j) (c n)) = (ρ ^ (-j)) (c n) := by
    set m := (ρ ^ j) (c n) with hm
    have cm : c m = c n := by
      refine congrArg Quotient.out (Quotient.sound (s := S) ?_)
      exact (SameCycle.symm ⟨j, hm.symm⟩ : ρ.SameCycle m (c n)).trans ⟨i n, hi n⟩
    have two : (ρ ^ i m) (c n) = (ρ ^ j) (c n) := by rw [← cm, hi m, cm]
    change (ρ ^ (-i m)) (c m) = _
    rw [cm]
    have := congrArg (ρ ^ (-j - i m)) two
    rw [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add, ← zpow_add] at this
    rw [show -j - i m + i m = -j by ring, show -j - i m + j = -i m by ring] at this
    exact this.symm
  have inv : Function.Involutive R := fun n => by
    change R ((ρ ^ (-i n)) (c n)) = n
    rw [key, neg_neg, hi]
  let r : Perm X := inv.toPerm
  refine ⟨r, ρ * r, Equiv.ext inv, Equiv.ext fun n => ?_, ?_⟩
  · change ρ (R (ρ ((ρ ^ (-i n)) (c n)))) = n
    have next (j : ℤ) : ρ ((ρ ^ j) (c n)) = (ρ ^ (1 + j)) (c n) := by
      rw [zpow_add, zpow_one]; rfl
    rw [next, key, next, show 1 + -(1 + -i n) = i n by ring, hi]
  · rw [mul_assoc, show r * r = 1 from Equiv.ext inv, mul_one]

/-- Steps 1 to 4: a normal subgroup with a permutation that moves infinitely many numbers is
everything. -/
theorem everything {N : Subgroup (Perm ℕ)} (hN : N.Normal) {σ : Perm ℕ} (hσ : σ ∈ N)
    (inf : (moved σ).Infinite) : N = ⊤ := by
  obtain ⟨t, ht, room⟩ := step1 hN hσ inf
  refine (Subgroup.eq_top_iff' N).2 fun ρ => ?_
  obtain ⟨r, r', hr, hr', rfl⟩ := two_reversals ρ
  exact mul_mem (step3 (fun _ => step2 hN ht room) hr') (step3 (fun _ => step2 hN ht room) hr)

/-- `grp.permutations.finitary-alternating-group-simple` for `ℕ`. -/
theorem falt_simple : IsSimpleGroup (evenFinitary ℕ) := by
  classical
  obtain ⟨v, hv⟩ := Infinite.exists_subset_card_eq ℕ 5
  rw [evenFinitary_eq_finitaryAlt]
  exact FinitaryAlternating.simple_of_five v hv.ge

/-- The sign on `FSym(ℕ)`: `FAlt(ℕ)` is its kernel. -/
theorem exists_sign : ∃ s : finitary ℕ →* ℤˣ,
    ∀ σ (hσ : σ ∈ finitary ℕ), σ ∈ evenFinitary ℕ ↔ s ⟨σ, hσ⟩ = 1 := by
  refine ⟨@finSign ℕ fun a b => Classical.propDecidable (a = b), fun σ hσ => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨⟨τ, _⟩, h, rfl⟩
    exact h
  · exact ⟨⟨σ, hσ⟩, h, rfl⟩

/-- Step 5: a normal subgroup of `FSym(ℕ)`. -/
theorem step5 {N : Subgroup (Perm ℕ)} (hN : N.Normal) (le : N ≤ finitary ℕ) :
    N = ⊥ ∨ N = evenFinitary ℕ ∨ N = finitary ℕ := by
  have simple := falt_simple
  have normal : (N.subgroupOf (evenFinitary ℕ)).Normal := hN.subgroupOf _
  rcases normal.eq_bot_or_eq_top with bot | top
  · -- the sign is injective on `N`
    left
    obtain ⟨s, even_iff⟩ := exists_sign
    have meet {y : Perm ℕ} (hy : y ∈ N) (e : y ∈ evenFinitary ℕ) : y = 1 := by
      have : (⟨y, e⟩ : evenFinitary ℕ) ∈ N.subgroupOf (evenFinitary ℕ) := hy
      rw [bot, Subgroup.mem_bot] at this
      exact congrArg Subtype.val this
    have injective {y z : Perm ℕ} (hy : y ∈ N) (hz : z ∈ N)
        (same : s ⟨y, le hy⟩ = s ⟨z, le hz⟩) : y = z := by
      have m := mul_mem hy (inv_mem hz)
      refine mul_inv_eq_one.1 (meet m ((even_iff _ (le m)).2 ?_))
      have split : (⟨y * z⁻¹, le m⟩ : finitary ℕ) = ⟨y, le hy⟩ * ⟨z, le hz⟩⁻¹ := rfl
      rw [split, map_mul, map_inv, same, mul_inv_cancel]
    have two {y z : Perm ℕ} (hy : y ∈ N) (hz : z ∈ N) (y1 : y ≠ 1) (z1 : z ≠ 1) : y = z := by
      have odd {x : Perm ℕ} (hx : x ∈ N) (x1 : x ≠ 1) :
          s ⟨x, le hx⟩ = -1 :=
        (Int.units_eq_one_or _).resolve_left fun e => x1 (meet hx ((even_iff _ _).2 e))
      exact injective hy hz ((odd hy y1).trans (odd hz z1).symm)
    rw [Subgroup.eq_bot_iff_forall]
    intro z hz
    by_contra z1
    obtain ⟨p, hp⟩ : ∃ p, z p ≠ p := by
      by_contra h
      exact z1 (Equiv.ext fun a => not_not.1 fun e => h ⟨a, e⟩)
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({p, z p} : Finset ℕ)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    let h := swap (z p) u
    have hh : (h * z * h⁻¹) p = u := by
      change h (z (h⁻¹ p)) = u
      rw [show h⁻¹ p = p from swap_apply_of_ne_of_ne hp.symm (Ne.symm hu.1)]
      exact swap_apply_left _ _
    have same : h * z * h⁻¹ = z := two (hN.conj_mem z hz h) hz (by simpa using z1) z1
    rw [same] at hh
    exact hu.2 hh.symm
  · -- the index of `FAlt(ℕ)` in `FSym(ℕ)` is two
    right
    have above : evenFinitary ℕ ≤ N := Subgroup.subgroupOf_eq_top.1 top
    have index := Subgroup.relIndex_mul_relIndex _ _ _ above le
    rw [index_two] at index
    have : (evenFinitary ℕ).relIndex N = 1 ∨ N.relIndex (finitary ℕ) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 ⟨_, index.symm⟩ with h | h
      · exact .inl h
      · rw [h] at index; right; omega
    rcases this with h | h
    · exact .inl (le_antisymm (Subgroup.relIndex_eq_one.1 h) above)
    · exact .inr (le_antisymm le (Subgroup.relIndex_eq_one.1 h))

/-- `grp.renaming.normal-in-sym.proof`: the normal subgroups of `Sym(ℕ)` are exactly `{e}`,
`FAlt(ℕ)`, `FSym(ℕ)` and `Sym(ℕ)`; these are different; and if `σ` moves infinitely many numbers, then
every permutation is a product of finitely many conjugates of `σ` and of `σ⁻¹`. -/
theorem normal_in_sym :
    (∀ N : Subgroup (Perm ℕ),
      N.Normal ↔ N = ⊥ ∨ N = evenFinitary ℕ ∨ N = finitary ℕ ∨ N = ⊤) ∧
    [⊥, evenFinitary ℕ, finitary ℕ, ⊤].Nodup ∧
    ∀ σ : Perm ℕ, (moved σ).Infinite → ∀ ρ : Perm ℕ, ∃ l : List (Perm ℕ),
      (∀ u ∈ l, ∃ g, u = g * σ * g⁻¹ ∨ u = g * σ⁻¹ * g⁻¹) ∧ l.prod = ρ := by
  obtain ⟨⟨normalF, normalA⟩, -⟩ := finitary_groups ℕ
  refine ⟨fun N => ⟨fun hN => ?_, ?_⟩, ?_, fun σ inf ρ => ?_⟩
  · by_cases le : N ≤ finitary ℕ
    · rcases step5 hN le with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · obtain ⟨σ, hσ, inf⟩ := not_le_iff_exists_mem_notMem.1 le
      exact .inr (.inr (.inr (everything hN hσ inf)))
  · rintro (rfl | rfl | rfl | rfl)
    · infer_instance
    · exact normalA
    · exact normalF
    · infer_instance
  · obtain ⟨-, ⟨lt1, lt2, -⟩, -⟩ := groups_compared ℕ
    -- the 3-cycle `(0 1)(1 2)` is even
    have cycle : swap 0 1 * swap 1 2 ∈ evenFinitary ℕ := mem_evenFinitary.2
      ⟨[swap 0 1, swap 1 2], by simp [swap_isSwap_iff], by decide, by simp⟩
    have lt0 : ⊥ < evenFinitary ℕ := bot_lt_iff_ne_bot.2 fun e => by
      rw [e, Subgroup.mem_bot] at cycle
      exact absurd (congrArg (fun p : Perm ℕ => p 0) cycle) (by decide)
    simp [lt0.ne, lt1.ne, lt2.ne, (lt0.trans lt1).ne, ((lt0.trans lt1).trans lt2).ne,
      (lt1.trans lt2).ne]
  · have top := everything (Subgroup.normalClosure_normal (s := {σ}))
      (Subgroup.subset_normalClosure rfl) inf
    have mem : ρ ∈ Subgroup.closure (Group.conjugatesOfSet {σ}) := by
      change ρ ∈ Subgroup.normalClosure {σ}
      rw [top]; trivial
    rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at mem
    obtain ⟨l, hl, prod⟩ := Submonoid.exists_list_of_mem_closure mem
    refine ⟨l, fun u hu => ?_, prod⟩
    have conj {v : Perm ℕ} (hv : v ∈ Group.conjugatesOfSet {σ}) : ∃ g, v = g * σ * g⁻¹ := by
      obtain ⟨_, rfl, h⟩ := Group.mem_conjugatesOfSet_iff.1 hv
      obtain ⟨g, hg⟩ := isConj_iff.1 h
      exact ⟨g, hg.symm⟩
    rcases hl u hu with h | h
    · exact (conj h).imp fun _ => .inl
    · obtain ⟨g, hg⟩ := conj h
      exact ⟨g, .inr (by rw [← inv_inv u, hg]; group)⟩

end Arche.Lessons.Next.N2Renaming.NormalInSym
