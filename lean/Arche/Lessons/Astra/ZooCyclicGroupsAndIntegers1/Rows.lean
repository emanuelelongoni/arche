import Mathlib
namespace Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Rows

abbrev U (n : ℕ) := (ZMod n)ˣ
abbrev C (d : ℕ) := Multiplicative (ZMod d)

def Listed (n : ℕ) (s : Finset ℕ) : Prop :=
  Set.range (fun u : U n => u.val.val) = ↑s

def CyclicRow (n d k : ℕ) : Prop :=
  Nat.card (U n) = d ∧ ∃ u : U n, u.val.val = k ∧ orderOf u = d ∧
    Subgroup.zpowers u = ⊤ ∧ ∃ e : U n ≃* C d, e u = Multiplicative.ofAdd 1

def KleinRow (n : ℕ) : Prop :=
  Nat.card (U n) = 4 ∧ (∀ u : U n, u ≠ 1 → orderOf u = 2) ∧
    IsKleinFour (U n) ∧ Nonempty (U n ≃* C 2 × C 2)

lemma list (n : ℕ) [NeZero n] (s : Finset ℕ)
    (h : (Finset.range n).filter (fun x => x.Coprime n) = s) : Listed n s := by
  unfold Listed
  rw [← h]
  ext k
  simp only [Set.mem_range,Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime u⟩
  · rintro ⟨hk,hc⟩
    exact ⟨ZMod.unitOfCoprime k hc, by rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt hk]⟩

lemma size (n : ℕ) [NeZero n] : Nat.card (U n) = n.totient := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]

lemma cyc (n d k : ℕ) [NeZero n] (hc : n.totient = d) (hd : 0 < d)
    (hk : k < n) (hu : k.Coprime n) (hpow : (k : ZMod n) ^ d = 1)
    (hl : ∀ m : Fin d, 0 < m.val → (k : ZMod n)^m.val ≠ 1) : CyclicRow n d k := by
  let u : U n := ZMod.unitOfCoprime k hu
  have he : u.val = k := ZMod.coe_unitOfCoprime k hu
  have hsize := (size n).trans hc
  have ho : orderOf u = d := by
    rw [orderOf_eq_iff hd]
    refine ⟨Units.ext (by simp [he,hpow]),fun m hm hp h => ?_⟩
    apply hl ⟨m,hm⟩ hp
    simpa [he] using congrArg Units.val h
  have ht : Subgroup.zpowers u = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers,ho,hsize])
  have hg (x : U n) : x ∈ Subgroup.zpowers u := by rw [ht]; trivial
  exact ⟨hsize,u, by rw [he,ZMod.val_natCast,Nat.mod_eq_of_lt hk],ho,ht,
    (zmodMulEquivOfGenerator hg hsize).symm,
    zmodMulEquivOfGenerator_symm_apply_generator hg hsize⟩

lemma kleinAux {G : Type*} [Group G] [Finite G] (hc : Nat.card G = 4)
    (h : ∀ x : G, x^2 = 1) : IsKleinFour G := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact ⟨hc,(Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun x hx => orderOf_eq_prime (h x) hx⟩

lemma klein (n : ℕ) [NeZero n] (hc : n.totient = 4)
    (hp : ∀ x : ZMod n, x.val.Coprime n → x^2 = 1) : KleinRow n := by
  have h (x : U n) : x^2 = 1 := Units.ext (by simpa using hp x.val (ZMod.val_coe_unit_coprime x))
  have hs := (size n).trans hc
  have h1 := kleinAux hs h
  have h2 : IsKleinFour (C 2 × C 2) := kleinAux (by rw [Nat.card_eq_fintype_card];decide) (by decide)
  exact ⟨hs,fun x hx => orderOf_eq_prime (h x) hx,h1,IsKleinFour.nonempty_mulEquiv⟩

lemma trivialRow (n : ℕ) [NeZero n] (hc : n.totient = 1) :
    Subsingleton (U n) ∧ Nonempty (U n ≃* C 1) := by
  have hs := (size n).trans hc
  have hh := (Nat.card_eq_one_iff_unique.mp hs).1
  have he := zmodCyclicMulEquiv (G := U n) (by infer_instance)
  rw [hs] at he
  exact ⟨hh,⟨he.symm⟩⟩

lemma double (n : ℕ) [NeZero n] (hc : n.totient = 2) :
    Nat.card (U n) = 2 ∧ Nonempty (U n ≃* C 2) := by
  have hs := (size n).trans hc
  have he := zmodCyclicMulEquiv (isCyclic_of_prime_card hs)
  rw [hs] at he
  exact ⟨hs,⟨he.symm⟩⟩

def Data : Prop :=
  (Listed 1 {0} ∧ Subsingleton (U 1) ∧ Nonempty (U 1 ≃* C 1)) ∧
  (Listed 2 {1} ∧ Subsingleton (U 2) ∧ Nonempty (U 2 ≃* C 1)) ∧
  (Listed 3 {1,2} ∧ Nat.card (U 3) = 2 ∧ Nonempty (U 3 ≃* C 2)) ∧
  (Listed 4 {1,3} ∧ Nat.card (U 4) = 2 ∧ Nonempty (U 4 ≃* C 2)) ∧
  (Listed 5 {1,2,3,4} ∧ CyclicRow 5 4 2) ∧
  (Listed 6 {1,5} ∧ Nat.card (U 6) = 2 ∧ Nonempty (U 6 ≃* C 2)) ∧
  (Listed 7 {1,2,3,4,5,6} ∧ CyclicRow 7 6 3) ∧
  (Listed 8 {1,3,5,7} ∧ KleinRow 8) ∧
  (Listed 9 {1,2,4,5,7,8} ∧ CyclicRow 9 6 2) ∧
  (Listed 10 {1,3,7,9} ∧ CyclicRow 10 4 3) ∧
  (Listed 11 {1,2,3,4,5,6,7,8,9,10} ∧ CyclicRow 11 10 2) ∧
  (Listed 12 {1,5,7,11} ∧ KleinRow 12) ∧
  (∀ m : Fin 6, ((3 : ZMod 7)^(m.val+1)).val = ![3,2,6,4,5,1] m) ∧
  (∀ m : Fin 6, ((2 : ZMod 9)^(m.val+1)).val = ![2,4,8,7,5,1] m)

theorem rows : Data := by
  refine ⟨⟨list 1 _ (by decide),trivialRow 1 (by decide)⟩,
    ⟨list 2 _ (by decide),trivialRow 2 (by decide)⟩,
    ⟨list 3 _ (by decide),double 3 (by decide)⟩,
    ⟨list 4 _ (by decide),double 4 (by decide)⟩,
    ⟨list 5 _ (by decide),?_⟩,
    ⟨list 6 _ (by decide),double 6 (by decide)⟩,
    ⟨list 7 _ (by decide),?_⟩,
    ⟨list 8 _ (by decide),klein 8 (by decide) (by decide)⟩,
    ⟨list 9 _ (by decide),?_⟩,
    ⟨list 10 _ (by decide),?_⟩,
    ⟨list 11 _ (by decide),?_⟩,
    ⟨list 12 _ (by decide),klein 12 (by decide) (by decide)⟩,by decide,by decide⟩
  all_goals apply cyc <;> decide

end Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Rows
