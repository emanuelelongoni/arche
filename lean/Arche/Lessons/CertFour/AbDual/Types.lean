import Arche.Lessons.CertFour.AbDual.SizeOfKilledSubgroup

/-! The part of `grp.abelian.subgroup-and-quotient-types` and `grp.abelian.isomorphism-criterion`
that the certificates of this folder cite: domination of elementary divisors. -/

namespace Arche.Lessons.CertFour.AbDual.Types
open Shared

/-- `r_{p,k}`: how many numbers in a list are divisible by `p ^ k`. -/
def count {s : ℕ} (q : Fin s → ℕ) (p k : ℕ) : ℕ := (Finset.univ.filter fun i => p ^ k ∣ q i).card

/-- Counts that are dominated for every prime power give a matching of the lists in which each
term divides its partner (Hall's theorem, one prime at a time). -/
theorem exists_matching {s t : ℕ} (q : Fin s → ℕ) (q' : Fin t → ℕ) (hq : ∀ i, IsPrimePow (q i))
    (hq' : ∀ i, IsPrimePow (q' i))
    (h : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → count q' p k ≤ count q p k) :
    ∃ ι : Fin t → Fin s, Function.Injective ι ∧ ∀ i, q' i ∣ q (ι i) := by
  classical
  have base : ∀ i, ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = q' i := fun i => by
    obtain ⟨p, e, hp, he, h1⟩ := hq' i
    exact ⟨p, e, hp.nat_prime, he, h1⟩
  choose P E hP hE hPE using base
  -- the matching for one prime
  have one : ∀ p : ℕ, ∃ f : {i // P i = p} → Fin s, Function.Injective f ∧
      ∀ i : {i // P i = p}, f i ∈ Finset.univ.filter fun j => q' i ∣ q j := by
    intro p
    refine (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i : {i // P i = p} => Finset.univ.filter fun j => q' i ∣ q j)).1 fun S => ?_
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (fun i => E i) hS
    have hp : p.Prime := i₀.2 ▸ hP i₀
    calc S.card = (S.map (Function.Embedding.subtype _)).card := (Finset.card_map _).symm
      _ ≤ count q' p (E i₀) := by
        refine Finset.card_le_card fun i hi => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        change p ^ E i₀ ∣ q' j
        rw [← hPE j, j.2]
        exact pow_dvd_pow p (hmin j hj)
      _ ≤ count q p (E i₀) := h p hp _ (hE i₀)
      _ ≤ _ := by
        refine Finset.card_le_card fun j hj => Finset.mem_biUnion.2 ⟨i₀, hi₀, ?_⟩
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hPE i₀, i₀.2]
        exact hj.2
  choose f hf hf' using one
  have hdvd : ∀ i, q' i ∣ q (f (P i) ⟨i, rfl⟩) := fun i =>
    (Finset.mem_filter.1 (hf' (P i) ⟨i, rfl⟩)).2
  refine ⟨fun i => f (P i) ⟨i, rfl⟩, fun i j hij => ?_, hdvd⟩
  -- partners of different primes differ
  have hPP : P i = P j := by
    obtain ⟨l, e, hl, -, hle⟩ := hq (f (P i) ⟨i, rfl⟩)
    have key : ∀ m, q' m ∣ q (f (P i) ⟨i, rfl⟩) → P m = l := fun m hm => by
      have h1 : P m ∣ l ^ e := by
        rw [hle]
        exact ((dvd_pow_self (P m) (hE m).ne').trans (hPE m).dvd).trans hm
      exact (Nat.prime_dvd_prime_iff_eq (hP m) hl.nat_prime).1 ((hP m).dvd_of_dvd_pow h1)
    have hj : q' j ∣ q (f (P i) ⟨i, rfl⟩) := by
      have := hdvd j
      have hij' : f (P i) ⟨i, rfl⟩ = f (P j) ⟨j, rfl⟩ := hij
      rwa [← hij'] at this
    rw [key i (hdvd i), key j hj]
  have gen : ∀ (p : ℕ) (hi : P i = p) (hj : P j = p), f p ⟨i, hi⟩ = f p ⟨j, hj⟩ → i = j :=
    fun p hi hj h1 => congrArg Subtype.val (hf p h1)
  have transport : ∀ (p : ℕ) (hj : P j = p), f (P j) ⟨j, rfl⟩ = f p ⟨j, hj⟩ := by
    rintro p rfl; rfl
  exact gen (P i) rfl hPP.symm (hij.trans (transport (P i) hPP.symm))

/-- A cyclic group embeds in, and is a quotient of, every finite cyclic group whose order is a
multiple of its order. -/
theorem cyclic_maps {C D : Type*} [CommGroup C] [CommGroup D] [Finite C] [Finite D]
    [hC : IsCyclic C] [hD : IsCyclic D] (h : Nat.card C ∣ Nat.card D) :
    (∃ f : C →* D, Function.Injective f) ∧ ∃ g : D →* C, Function.Surjective g := by
  obtain ⟨c, hc⟩ := hC.exists_generator
  obtain ⟨d, hd⟩ := hD.exists_generator
  have hc' := orderOf_eq_card_of_forall_mem_zpowers hc
  have hd' := orderOf_eq_card_of_forall_mem_zpowers hd
  obtain ⟨m, hm⟩ := h
  have hm0 : m ≠ 0 := by rintro rfl; exact Nat.card_pos.ne' (hm.trans (mul_zero _))
  constructor
  · have ho : orderOf (d ^ m) = orderOf c := by
      rw [orderOf_pow_of_dvd hm0 (by rw [hd', hm]; exact dvd_mul_left _ _), hd', hm, hc',
        Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]
    refine ⟨monoidHomOfForallMemZpowers hc ho.dvd, ?_⟩
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hc x)
    rw [map_zpow, monoidHomOfForallMemZpowers_apply_gen, ← orderOf_dvd_iff_zpow_eq_one, ho] at hx
    exact orderOf_dvd_iff_zpow_eq_one.1 hx
  · have ho : orderOf c ∣ orderOf d := by rw [hc', hd', hm]; exact dvd_mul_right _ _
    refine ⟨monoidHomOfForallMemZpowers hd ho, fun x => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hc x)
    exact ⟨d ^ k, by rw [map_zpow, monoidHomOfForallMemZpowers_apply_gen]⟩

/-- A matching of the factors gives an embedding and a projection of the products. -/
theorem product_maps {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] {C : I → Type*}
    {D : J → Type*} [∀ i, CommGroup (C i)] [∀ j, CommGroup (D j)] (ι : I → J)
    (hι : Function.Injective ι) (f : ∀ i, C i →* D (ι i)) (hf : ∀ i, Function.Injective (f i))
    (g : ∀ i, D (ι i) →* C i) (hg : ∀ i, Function.Surjective (g i)) :
    (∃ F : (∀ i, C i) →* ∀ j, D j, Function.Injective F) ∧
      ∃ F : (∀ j, D j) →* ∀ i, C i, Function.Surjective F := by
  have coord : ∀ (a : ∀ i, D (ι i)) (i₀ : I), (∏ i, Pi.mulSingle (ι i) (a i) : ∀ j, D j) (ι i₀) =
      a i₀ := by
    intro a i₀
    rw [Finset.prod_apply, Finset.prod_eq_single i₀, Pi.mulSingle_eq_same]
    · intro i _ hi
      exact Pi.mulSingle_eq_of_ne (fun h => hi (hι h.symm)) _
    · simp
  constructor
  · refine ⟨∏ i, (MonoidHom.mulSingle D (ι i)).comp ((f i).comp (Pi.evalMonoidHom C i)), ?_⟩
    intro x y h
    funext i
    apply hf i
    have h1 := congrFun h (ι i)
    rw [MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply] at h1
    exact ((coord (fun i => f i (x i)) i).symm.trans h1).trans (coord (fun i => f i (y i)) i)
  · refine ⟨MonoidHom.pi fun i => (g i).comp (Pi.evalMonoidHom D (ι i)), fun x => ?_⟩
    choose d hd using fun i => hg i (x i)
    refine ⟨∏ i, Pi.mulSingle (ι i) (d i), funext fun i => ?_⟩
    change g i ((∏ i, Pi.mulSingle (ι i) (d i) : ∀ j, D j) (ι i)) = x i
    rw [coord, hd]

/-- The elements of order dividing `p` among the `m`-th powers. For `m = p ^ (k - 1)` their number
is `p` to the number of elementary divisors divisible by `p ^ k`. -/
abbrev layer (G : Type*) [CommGroup G] (p m : ℕ) : Subgroup G := tors G p ⊓ pows G m

theorem card_layer_mul (G : Type*) [CommGroup G] (p m : ℕ) :
    Nat.card (layer G p m) * Nat.card (tors G m) = Nat.card (tors G (m * p)) := by
  -- `x ↦ x ^ m` maps `G[m p]` onto the layer with kernel `G[m]`
  let f : tors G (m * p) →* G := (powMonoidHom m).comp (tors G (m * p)).subtype
  have hr : f.range = layer G p m := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨?_, ⟨x, rfl⟩⟩
      change ((x : G) ^ m) ^ p = 1
      rw [← pow_mul]
      exact x.2
    · rintro ⟨h1, x, rfl⟩
      refine ⟨⟨x, ?_⟩, rfl⟩
      change x ^ (m * p) = 1
      rw [pow_mul]
      exact h1
  have hk : Nat.card f.ker = Nat.card (tors G m) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, ?_⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    change (x : G) ^ (m * p) = 1
    rw [pow_mul, show (x : G) ^ m = 1 from x.2, one_pow]
  rw [← hr, ← hk, ← Subgroup.index_ker, Subgroup.index_mul_card]

theorem card_layer {G : Type*} [CommGroup G] [Finite G] {s : ℕ} {Z : Fin s → Subgroup G}
    (hZ : IsInternalProduct Z) (hc : ∀ i, IsCyclic (Z i))
    (hq : ∀ i, IsPrimePow (Nat.card (Z i))) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    Nat.card (layer G p (p ^ k)) = p ^ count (fun i => Nat.card (Z i)) p (k + 1) := by
  have h1 := card_layer_mul G p (p ^ k)
  rw [← pow_succ, SizeOfKilledSubgroup.card_step hZ hc (fun _ => inferInstance) hq p hp k] at h1
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1

/-- The layers of a subgroup are contained in those of the group. -/
theorem layer_le_of_injective {G H : Type*} [CommGroup G] [CommGroup H] [Finite G] (f : H →* G)
    (hf : Function.Injective f) (p m : ℕ) :
    Nat.card (layer H p m) ≤ Nat.card (layer G p m) := by
  refine Nat.card_le_card_of_injective
    (fun x : layer H p m => (⟨f x, ?_⟩ : layer G p m)) fun x y h => ?_
  · obtain ⟨x, h1, y, rfl⟩ := x
    refine ⟨?_, f y, (map_pow f y m).symm⟩
    change f (y ^ m) ^ p = 1
    rw [← map_pow, show (y ^ m) ^ p = 1 from h1, map_one]
  · exact Subtype.ext (hf (congrArg Subtype.val h))

/-- The layer is as large as `A / A ^ p` for the group `A` of `m`-th powers. -/
theorem card_layer_eq_index (G : Type*) [CommGroup G] [Finite G] (p m : ℕ) :
    Nat.card (layer G p m) = (pows (pows G m) p).index := by
  have h1 := card_tors_mul_card_pows (pows G m) p
  rw [← (pows (pows G m) p).index_mul_card] at h1
  rw [← Nat.eq_of_mul_eq_mul_right Nat.card_pos h1]
  exact Nat.card_congr
    { toFun := fun x => ⟨⟨x.1, x.2.2⟩, Subtype.ext x.2.1⟩
      invFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2, x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The layers of a quotient are no larger than those of the group. -/
theorem layer_le_of_surjective {G Q : Type*} [CommGroup G] [CommGroup Q] [Finite G] [Finite Q]
    (f : G →* Q) (hf : Function.Surjective f) (p m : ℕ) :
    Nat.card (layer Q p m) ≤ Nat.card (layer G p m) := by
  rw [card_layer_eq_index, card_layer_eq_index]
  let φ : pows G m →* pows Q m :=
    (f.comp (pows G m).subtype).codRestrict (pows Q m) (by
      rintro ⟨_, y, rfl⟩
      exact ⟨f y, (map_pow f y m).symm⟩)
  have hφ : Function.Surjective φ := by
    rintro ⟨_, y, rfl⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x ^ m, x, rfl⟩, Subtype.ext (map_pow f x m)⟩
  have h1 : (pows (pows G m) p).map φ = pows (pows Q m) p := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨φ x, (map_pow φ x p).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hφ y
      exact ⟨x ^ p, ⟨x, rfl⟩, map_pow φ x p⟩
  rw [← h1]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_map_dvd _ hφ)

/-- If the layers of `K` are dominated by those of `G`, then `K` is isomorphic to a subgroup and
to a quotient of `G`. -/
theorem exists_maps (G K : Type*) [CommGroup G] [CommGroup K] [Finite G] [Finite K]
    (h : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      Nat.card (layer K p (p ^ k)) ≤ Nat.card (layer G p (p ^ k))) :
    (∃ f : K →* G, Function.Injective f) ∧ ∃ g : G →* K, Function.Surjective g := by
  obtain ⟨s, Z, hZ, hc⟩ := exists_primary G
  obtain ⟨t, Y, hY, hd⟩ := exists_primary K
  obtain ⟨ι, hι, hdvd⟩ := exists_matching (fun i => Nat.card (Z i)) (fun i => Nat.card (Y i))
    (fun i => (hc i).2) (fun i => (hd i).2) fun p hp k hk => by
      obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      have h1 := h p hp k
      rw [card_layer hZ (fun i => (hc i).1) (fun i => (hc i).2) p hp k,
        card_layer hY (fun i => (hd i).1) (fun i => (hd i).2) p hp k] at h1
      exact (Nat.pow_le_pow_iff_right hp.one_lt).1 h1
  have maps := fun i => by
    have := (hc (ι i)).1
    have := (hd i).1
    exact cyclic_maps (C := Y i) (D := Z (ι i)) (hdvd i)
  choose f hf using fun i => (maps i).1
  choose g hg using fun i => (maps i).2
  obtain ⟨⟨F, hF⟩, F', hF'⟩ := product_maps (C := fun i => Y i) (D := fun j => Z j) ι hι
    f hf g hg
  exact ⟨⟨hZ.equiv.toMonoidHom.comp (F.comp hY.equiv.symm.toMonoidHom),
      hZ.equiv.injective.comp (hF.comp hY.equiv.symm.injective)⟩,
    ⟨hY.equiv.toMonoidHom.comp (F'.comp hZ.equiv.symm.toMonoidHom),
      hY.equiv.surjective.comp (hF'.comp hZ.equiv.symm.surjective)⟩⟩

/-- (c) implies (a) in `grp.abelian.isomorphism-criterion`: equal counts of the solutions of
`x ^ n = 1` for every `n` make two finite abelian groups isomorphic. -/
theorem nonempty_mulEquiv (G K : Type*) [CommGroup G] [CommGroup K] [Finite G] [Finite K]
    (h : ∀ n : ℕ, 0 < n → Nat.card (tors K n) = Nat.card (tors G n)) : Nonempty (K ≃* G) := by
  have hl : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      Nat.card (layer K p (p ^ k)) = Nat.card (layer G p (p ^ k)) := by
    intro p hp k
    have h1 := card_layer_mul K p (p ^ k)
    rw [h _ (pow_pos hp.pos _), h _ (mul_pos (pow_pos hp.pos _) hp.pos),
      ← card_layer_mul G p (p ^ k)] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  obtain ⟨⟨f, hf⟩, -⟩ := exists_maps G K fun p hp k => (hl p hp k).le
  have top : ∀ (L : Type _) [CommGroup L] [Finite L] (m : ℕ), Nat.card L ∣ m →
      Nat.card (tors L m) = Nat.card L := by
    intro L _ _ m hm
    have : tors L m = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨c, rfl⟩ := hm
      change x ^ (Nat.card L * c) = 1
      rw [pow_mul, pow_card_eq_one', one_pow]
    rw [this, Subgroup.card_top]
  have hcard : Nat.card K = Nat.card G := by
    have h1 := h (Nat.card K * Nat.card G) (Nat.mul_pos Nat.card_pos Nat.card_pos)
    rw [← top K _ (dvd_mul_right _ _), h1]
    have hG : tors G (Nat.card K * Nat.card G) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      change x ^ (Nat.card K * Nat.card G) = 1
      rw [mul_comm, pow_mul, pow_card_eq_one', one_pow]
    rw [hG, Subgroup.card_top]
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩)⟩

end Arche.Lessons.CertFour.AbDual.Types
