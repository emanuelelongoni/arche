import Arche.Lessons.MissingAlgebra.KroneckerWeber.Unique

/-! # Steps 1 to 3 of `nt.kronecker-weber.theorem.proof` -/

namespace Arche.Lessons.MissingAlgebra.KroneckerWeber.Reduce

open NumberField Total Abelian IntermediateField Ramification IsDedekindDomain

/-- `K` lies in some `ℚ(e^(2πi/n))`. -/
def IsCyc (K : IntermediateField ℚ ℂ) : Prop := ∃ n : ℕ, 1 ≤ n ∧ K ≤ cyc n

/-- If `K₁` and `K₂` are cyclotomic, so is `K₁K₂`. -/
theorem IsCyc.sup {K₁ K₂ : IntermediateField ℚ ℂ} (h₁ : IsCyc K₁) (h₂ : IsCyc K₂) :
    IsCyc (K₁ ⊔ K₂) := by
  obtain ⟨m, hm, h₁⟩ := h₁
  obtain ⟨n, hn, h₂⟩ := h₂
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  refine ⟨m * n, Nat.mul_pos hm hn, sup_le (h₁.trans (cyc_le_mul m n)) (h₂.trans ?_)⟩
  rw [mul_comm]; exact cyc_le_mul n m

theorem IsCyc.mono {K₁ K₂ : IntermediateField ℚ ℂ} (h : K₁ ≤ K₂) (h₂ : IsCyc K₂) : IsCyc K₁ :=
  h₂.imp fun _ hn => ⟨hn.1, h.trans hn.2⟩

theorem isCyc_bot : IsCyc ⊥ := ⟨1, le_rfl, bot_le⟩

/-! ### Step 1 -/

/-- **Step 1**: it is enough to treat the fields whose degree is a power of a prime. The subgroup
`H p` is the product of the Sylow subgroups for the other primes, and `K_p` is its fixed field. -/
theorem step1 {K : IntermediateField ℚ ℂ} (hK : Ab K)
    (h : ∀ p : ℕ, p.Prime → ∀ L ≤ K, (∃ m, Module.finrank ℚ L = p ^ m) → IsCyc L) : IsCyc K := by
  classical
  have := hK.fin
  let pw (m : ℕ) : Gal(K/ℚ) →* Gal(K/ℚ) :=
    MonoidHom.mk' (· ^ m) fun a b => (show Commute a b from hK.comm a b).mul_pow m
  set n := Nat.card Gal(K/ℚ) with hn
  have hn0 : n ≠ 0 := Nat.card_pos.ne'
  let H (p : ℕ) : Subgroup Gal(K/ℚ) := (pw (ordCompl[p] n)).ker
  have hHmem (p : ℕ) (σ : Gal(K/ℚ)) : σ ∈ H p ↔ σ ^ (ordCompl[p] n) = 1 := Iff.rfl
  -- `K_p` has `p`-power degree
  have h1 (p : ℕ) (hp : p.Prime) : ∃ m, Module.finrank ℚ (fx K (H p)) = p ^ m := by
    have : Fact p.Prime := ⟨hp⟩
    rw [finrank_fx hK]
    have h2 : IsPGroup p (pw (ordCompl[p] n)).range := by
      rintro ⟨_, σ, rfl⟩
      refine ⟨n.factorization p, Subtype.ext ?_⟩
      change (σ ^ (ordCompl[p] n)) ^ p ^ n.factorization p = 1
      rw [← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
      exact pow_card_eq_one'
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 h2
    exact ⟨m, by rw [← hm, ← Subgroup.index_ker]⟩
  -- the fields `K_p` generate `K`, since only `1` fixes all of them
  have h3 (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : IsCyc (s.sup fun p => fx K (H p)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact isCyc_bot
    | insert p s _ ih =>
      rw [Finset.sup_insert]
      exact (h p (hs p (by simp)) _ (fx_le _ _) (h1 p (hs p (by simp)))).sup
        (ih fun q hq => hs q (by simp [hq]))
  set S := n.primeFactors.sup fun p => fx K (H p) with hS
  have hSK : S ≤ K := Finset.sup_le fun p _ => fx_le _ _
  obtain ⟨N, hN⟩ := exists_fx hK hSK
  have hN1 : N = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    have h4 (p : ℕ) (hp : p ∈ n.primeFactors) : σ ^ (ordCompl[p] n) = 1 := by
      rw [← hHmem]
      refine mem_of_fix hK fun x hx => ?_
      have h5 : (x : ℂ) ∈ fx K N :=
        hN ▸ (Finset.le_sup (f := fun p => fx K (H p)) hp : fx K (H p) ≤ S) hx
      exact mem_fx.1 h5 σ hσ
    rw [Subgroup.mem_bot, ← orderOf_eq_one_iff]
    by_contra h6
    obtain ⟨p, hp, hpo⟩ := Nat.exists_prime_and_dvd h6
    have hpn : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hp, hpo.trans (orderOf_dvd_natCard σ), hn0⟩
    exact Nat.not_dvd_ordCompl hp hn0 (hpo.trans (orderOf_dvd_of_pow_eq_one (h4 p hpn)))
  have hKS : K = S := by rw [hN, hN1, fx_bot]
  rw [hKS]
  exact h3 _ fun p hp => Nat.prime_of_mem_primeFactors hp

/-! ### Step 2 -/

/-- At a prime `q ≠ p` the inertia group in a field of `p`-power degree is cyclic, and its order
divides `q - 1`: its subgroup `V_1` is a `q`-group in a `p`-group. -/
theorem tame {K : IntermediateField ℚ ℂ} (hK : Ab K) [NumberField K] {p q m : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hqp : q ≠ p) (hd : Module.finrank ℚ K = p ^ m) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    (hQ : (q : 𝓞 K) ∈ Q) :
    (∃ s ∈ Q.inertia Gal(K/ℚ), Q.inertia Gal(K/ℚ) = Subgroup.zpowers s) ∧
      Nat.card (Q.inertia Gal(K/ℚ)) ∣ q - 1 := by
  have := hK.gal
  have := Fact.mk hq
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hQ
    exact hq.ne_zero (by exact_mod_cast hQ)
  obtain ⟨⟨-, -, h0⟩, -, ⟨-, ⟨s, hs⟩, -, hc⟩, -, hV⟩ := ramification Q hQ0 hq hQ
  have hV1 : V Q 1 = ⊥ := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hV
    have h1 := Subgroup.card_subgroup_dvd_card (V Q 1)
    rw [hK.card, hd] at h1
    have h2 : Nat.Coprime (Nat.card (V Q 1)) (p ^ m) := by
      rw [hk]; exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hp).2 hqp)
    exact Subgroup.card_eq_one.1 (Nat.Coprime.eq_one_of_dvd h2 h1)
  have hbot : (V Q 1).subgroupOf (V Q 0) = ⊥ := by rw [hV1]; exact Subgroup.bot_subgroupOf _
  have hc := hc hK.comm
  rw [hbot, Subgroup.index_bot] at hc
  rw [← h0]
  refine ⟨⟨s.1, s.2, le_antisymm (fun σ hσ => ?_) ?_⟩, hc⟩
  · obtain ⟨n, hn⟩ := hs ⟨σ, hσ⟩
    rw [hbot, Subgroup.mem_bot, inv_mul_eq_one] at hn
    exact ⟨n, by simpa using congrArg Subtype.val hn⟩
  · rw [Subgroup.zpowers_le]; exact s.2

/-- **Step 2**, one prime: if `q ≠ p` is ramified in `K`, there are a cyclotomic field `F` and a
field `K'` of the same kind as `K` with `K ≤ K'F`, in which `q` is unramified and no new prime is
ramified. -/
theorem step2_one {K : IntermediateField ℚ ℂ} (hK : Ab K) {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) (hd : Module.finrank ℚ K = p ^ m) :
    ∃ K' F : IntermediateField ℚ ℂ, IsCyc F ∧ Ab K' ∧ (∃ m', Module.finrank ℚ K' = p ^ m') ∧
      K ≤ K' ⊔ F ∧ Unr q K' ∧ ∀ r : ℕ, r.Prime → r ≠ q → Unr r K → Unr r K' := by
  have := hK.nf
  have := hK.gal
  have := Fact.mk hq
  have : NeZero q := ⟨hq.ne_zero⟩
  -- the inertia group `I` of `q` in `K` and its order `e`
  obtain ⟨w, hw⟩ := exists_above q K
  have := w.isPrime
  set e := Nat.card (w.asIdeal.inertia Gal(K/ℚ)) with he
  have heq : e ∣ q - 1 := (tame hK hp hq hqp hd w.asIdeal hw).2
  have hep : e ∣ p ^ m := by
    rw [← hd, ← hK.card]; exact Subgroup.card_subgroup_dvd_card _
  -- the subfield `F` of degree `e` of `ℚ(ζ_q)`
  have hC := ab_cyc q
  have := cyclic_cyc_prime hq
  obtain ⟨F, hFle, hFd⟩ := cyclic_exists (d := e) hC (by rw [finrank_cyc, Nat.totient_prime hq]; exact heq)
  have hF := hC.down hFle
  have hFo : OnlyAt q F := by
    have := onlyAt_cyc q 1
    rw [pow_one] at this
    exact OnlyAt.down' hC hFle this
  -- the field `M = KF`
  obtain ⟨M, hM⟩ : ∃ M, M = K ⊔ F := ⟨_, rfl⟩
  have hMab : Ab M := hM ▸ hK.sup hF
  have hKM : K ≤ M := hM ▸ le_sup_left
  have hFM : F ≤ M := hM ▸ le_sup_right
  have hMd : ∃ k, Module.finrank ℚ M = p ^ k := by
    have h1 := finrank_sup_dvd hK hF
    rw [← hM, hd, hFd] at h1
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1
      (h1.trans ((mul_dvd_mul_left _ hep).trans (dvd_of_eq (pow_add p m m).symm)))
    exact ⟨k, hk⟩
  obtain ⟨k, hk⟩ := hMd
  have := hMab.nf; have := hMab.gal; have := hF.nf; have := hF.gal
  obtain ⟨W, hW⟩ := exists_above q M
  have := W.isPrime
  -- the inertia group `J` of `q` in `M`
  set J := W.asIdeal.inertia Gal(M/ℚ) with hJ
  obtain ⟨s, hsJ, hs⟩ := (tame hMab hp hq hqp hk W.asIdeal hW).1
  have hover {L : IntermediateField ℚ ℂ} [NumberField L] (P : Ideal (𝓞 L)) [P.IsPrime]
      (h : (q : 𝓞 L) ∈ P) : P.LiesOver (Ideal.span {(q : ℤ)}) :=
    (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top' (Nat.prime_iff_prime_int.1 hq)).2 (by simpa using h)
  let : Algebra K M := (inclusion hKM).toAlgebra
  let : Algebra F M := (inclusion hFM).toAlgebra
  have hr₁ (σ : Gal(M/ℚ)) (x : K) :
      ((AlgEquiv.restrictNormalHom K σ x : K) : ℂ) = (σ (inclusion hKM x) : M) :=
    congrArg (fun t : M => (t : ℂ)) (AlgEquiv.restrictNormal_commutes σ K x)
  have hr₂ (σ : Gal(M/ℚ)) (x : F) :
      ((AlgEquiv.restrictNormalHom F σ x : F) : ℂ) = (σ (inclusion hFM x) : M) :=
    congrArg (fun t : M => (t : ℂ)) (AlgEquiv.restrictNormal_commutes σ F x)
  have hinj := res_injective hMab hM (AlgEquiv.restrictNormalHom K) (AlgEquiv.restrictNormalHom F)
    hr₁ hr₂
  -- its images are `I` and the whole group of `F`
  have hJ₁ : J.map (AlgEquiv.restrictNormalHom K) = w.asIdeal.inertia Gal(K/ℚ) := by
    rw [hJ, Inertia.partA K M W.asIdeal]
    have hu : (q : 𝓞 K) ∈ W.asIdeal.under (𝓞 K) := by
      rw [Ideal.mem_comap, map_natCast]; exact hW
    have := hover _ hu
    have := hover _ hw
    exact Inertia.partC_unique K hK.comm q _ _
  have hJ₂ : J.map (AlgEquiv.restrictNormalHom F) = ⊤ := by
    rw [hJ, Inertia.partA F M W.asIdeal]
    refine inertia_top hF.comm hFo _ ?_
    rw [Ideal.mem_comap, map_natCast]; exact hW
  -- so `σ^e = 1` on `J`, and `|J| ≤ e`
  have hse : s ^ e = 1 := by
    apply hinj
    rw [map_pow, map_one]
    refine Prod.ext ?_ ?_
    · have h1 : AlgEquiv.restrictNormalHom K s ∈ w.asIdeal.inertia Gal(K/ℚ) :=
        hJ₁ ▸ Subgroup.mem_map_of_mem _ hsJ
      have h2 : (⟨_, h1⟩ : w.asIdeal.inertia Gal(K/ℚ)) ^ e = 1 := pow_card_eq_one'
      exact congrArg Subtype.val h2
    · change (AlgEquiv.restrictNormalHom F s) ^ e = 1
      rw [← hFd, ← hF.card]; exact pow_card_eq_one'
  have hJe : Nat.card J ≤ e := by
    rw [show J = _ from hs, Nat.card_zpowers]
    exact Nat.le_of_dvd Nat.card_pos (orderOf_dvd_of_pow_eq_one hse)
  -- `J → Gal(F/ℚ)` is an isomorphism
  have hJinj (σ : Gal(M/ℚ)) (hσ : σ ∈ J) (h1 : AlgEquiv.restrictNormalHom F σ = 1) : σ = 1 := by
    let f : J → Gal(F/ℚ) := fun τ => AlgEquiv.restrictNormalHom F τ.1
    have hsurj : Function.Surjective f := fun τ => by
      obtain ⟨ρ, hρ, h⟩ : τ ∈ J.map (AlgEquiv.restrictNormalHom F) := hJ₂ ▸ Subgroup.mem_top τ
      exact ⟨⟨ρ, hρ⟩, h⟩
    have hcard : Nat.card J ≤ Nat.card Gal(F/ℚ) := by rw [hF.card, hFd]; exact hJe
    have hbij := hsurj.bijective_of_nat_card_le hcard
    have h2 : f ⟨σ, hσ⟩ = f 1 := h1.trans (map_one (AlgEquiv.restrictNormalHom F)).symm
    exact congrArg Subtype.val (hbij.1 h2)
  -- the fixed field `K'` of `J`
  have hle := fx_le M J
  refine ⟨fx M J, F, ⟨q, hq.one_lt.le, hFle⟩, hMab.fx J, ?_, ?_, ?_, ?_⟩
  · have h1 := finrank_dvd hMab hle
    rw [hk] at h1
    obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow hp).1 h1
    exact ⟨l, hl⟩
  · -- `K'F = M`
    obtain ⟨N, hN⟩ := exists_fx hMab (sup_le hle hFM)
    have hN1 : N = ⊥ := by
      rw [eq_bot_iff]
      intro σ hσ
      have hfix (x : M) (hx : (x : ℂ) ∈ fx M J ⊔ F) : σ x = x := mem_fx.1 (hN ▸ hx) σ hσ
      refine Subgroup.mem_bot.2 (hJinj σ (mem_of_fix hMab fun x hx => ?_) ?_)
      · exact hfix x (le_sup_left (a := fx M J) hx)
      · ext x
        rw [hr₂, hfix _ (le_sup_right (a := fx M J) x.2)]; rfl
    rw [hN, hN1, fx_bot]; exact hKM
  · refine unr_fx hMab J fun Q _ hQ => ?_
    have := hover _ hW
    exact (Inertia.partC_unique M hMab.comm q Q W.asIdeal).le
  · intro r hr hrq hrK
    have h1 : Unr r M := hM ▸ Unr.sup hK hF hrK (hFo r hr hrq)
    exact Unr.down hMab hle h1

/-- Only finitely many primes are ramified. -/
theorem finite_ram {K : IntermediateField ℚ ℂ} (hK : Ab K) :
    ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → Unr q K := by
  have := hK.nf
  refine ⟨(discr K).natAbs.primeFactors, fun q hq hS => ?_⟩
  refine (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.1 hq)).1 fun h => hS ?_
  exact Nat.mem_primeFactors.2 ⟨hq, Int.natCast_dvd.1 h, Int.natAbs_ne_zero.2 (discr_ne_zero K)⟩

/-- **Step 2**: it is enough to treat the fields in which only `p` is ramified. -/
theorem step2 {p : ℕ} (hp : p.Prime)
    (h : ∀ L : IntermediateField ℚ ℂ, Ab L → (∃ m, Module.finrank ℚ L = p ^ m) → OnlyAt p L →
      IsCyc L) {K : IntermediateField ℚ ℂ} (hK : Ab K) (hd : ∃ m, Module.finrank ℚ K = p ^ m) :
    IsCyc K := by
  classical
  obtain ⟨S, hS⟩ := finite_ram hK
  replace hS : ∀ q : ℕ, q.Prime → q ≠ p → q ∉ S → Unr q K := fun q hq _ => hS q hq
  induction S using Finset.induction_on generalizing K with
  | empty => exact h K hK hd fun q hq hqp => hS q hq hqp (by simp)
  | insert q S _ ih =>
    by_cases hq : q.Prime ∧ q ≠ p ∧ ¬ Unr q K
    · obtain ⟨m, hm⟩ := hd
      obtain ⟨K', F, hF, hK', hd', hle, hu, hr⟩ := step2_one hK hp hq.1 hq.2.1 hm
      refine IsCyc.mono hle (IsCyc.sup (ih hK' hd' fun r hr' hrp hrS => ?_) hF)
      rcases eq_or_ne r q with rfl | hrq
      · exact hu
      · exact hr r hr' hrq (hS r hr' hrp (by simp [hrq, hrS]))
    · refine ih hK hd fun r hr hrp hrS => ?_
      rcases eq_or_ne r q with rfl | hrq
      · by_contra hun; exact hq ⟨hr, hrp, hun⟩
      · exact hS r hr hrp (by simp [hrq, hrS])

/-! ### Step 3 -/

/-- A finite commutative `p`-group that is not cyclic has a quotient isomorphic to `(ℤ/p)²`: here
as a subgroup of index `p²` that contains all `p`-th powers. -/
theorem cyclic_or {G : Type*} [Group G] [Finite G] {p m : ℕ} (hp : p.Prime)
    (hG : ∀ a b : G, a * b = b * a) (hn : Nat.card G = p ^ m) :
    IsCyclic G ∨ ∃ H : Subgroup G, H.index = p ^ 2 ∧ ∀ σ : G, σ ^ p ∈ H := by
  have := Fact.mk hp
  let P : Subgroup G := (MonoidHom.mk' (· ^ p) fun a b => (show Commute a b from hG a b).mul_pow p :
    G →* G).range
  have hP (σ : G) : σ ^ p ∈ P := ⟨σ, rfl⟩
  have hPn : P.Normal := ⟨fun a ha b => by rwa [hG b a, mul_inv_cancel_right]⟩
  obtain ⟨k, hkm, hk⟩ := (Nat.dvd_prime_pow hp).1 (hn ▸ P.index_dvd_card)
  have hcard : Nat.card P = p ^ (m - k) := by
    have h1 := P.card_mul_index
    rw [hk, hn, ← pow_sub_mul_pow p hkm] at h1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) h1
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · -- the quotient `G / P` is cyclic, and then `G` is
    left
    have hcq : IsCyclic (G ⧸ P) := by
      have h1 : Nat.card (G ⧸ P) = p ^ k := hk
      interval_cases k
      · have := (Nat.card_eq_one_iff_unique.1 (by simpa using h1)).1
        infer_instance
      · exact isCyclic_of_prime_card (by simpa using h1)
    obtain ⟨g', hg'⟩ := hcq.exists_generator
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g'
    refine ⟨g, fun x => ?_⟩
    -- `G = ⟨g⟩ G^(p^j)` for every `j`
    have key (j : ℕ) (x : G) : ∃ (a : ℤ) (y : G), x = g ^ a * y ^ p ^ j := by
      induction j generalizing x with
      | zero => exact ⟨0, x, by simp⟩
      | succ j ih =>
        obtain ⟨a, y, rfl⟩ := ih x
        obtain ⟨b, hb⟩ := hg' (y : G ⧸ P)
        have h1 : (g ^ b)⁻¹ * y ∈ P := QuotientGroup.eq.1 (by simpa using hb)
        obtain ⟨z, hz⟩ := h1
        have hz' : y = g ^ b * z ^ p := by
          rw [show z ^ p = (g ^ b)⁻¹ * y from hz, mul_inv_cancel_left]
        refine ⟨a + b * p ^ j, z, ?_⟩
        rw [hz', (show Commute (g ^ b) (z ^ p) from hG _ _).mul_pow, ← mul_assoc, zpow_add, zpow_mul,
          ← pow_mul, pow_succ']
        congr 2
        exact_mod_cast (zpow_natCast (g ^ b) (p ^ j)).symm
    obtain ⟨a, y, rfl⟩ := key m x
    rw [← hn, pow_card_eq_one', mul_one]
    exact ⟨a, rfl⟩
  · right
    obtain ⟨H, hH, hPH⟩ := Sylow.exists_subgroup_card_pow_prime_ge p (m := m - 2)
      (hn ▸ pow_dvd_pow p (Nat.sub_le m 2)) P hcard (by omega)
    refine ⟨H, ?_, fun σ => hPH (hP σ)⟩
    have h1 := H.card_mul_index
    rw [hH, hn, ← pow_sub_mul_pow p (hk2.trans hkm)] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h1

/-- If the group is not cyclic, there is a subfield with the group `(ℤ/p)²`. -/
theorem cyclic_or_sub {K : IntermediateField ℚ ℂ} (hK : Ab K) {p m : ℕ} (hp : p.Prime)
    (hd : Module.finrank ℚ K = p ^ m) :
    IsCyclic Gal(K/ℚ) ∨ ∃ L ≤ K, Module.finrank ℚ L = p ^ 2 ∧ ∀ σ : Gal(L/ℚ), σ ^ p = 1 := by
  have := hK.fin
  refine (cyclic_or hp hK.comm (hK.card.trans hd)).imp_right ?_
  rintro ⟨H, hH, hpow⟩
  obtain ⟨r, hr, hr'⟩ := exists_res hK (fx_le K H)
  refine ⟨fx K H, fx_le _ _, by rw [finrank_fx hK, hH], fun σ => ?_⟩
  obtain ⟨σ, rfl⟩ := hr σ
  rw [← map_pow]
  ext x
  rw [hr', mem_fx.1 (show ((inclusion (fx_le K H) x : K) : ℂ) ∈ fx K H from x.2) _ (hpow σ)]
  rfl

/-- Every field with a commutative group of `p`-power order, `p` odd, in which only `p` is
ramified, has a cyclic group. -/
theorem cyclic_of_onlyAt {K : IntermediateField ℚ ℂ} (hK : Ab K) {p m : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (hd : Module.finrank ℚ K = p ^ m) (ho : OnlyAt p K) : IsCyclic Gal(K/ℚ) := by
  have := Fact.mk hp
  refine (cyclic_or_sub hK hp hd).resolve_right ?_
  rintro ⟨L, hL, hLd, he⟩
  exact Unique.no_rank_two h2 (hK.down hL) hLd he (OnlyAt.down' hK hL ho)

theorem pow_sup {K E : IntermediateField ℚ ℂ} (hK : Ab K) (hE : Ab E) {p : ℕ} (hp : p.Prime)
    (h₁ : ∃ m, Module.finrank ℚ K = p ^ m) (h₂ : ∃ m, Module.finrank ℚ E = p ^ m) :
    ∃ m, Module.finrank ℚ (K ⊔ E : IntermediateField ℚ ℂ) = p ^ m := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have h := finrank_sup_dvd hK hE
  rw [ha, hb, ← pow_add] at h
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp).1 h
  exact ⟨c, hc⟩

/-- **Step 3**: the theorem for degree `p^m` with `p` odd and only `p` ramified. -/
theorem step3 {K : IntermediateField ℚ ℂ} (hK : Ab K) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hd : ∃ m, Module.finrank ℚ K = p ^ m) (ho : OnlyAt p K) : IsCyc K := by
  have := Fact.mk hp
  obtain ⟨m, hm⟩ := id hd
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hC := ab_cyc (p ^ (m + 1))
  have := cyclic_cyc_pow hp h2 (m + 1)
  obtain ⟨E, hle, hE⟩ := cyclic_exists (d := p ^ m) hC (by
    rw [finrank_cyc, Nat.totient_prime_pow_succ hp]; exact dvd_mul_right _ _)
  have hEa := hC.down hle
  obtain ⟨k, hk⟩ := pow_sup hK hEa hp hd ⟨m, hE⟩
  have hcyc := cyclic_of_onlyAt (hK.sup hEa) hp h2 hk
    (OnlyAt.sup hK hEa ho (OnlyAt.down' hC hle (onlyAt_cyc p _)))
  have hKE : K = E := cyclic_unique (hK.sup hEa) le_sup_left le_sup_right (hm.trans hE.symm)
  exact ⟨p ^ (m + 1), Nat.one_le_pow _ _ hp.pos, hKE ▸ hle⟩

end Arche.Lessons.MissingAlgebra.KroneckerWeber.Reduce
