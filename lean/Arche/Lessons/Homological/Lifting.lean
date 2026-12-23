import Arche.Lessons.Homological.SharedA

/-! `mod.homological.lifting.proof`: maps between modules lift to resolutions, and two lifts are
homotopic. -/

noncomputable section

namespace Arche.Lessons.Homological.Lifting

open Function TensorProduct SharedA

variable {R : Type*} [CommRing R]

/-- *The idea.* A map from a projective module whose values lie in the kernel, which is the image
of the next module, can be lifted to the next module. -/
theorem lift_exact {P A B C : Type*} [AddCommGroup P] [Module R P] [Module.Projective R P]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {g : A →ₗ[R] B} {c : B →ₗ[R] C} (ex : Exact g c) (φ : P →ₗ[R] B) (h : c ∘ₗ φ = 0) :
    ∃ ψ : P →ₗ[R] A, g ∘ₗ ψ = φ := by
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property g.rangeRestrict
    (φ.codRestrict g.range fun x => (ex _).mp (LinearMap.congr_fun h x)) g.surjective_rangeRestrict
  exact ⟨ψ, LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun hψ x)⟩

section Sequences

variable {P Q : ℕ → Type*} [∀ n, AddCommGroup (P n)] [∀ n, Module R (P n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, Module R (Q n)]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (dP : ∀ n, P (n + 1) →ₗ[R] P n) (εP : P 0 →ₗ[R] M)
  (dQ : ∀ n, Q (n + 1) →ₗ[R] Q n) (εQ : Q 0 →ₗ[R] N)
  (f : M →ₗ[R] N)

/-- The maps `F n` commute with `f` and all maps of the two sequences. -/
structure Commutes (F : ∀ n, P n →ₗ[R] Q n) : Prop where
  zero : εQ ∘ₗ F 0 = f ∘ₗ εP
  succ : ∀ n, dQ n ∘ₗ F (n + 1) = F n ∘ₗ dP n

variable [∀ n, Module.Projective R (P n)]

/-- Step 1, part (a). -/
theorem exists_lift (cP₀ : εP ∘ₗ dP 0 = 0) (cP : ∀ n, dP n ∘ₗ dP (n + 1) = 0)
    (sQ : Surjective εQ) (eQ₀ : Exact (dQ 0) εQ) (eQ : ∀ n, Exact (dQ (n + 1)) (dQ n)) :
    ∃ F, Commutes dP εP dQ εQ f F := by
  -- In degree `0` this uses that `Q 0 → N` is surjective.
  obtain ⟨F₀, h₀⟩ := Module.projective_lifting_property εQ (f ∘ₗ εP) sQ
  -- At each step `F n ∘ ∂` has its values in the image of the next module.
  obtain ⟨F, rfl, hF⟩ := exists_seq (α := fun n => P n →ₗ[R] Q n)
    (fun n F => ∃ G, dQ n ∘ₗ G = F ∘ₗ dP n) (fun n F G => dQ n ∘ₗ G = F ∘ₗ dP n) F₀
    (lift_exact eQ₀ _ (by rw [← LinearMap.comp_assoc, h₀, LinearMap.comp_assoc, cP₀,
      LinearMap.comp_zero]))
    (by
      rintro n F ⟨G, hG⟩
      refine ⟨G, lift_exact (eQ n) _ ?_, hG⟩
      rw [← LinearMap.comp_assoc, hG, LinearMap.comp_assoc, cP, LinearMap.comp_zero])
  exact ⟨F, h₀, hF⟩

/-- Step 2, part (b). -/
theorem exists_homotopy (cP : ∀ n, dP n ∘ₗ dP (n + 1) = 0)
    (eQ₀ : Exact (dQ 0) εQ) (eQ : ∀ n, Exact (dQ (n + 1)) (dQ n))
    {F G : ∀ n, P n →ₗ[R] Q n} (hF : Commutes dP εP dQ εQ f F) (hG : Commutes dP εP dQ εQ f G) :
    ∃ h : ∀ n, P n →ₗ[R] Q (n + 1), F 0 - G 0 = dQ 0 ∘ₗ h 0 ∧
      ∀ n, F (n + 1) - G (n + 1) = dQ (n + 1) ∘ₗ h (n + 1) + h n ∘ₗ dP n := by
  obtain ⟨h₀, e₀⟩ := lift_exact eQ₀ (F 0 - G 0)
    (by rw [LinearMap.comp_sub, hF.zero, hG.zero, sub_self])
  -- `h n` is good if `d (n+1) - h n ∘ ∂` is killed by `∂`.
  have comm (n) : (F n - G n) ∘ₗ dP n = dQ n ∘ₗ (F (n + 1) - G (n + 1)) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, hF.succ, hG.succ]
  obtain ⟨h, rfl, hh⟩ := exists_seq (α := fun n => P n →ₗ[R] Q (n + 1))
    (fun n h => dQ n ∘ₗ (F (n + 1) - G (n + 1) - h ∘ₗ dP n) = 0)
    (fun n h k => dQ (n + 1) ∘ₗ k = F (n + 1) - G (n + 1) - h ∘ₗ dP n) h₀
    (by rw [LinearMap.comp_sub, ← comm, ← e₀, LinearMap.comp_assoc, sub_self])
    (by
      intro n h good
      obtain ⟨k, hk⟩ := lift_exact (eQ n) _ good
      refine ⟨k, ?_, hk⟩
      rw [LinearMap.comp_sub, ← comm, ← LinearMap.comp_assoc, hk, ← LinearMap.sub_comp,
        sub_sub_cancel, LinearMap.comp_assoc, cP, LinearMap.comp_zero])
  exact ⟨h, e₀.symm, fun n => by rw [hh, sub_add_cancel]⟩

end Sequences

/-! ### Step 3: the induced maps -/

section Induced

variable {M M' M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M'']

/-- `F` is a map of resolutions over `f`. -/
abbrev IsLift (P : Resolution R M) (Q : Resolution R M') (f : M →ₗ[R] M')
    (F : ∀ n, P.X n →ₗ[R] Q.X n) : Prop :=
  Commutes P.d P.ε Q.d Q.ε f F

theorem isLift_exists (P : Resolution R M) (Q : Resolution R M') (f : M →ₗ[R] M') :
    ∃ F, IsLift P Q f F :=
  exists_lift P.d P.ε Q.d Q.ε f P.exact₀.linearMap_comp_eq_zero P.d_comp_d Q.surj Q.exact₀ Q.exact

variable {P : Resolution R M} {Q : Resolution R M'} {S : Resolution R M''}
  {f : M →ₗ[R] M'} {g : M' →ₗ[R] M''}

theorem IsLift.id (P : Resolution R M) : IsLift P P LinearMap.id fun _ => LinearMap.id :=
  ⟨rfl, fun _ => rfl⟩

theorem IsLift.comp {F : ∀ n, P.X n →ₗ[R] Q.X n} {G : ∀ n, Q.X n →ₗ[R] S.X n}
    (hF : IsLift P Q f F) (hG : IsLift Q S g G) :
    IsLift P S (g ∘ₗ f) fun n => G n ∘ₗ F n := by
  constructor
  · rw [← LinearMap.comp_assoc, hG.zero, LinearMap.comp_assoc, hF.zero, LinearMap.comp_assoc]
  · intro n
    rw [← LinearMap.comp_assoc, hG.succ, LinearMap.comp_assoc, hF.succ, LinearMap.comp_assoc]

theorem IsLift.low {F : ∀ n, P.X n →ₗ[R] Q.X n} (hF : IsLift P Q f F) (n : ℕ) :
    Q.low n ∘ₗ F n = F (n - 1) ∘ₗ P.low n := by
  cases n with
  | zero => simp
  | succ n => exact hF.succ n

variable (N : Type*) [AddCommGroup N] [Module R N]

/-- A map of resolutions acts on the homology of the tensor products. -/
def torOf {F : ∀ n, P.X n →ₗ[R] Q.X n} (hF : IsLift P Q f F) (n : ℕ) :
    Tor N P n →ₗ[R] Tor N Q n :=
  homologyMap _ _ _ _ ((F n).rTensor N)
    (fun x hx => by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hF.low, LinearMap.rTensor_comp,
        LinearMap.comp_apply, hx, map_zero])
    (fun x => ⟨(F (n + 1)).rTensor N x, by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hF.succ, LinearMap.rTensor_comp,
        LinearMap.comp_apply]⟩)

/-- A map of resolutions acts on the homology of the modules of homomorphisms. -/
def extOf {F : ∀ n, P.X n →ₗ[R] Q.X n} (hF : IsLift P Q f F) (n : ℕ) :
    Ext N Q n →ₗ[R] Ext N P n :=
  homologyMap _ _ _ _ (LinearMap.lcomp R N (F n))
    (fun x hx => by
      change (x ∘ₗ F n) ∘ₗ P.d n = 0
      rw [LinearMap.comp_assoc, ← hF.succ, ← LinearMap.comp_assoc,
        show x ∘ₗ Q.d n = 0 from hx, LinearMap.zero_comp])
    (fun x => ⟨x ∘ₗ F (n - 1), by
      change (x ∘ₗ F (n - 1)) ∘ₗ P.low n = (x ∘ₗ Q.low n) ∘ₗ F n
      rw [LinearMap.comp_assoc, ← hF.low, LinearMap.comp_assoc]⟩)

theorem torOf_cls {F : ∀ n, P.X n →ₗ[R] Q.X n} (hF : IsLift P Q f F) (n : ℕ) (x hx) :
    ∃ hy, torOf N hF n (cls _ _ x hx) = cls _ _ ((F n).rTensor N x) hy := ⟨_, rfl⟩

theorem extOf_cls {F : ∀ n, P.X n →ₗ[R] Q.X n} (hF : IsLift P Q f F) (n : ℕ)
    (x : Q.X n →ₗ[R] N) (hx) :
    ∃ hy, extOf N hF n (cls _ _ x hx) = cls _ _ (x ∘ₗ F n) hy := ⟨_, rfl⟩

/-- The homotopy in degree `n`, written with the map out of degree `n`. -/
theorem homotopy_low {F G : ∀ n, P.X n →ₗ[R] Q.X n} (hF : IsLift P Q f F)
    (hG : IsLift P Q f G) (n : ℕ) :
    ∃ (h : P.X n →ₗ[R] Q.X (n + 1)) (k : P.X (n - 1) →ₗ[R] Q.X n),
      F n - G n = Q.d n ∘ₗ h + k ∘ₗ P.low n := by
  obtain ⟨h, h₀, hs⟩ := exists_homotopy P.d P.ε Q.d Q.ε f P.d_comp_d Q.exact₀ Q.exact hF hG
  cases n with
  | zero => exact ⟨h 0, 0, by simpa using h₀⟩
  | succ n => exact ⟨h (n + 1), h n, hs n⟩

/-- Homotopic maps induce the same map on `Tor`. -/
theorem torOf_eq {F G : ∀ n, P.X n →ₗ[R] Q.X n} (hF : IsLift P Q f F) (hG : IsLift P Q f G)
    (n : ℕ) : torOf N hF n = torOf N hG n := by
  obtain ⟨h, k, e⟩ := homotopy_low hF hG n
  exact homologyMap_eq _ _ _ _ _ _ _ _ _ _ (h.rTensor N) (k.rTensor N)
    (by rw [← LinearMap.rTensor_sub, e, LinearMap.rTensor_add, LinearMap.rTensor_comp,
      LinearMap.rTensor_comp])

/-- Homotopic maps induce the same map on `Ext`. -/
theorem extOf_eq {F G : ∀ n, P.X n →ₗ[R] Q.X n} (hF : IsLift P Q f F) (hG : IsLift P Q f G)
    (n : ℕ) : extOf N hF n = extOf N hG n := by
  obtain ⟨h, k, e⟩ := homotopy_low hF hG n
  refine homologyMap_eq _ _ _ _ _ _ _ _ _ _ (LinearMap.lcomp R N k) (LinearMap.lcomp R N h) ?_
  refine LinearMap.ext fun x => ?_
  change x ∘ₗ F n - x ∘ₗ G n = (x ∘ₗ k) ∘ₗ P.low n + (x ∘ₗ Q.d n) ∘ₗ h
  rw [← LinearMap.comp_sub, e, LinearMap.comp_add, LinearMap.comp_assoc, LinearMap.comp_assoc,
    add_comm]

variable (P Q f) in
/-- The map `Tor_n(M,N) → Tor_n(M',N)` induced by `f : M → M'`. -/
def torMap (n : ℕ) : Tor N P n →ₗ[R] Tor N Q n := torOf N (isLift_exists P Q f).choose_spec n

variable (P Q f) in
/-- The map `Ext^n(M',N) → Ext^n(M,N)` induced by `f : M → M'`. -/
def extMap (n : ℕ) : Ext N Q n →ₗ[R] Ext N P n := extOf N (isLift_exists P Q f).choose_spec n

theorem torMap_eq {F : ∀ n, P.X n →ₗ[R] Q.X n} (hF : IsLift P Q f F) (n : ℕ) :
    torMap P Q f N n = torOf N hF n := torOf_eq N _ hF n

theorem extMap_eq {F : ∀ n, P.X n →ₗ[R] Q.X n} (hF : IsLift P Q f F) (n : ℕ) :
    extMap P Q f N n = extOf N hF n := extOf_eq N _ hF n

variable (P) in
theorem torMap_id (n : ℕ) : torMap P P LinearMap.id N n = LinearMap.id := by
  rw [torMap_eq N (IsLift.id P)]
  refine homology_hom_ext fun x hx => ?_
  obtain ⟨_, e⟩ := torOf_cls N (IsLift.id P) n x hx
  rw [e, LinearMap.id_apply, cls_eq]
  exact ⟨0, by simp⟩

variable (P) in
theorem extMap_id (n : ℕ) : extMap P P LinearMap.id N n = LinearMap.id := by
  rw [extMap_eq N (IsLift.id P)]
  refine homology_hom_ext fun x hx => ?_
  obtain ⟨_, e⟩ := extOf_cls N (IsLift.id P) n x hx
  rw [e, LinearMap.id_apply, cls_eq]
  exact ⟨0, by simp⟩

theorem torMap_comp (n : ℕ) :
    torMap Q S g N n ∘ₗ torMap P Q f N n = torMap P S (g ∘ₗ f) N n := by
  obtain ⟨F, hF⟩ := isLift_exists P Q f
  obtain ⟨G, hG⟩ := isLift_exists Q S g
  rw [torMap_eq N hF, torMap_eq N hG, torMap_eq N (hF.comp hG)]
  refine homology_hom_ext fun x hx => ?_
  obtain ⟨_, e⟩ := torOf_cls N hF n x hx
  obtain ⟨_, e'⟩ := torOf_cls N hG n _ ‹_›
  obtain ⟨_, e''⟩ := torOf_cls N (hF.comp hG) n x hx
  rw [LinearMap.comp_apply, e, e', e'', cls_eq]
  exact ⟨0, by simp [LinearMap.rTensor_comp]⟩

theorem extMap_comp (n : ℕ) :
    extMap P Q f N n ∘ₗ extMap Q S g N n = extMap P S (g ∘ₗ f) N n := by
  obtain ⟨F, hF⟩ := isLift_exists P Q f
  obtain ⟨G, hG⟩ := isLift_exists Q S g
  rw [extMap_eq N hF, extMap_eq N hG, extMap_eq N (hF.comp hG)]
  refine homology_hom_ext fun x hx => ?_
  obtain ⟨_, e⟩ := extOf_cls N hG n x hx
  obtain ⟨_, e'⟩ := extOf_cls N hF n _ ‹_›
  obtain ⟨_, e''⟩ := extOf_cls N (hF.comp hG) n x hx
  rw [LinearMap.comp_apply, e, e', e'', cls_eq]
  exact ⟨0, by simp [LinearMap.comp_assoc]⟩

/-- Two resolutions of `M` give the same `Tor`: the maps over the identity are inverse. -/
def torEquiv (P Q : Resolution R M) (n : ℕ) : Tor N P n ≃ₗ[R] Tor N Q n :=
  LinearEquiv.ofLinearMap (torMap P Q LinearMap.id N n) (torMap Q P LinearMap.id N n)
    (by rw [torMap_comp, LinearMap.comp_id, torMap_id])
    (by rw [torMap_comp, LinearMap.comp_id, torMap_id])

/-- Two resolutions of `M` give the same `Ext`. -/
def extEquiv (P Q : Resolution R M) (n : ℕ) : Ext N P n ≃ₗ[R] Ext N Q n :=
  LinearEquiv.ofLinearMap (extMap Q P LinearMap.id N n) (extMap P Q LinearMap.id N n)
    (by rw [extMap_comp, LinearMap.comp_id, extMap_id])
    (by rw [extMap_comp, LinearMap.comp_id, extMap_id])

end Induced
/-- `mod.homological.lifting.proof`. (a) A map of modules lifts to a map from a complex of
projective modules to an exact sequence. (b) Two lifts are homotopic. (c) For resolutions `A` of
`M` and `B` of `N` all lifts induce the same maps on `Tor` and `Ext`; these maps respect
identities and compositions, and for two resolutions of one module they are isomorphisms. -/
theorem certificate
    {P Q : ℕ → Type*} [∀ n, AddCommGroup (P n)] [∀ n, Module R (P n)]
    [∀ n, Module.Projective R (P n)] [∀ n, AddCommGroup (Q n)] [∀ n, Module R (Q n)]
    {M N L : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup L] [Module R L]
    (dP : ∀ n, P (n + 1) →ₗ[R] P n) (εP : P 0 →ₗ[R] M)
    (dQ : ∀ n, Q (n + 1) →ₗ[R] Q n) (εQ : Q 0 →ₗ[R] N)
    (cP₀ : εP ∘ₗ dP 0 = 0) (cP : ∀ n, dP n ∘ₗ dP (n + 1) = 0)
    (sQ : Surjective εQ) (eQ₀ : Exact (dQ 0) εQ) (eQ : ∀ n, Exact (dQ (n + 1)) (dQ n))
    (f : M →ₗ[R] N) (g : N →ₗ[R] L)
    (Y : Type*) [AddCommGroup Y] [Module R Y] :
    (∃ F : ∀ n, P n →ₗ[R] Q n, εQ ∘ₗ F 0 = f ∘ₗ εP ∧ ∀ n, dQ n ∘ₗ F (n + 1) = F n ∘ₗ dP n) ∧
    (∀ F G : ∀ n, P n →ₗ[R] Q n,
      (εQ ∘ₗ F 0 = f ∘ₗ εP ∧ ∀ n, dQ n ∘ₗ F (n + 1) = F n ∘ₗ dP n) →
      (εQ ∘ₗ G 0 = f ∘ₗ εP ∧ ∀ n, dQ n ∘ₗ G (n + 1) = G n ∘ₗ dP n) →
      ∃ h : ∀ n, P n →ₗ[R] Q (n + 1), F 0 - G 0 = dQ 0 ∘ₗ h 0 ∧
        ∀ n, F (n + 1) - G (n + 1) = dQ (n + 1) ∘ₗ h (n + 1) + h n ∘ₗ dP n) ∧
    (∀ (A : Resolution R M) (B : Resolution R N) (n : ℕ),
      (∀ F (hF : IsLift A B f F), torOf Y hF n = torMap A B f Y n) ∧
      (∀ F (hF : IsLift A B f F), extOf Y hF n = extMap A B f Y n)) ∧
    (∀ (A : Resolution R M) (B : Resolution R N) (C : Resolution R L) (n : ℕ),
      torMap A A LinearMap.id Y n = LinearMap.id ∧
      extMap A A LinearMap.id Y n = LinearMap.id ∧
      torMap B C g Y n ∘ₗ torMap A B f Y n = torMap A C (g ∘ₗ f) Y n ∧
      extMap A B f Y n ∘ₗ extMap B C g Y n = extMap A C (g ∘ₗ f) Y n) ∧
    (∀ (A A' : Resolution R M) (n : ℕ),
      Bijective (torMap A A' LinearMap.id Y n) ∧ Bijective (extMap A A' LinearMap.id Y n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨F, hF⟩ := exists_lift dP εP dQ εQ f cP₀ cP sQ eQ₀ eQ
    exact ⟨F, hF.zero, hF.succ⟩
  · intro F G hF hG
    exact exists_homotopy dP εP dQ εQ f cP eQ₀ eQ ⟨hF.1, hF.2⟩ ⟨hG.1, hG.2⟩
  · exact fun A B n => ⟨fun F hF => (torMap_eq Y hF n).symm, fun F hF => (extMap_eq Y hF n).symm⟩
  · exact fun A B C n => ⟨torMap_id A Y n, extMap_id A Y n, torMap_comp Y n, extMap_comp Y n⟩
  · exact fun A A' n => ⟨(torEquiv Y A A' n).bijective, (extEquiv Y A' A n).bijective⟩

end Arche.Lessons.Homological.Lifting
