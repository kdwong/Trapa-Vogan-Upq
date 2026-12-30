import ClassicalFPP.PairedRowCoroots

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.SectionFour

variable {I V N ι : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup N] [Module ℂ N] [Finite ι]

/-- The signed coordinate vectors, indexed by two copies of the coordinate set. -/
def signedCoordinateVector (e : I → V) : I ⊕ I → V := Sum.elim e (fun i ↦ -e i)

/-- The roots of type C, expressed as differences of distinct signed coordinate vectors. -/
def symplecticCoordinateRoots (e : I → V) : Set V :=
  {x | ∃ p q : I ⊕ I, p ≠ q ∧ x = signedCoordinateVector e p - signedCoordinateVector e q}

private theorem signed_difference_preserved (e : I → V) (A : V →ₗ[ℂ] V)
    (σ : (I ⊕ I) ≃ (I ⊕ I))
    (hσ : ∀ p, A (signedCoordinateVector e p) = signedCoordinateVector e (σ p)) :
    Set.MapsTo A (symplecticCoordinateRoots e) (symplecticCoordinateRoots e) := by
  rintro x ⟨p, q, hpq, rfl⟩
  exact ⟨σ p, σ q, fun h ↦ hpq (σ.injective h), by rw [map_sub, hσ, hσ]⟩

theorem complex_symplectic_long_reflection_preserves (e : Basis I ℂ V) (i : I) :
    Set.MapsTo (Module.preReflection (2 • e i) (e.coord i))
      (symplecticCoordinateRoots e) (symplecticCoordinateRoots e) := by
  apply signed_difference_preserved e _ (Equiv.swap (Sum.inl i) (Sum.inr i))
  intro p
  have hb k : Module.preReflection (2 • e i) (e.coord i) (e k) =
      if k = i then -e k else e k := by
    by_cases hk : k = i
    · subst k
      simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply]
      module
    · simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply, hk, Ne.symm hk]
  cases p with
  | inl k =>
    by_cases hk : k = i
    · subst k; simp [signedCoordinateVector, hb, Equiv.swap_apply_def]
    · simp [signedCoordinateVector, hb, Equiv.swap_apply_def, hk, Ne.symm hk]
  | inr k =>
    change Module.preReflection (2 • e i) (e.coord i) (-e k) = _
    rw [map_neg, hb]
    by_cases hk : k = i
    · subst k; simp [signedCoordinateVector, Equiv.swap_apply_def]
    · simp [signedCoordinateVector, Equiv.swap_apply_def, hk, Ne.symm hk]

theorem complex_symplectic_difference_reflection_preserves (e : Basis I ℂ V)
    (i j : I) (hij : i ≠ j) :
    Set.MapsTo (Module.preReflection (e i - e j) (e.coord i - e.coord j))
      (symplecticCoordinateRoots e) (symplecticCoordinateRoots e) := by
  apply signed_difference_preserved e _ (Equiv.sumCongr (Equiv.swap i j) (Equiv.swap i j))
  intro p
  cases p with
  | inl k =>
    exact SectionSix.complex_coordinate_difference_reflection_basis e i j hij k
  | inr k =>
    change Module.preReflection (e i - e j) (e.coord i - e.coord j) (-e k) =
      -e (Equiv.swap i j k)
    rw [map_neg, SectionSix.complex_coordinate_difference_reflection_basis e i j hij k]

theorem complex_symplectic_long_corootFunctional (P : RootPairing ι ℂ V N) [P.IsRootSystem]
    (e : Basis I ℂ V) (he : Set.range P.root = symplecticCoordinateRoots e)
    (α : ι) (i : I) (hα : P.root α = 2 • e i) : P.coroot' α = e.coord i := by
  apply SectionSix.complex_corootFunctional_eq_of_preserving_reflection P α
  · simp [hα, Basis.coord_apply, Finsupp.single_apply]
  · rw [hα, he]
    exact complex_symplectic_long_reflection_preserves e i

theorem complex_symplectic_difference_corootFunctional (P : RootPairing ι ℂ V N)
    [P.IsRootSystem] (e : Basis I ℂ V)
    (he : Set.range P.root = symplecticCoordinateRoots e)
    (α : ι) (i j : I) (hij : i ≠ j) (hα : P.root α = e i - e j) :
    P.coroot' α = e.coord i - e.coord j := by
  apply SectionSix.complex_corootFunctional_eq_of_preserving_reflection P α
  · norm_num [hα, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  · rw [hα, he]
    exact complex_symplectic_difference_reflection_preserves e i j hij

theorem complex_symplectic_invariantForm_off_diagonal (P : RootPairing ι ℂ V N)
    [P.IsRootSystem] (B : P.InvariantForm) (e : Basis I ℂ V)
    (he : Set.range P.root = symplecticCoordinateRoots e) (i j : I) (hij : i ≠ j) :
    B.form (e i) (e j) = 0 := by
  obtain ⟨α, hα⟩ : ∃ α, P.root α = 2 • e j := by
    change 2 • e j ∈ Set.range P.root
    rw [he]
    exact ⟨Sum.inl j, Sum.inr j, by simp,
      by simp [signedCoordinateVector, two_smul]⟩
  have h := SectionSix.complex_invariantForm_two_mul_apply_root P B α (e i)
  rw [complex_symplectic_long_corootFunctional P e he α j hα, hα] at h
  have hc : e.coord j (e i) = 0 := by simp [Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  rw [hc, zero_mul] at h
  simp only [map_nsmul, nsmul_eq_mul] at h
  linear_combination (1 / 4 : ℂ) * h

theorem complex_symplectic_invariantForm_diagonal_eq (P : RootPairing ι ℂ V N)
    [P.IsRootSystem] (B : P.InvariantForm) (e : Basis I ℂ V)
    (he : Set.range P.root = symplecticCoordinateRoots e) (i j : I) :
    B.form (e i) (e i) = B.form (e j) (e j) := by
  by_cases hij : i = j
  · rw [hij]
  have hji : j ≠ i := Ne.symm hij
  obtain ⟨α, hα⟩ : ∃ α, P.root α = e i - e j := by
    change e i - e j ∈ Set.range P.root
    rw [he]
    exact ⟨Sum.inl i, Sum.inl j, by simpa, rfl⟩
  have h := SectionSix.complex_invariantForm_two_mul_apply_root P B α (e i)
  rw [complex_symplectic_difference_corootFunctional P e he α i j hij hα, hα] at h
  have hc : (e.coord i - e.coord j) (e i) = 1 := by
    simp [Basis.coord_apply, Finsupp.single_apply, hij, hji]
  rw [hc, one_mul] at h
  simp only [map_sub, LinearMap.sub_apply] at h
  rw [complex_symplectic_invariantForm_off_diagonal P B e he i j hij,
    complex_symplectic_invariantForm_off_diagonal P B e he j i hji] at h
  linear_combination h

end ClassicalFPP.SectionFour
