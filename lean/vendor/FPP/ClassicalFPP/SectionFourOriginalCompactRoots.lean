import ClassicalFPP.SectionFourOriginalCompactCartan

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ)
local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
local notation "K" => (originalSymplecticCartanPair r).k
local notation "h" => originalNativeCompactCartan r
local notation "D" => originalNativeCompactLieEquiv r
local notation "M" => Matrix (Fin r) (Fin r) ℂ

private theorem compact_bracket_entry (H : h) (X : K) (i j : Fin r) :
    D ⁅H.val, X⁆ i j = (D H.val i i - D H.val j j) * D X i j := by
  rw [(D).map_lie]
  have hd : D H.val = Matrix.diagonal (D H.val).diag :=
    (Matrix.IsDiag.diagonal_diag H.property).symm
  change ((D H.val) * (D X) - (D X) * (D H.val)) i j = _
  rw [hd, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  ring

private theorem compact_iterate_entry (H : h) (t : ℂ) (X : K) (i j : Fin r) (n : ℕ) :
    D (((LieModule.toEnd ℂ h K H - t • 1) ^ n) X) i j =
      (D H.val i i - D H.val j j - t) ^ n * D X i j := by
  let T : Module.End ℂ K := LieModule.toEnd ℂ h K H - t • 1
  change D ((T ^ n) X) i j = _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change D (⁅H.val, (T ^ n) X⁆ - t • (T ^ n) X) i j = _
    rw [map_sub, map_smul]
    change D ⁅H.val, (T ^ n) X⁆ i j - t * D ((T ^ n) X) i j = _
    rw [compact_bracket_entry, ih, pow_succ']
    ring

/-- Generalized compact weights are exactly the differences attached
to the nonzero entries in the actual native coordinates. -/
theorem originalNativeCompact_genWeightSpace_iff (χ : h → ℂ) (X : K) :
    X ∈ genWeightSpace K χ ↔
      ∀ i j, D X i j ≠ 0 → ∀ H : h, χ H = D H.val i i - D H.val j j := by
  constructor
  · intro hX i j hij H
    obtain ⟨n, hn⟩ := (mem_genWeightSpace K χ X).mp hX H
    have he := congrArg (fun Y : K ↦ D Y i j) hn
    rw [compact_iterate_entry, map_zero, Matrix.zero_apply] at he
    exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_right hij))).symm
  · intro hx
    apply weightSpace_le_genWeightSpace K χ
    apply (mem_weightSpace _ _).mpr
    intro H
    apply (D).injective
    ext i j
    change D ⁅H.val, X⁆ i j = D (χ H • X) i j
    rw [compact_bracket_entry, map_smul]
    change (D H.val i i - D H.val j j) * D X i j = χ H * D X i j
    by_cases hz : D X i j = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [hx i j hz H]

private def compact_diagonal_unit (i : Fin r) : h :=
  ⟨(D).symm (Matrix.diagonal (Pi.single i 1)), by
    change (D ((D).symm (Matrix.diagonal (Pi.single i 1)))).IsDiag
    rw [(D).apply_symm_apply]
    exact Matrix.isDiag_diagonal _⟩

private theorem compact_diagonal_unit_entry (i j : Fin r) :
    D (compact_diagonal_unit r i).val j j = (Pi.single i (1 : ℂ) : Fin r → ℂ) j := by
  change (D ((D).symm (Matrix.diagonal (Pi.single i 1)))) j j = _
  rw [(D).apply_symm_apply, Matrix.diagonal_apply_eq]

/-- Distinct ordered coordinate pairs give distinct original compact roots. -/
theorem originalNativeCompact_root_pair_unique {i j p q : Fin r} (hij : i ≠ j)
    (he : ∀ H : h, D H.val i i - D H.val j j = D H.val p p - D H.val q q) :
    i = p ∧ j = q := by
  have hp : i = p := by
    by_contra hn
    have hx := he (compact_diagonal_unit r i)
    simp only [compact_diagonal_unit_entry, Pi.single_eq_same] at hx
    have hj : (Pi.single i (1 : ℂ) : Fin r → ℂ) j = 0 := Pi.single_eq_of_ne hij.symm 1
    have hp : (Pi.single i (1 : ℂ) : Fin r → ℂ) p = 0 := Pi.single_eq_of_ne (Ne.symm hn) 1
    rw [hj, hp] at hx
    by_cases hq : q = i
    · subst q
      norm_num at hx
    · rw [Pi.single_eq_of_ne hq] at hx
      norm_num at hx
  subst p
  refine ⟨rfl, ?_⟩
  by_contra hn
  have hx := he (compact_diagonal_unit r j)
  simp only [compact_diagonal_unit_entry, Pi.single_eq_same, Pi.single_eq_of_ne hij,
    Pi.single_eq_of_ne (Ne.symm hn)] at hx
  norm_num at hx

/-- Every root of the actual original compact Cartan is e_i-e_j
for a unique ordered pair of distinct original indices. -/
theorem originalNativeCompact_root_coordinates (α : (h).root) :
    ∃ i j : Fin r, i ≠ j ∧ ∀ H : h, α.1 H = D H.val i i - D H.val j j := by
  let χ : h → ℂ := α.1
  have hnb : genWeightSpace K χ ≠ ⊥ := α.1.genWeightSpace_ne_bot
  obtain ⟨X, hX, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (genWeightSpace K χ).toSubmodule ≠ ⊥ from fun he ↦
      hnb (LieSubmodule.toSubmodule_injective he))
  have hx' : D X ≠ 0 := fun he ↦ hx ((D).injective (he.trans (map_zero D).symm))
  obtain ⟨i, j, hij⟩ : ∃ i j, D X i j ≠ 0 := by
    by_contra! he
    exact hx' (Matrix.ext fun p q ↦ he p q)
  have he := (originalNativeCompact_genWeightSpace_iff r χ X).mp hX i j hij
  refine ⟨i, j, ?_, he⟩
  rintro rfl
  apply (h).isNonZero_coe_root α
  exact funext fun H ↦ (he H).trans (sub_self _)

/-- Every difference of two distinct original coordinates is a compact root. -/
theorem exists_originalNativeCompact_root_of_pair (i j : Fin r) (hij : i ≠ j) :
    ∃ α : (h).root, ∀ H : h, α.1 H = D H.val i i - D H.val j j := by
  classical
  let χ (H : h) := D H.val i i - D H.val j j
  let X := (D).symm (Matrix.single i j 1)
  have hDX : D X = Matrix.single i j 1 := (D).apply_symm_apply _
  have hX : X ∈ genWeightSpace K χ := by
    apply (originalNativeCompact_genWeightSpace_iff r χ X).mpr
    intro p q hpq H
    rw [hDX, Matrix.single_apply] at hpq
    split at hpq
    · obtain ⟨rfl, rfl⟩ := ‹i = p ∧ j = q›
      rfl
    · exact (hpq rfl).elim
  have hXne : X ≠ 0 := fun he ↦ by
    have hz := congrArg (fun Y : K ↦ D Y i j) he
    simp [hDX] at hz
  let w : Weight ℂ h K := ⟨χ, fun he ↦ hXne (by simpa only [he, LieSubmodule.mem_bot] using hX)⟩
  have hw : w.IsNonZero := by
    intro he
    have hz : χ (compact_diagonal_unit r i) = 0 := congrFun he (compact_diagonal_unit r i)
    simp [χ, compact_diagonal_unit_entry, Pi.single_eq_of_ne hij.symm] at hz
  exact ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩, fun _ ↦ rfl⟩

/-- The original compact root space is the corresponding matrix line
under the actual native compact Lie equivalence. -/
theorem originalNativeCompact_rootSpace_iff (i j : Fin r) (hij : i ≠ j) (X : K) :
    X ∈ rootSpace h (fun H ↦ D H.val i i - D H.val j j) ↔
      ∃ z : ℂ, D X = Matrix.single i j z := by
  rw [originalNativeCompact_genWeightSpace_iff]
  constructor
  · intro hx
    refine ⟨D X i j, Matrix.ext fun p q ↦ ?_⟩
    by_cases hpq : i = p ∧ j = q
    · obtain ⟨rfl, rfl⟩ := hpq
      simp
    · have hz : D X p q = 0 := by
        by_contra hn
        exact hpq (originalNativeCompact_root_pair_unique r hij (hx p q hn))
      simp [Matrix.single_apply, hpq, hz]
  · rintro ⟨z, hz⟩ p q hn H
    rw [hz, Matrix.single_apply] at hn
    split at hn
    · obtain ⟨rfl, rfl⟩ := ‹i = p ∧ j = q›
      rfl
    · exact (hn rfl).elim

end ClassicalFPP.SectionFour
