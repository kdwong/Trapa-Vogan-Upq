import ClassicalFPP.SectionFourOriginalCompactRoots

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

/-- The unique ordered pair of original indices defining a compact root. -/
def originalNativeCompactRootPair (α : (h).root) :
    {p : Fin r × Fin r // p.1 ≠ p.2 ∧
      ∀ H : h, α.1 H = D H.val p.1 p.1 - D H.val p.2 p.2} := by
  apply Classical.choice
  obtain ⟨i, j, hij, hα⟩ := originalNativeCompact_root_coordinates r α
  exact ⟨⟨(i, j), hij, hα⟩⟩

/-- The compact coroot in the actual original Cartan. -/
def originalNativeCompactCoroot (α : (h).root) : h :=
  (originalNativeCompactCartanCoordinates r).symm
    (Pi.single (originalNativeCompactRootPair r α).val.1 1 -
      Pi.single (originalNativeCompactRootPair r α).val.2 1)

theorem originalNativeCompactCoroot_matrix (α : (h).root) :
    D (originalNativeCompactCoroot r α).val =
      Matrix.diagonal
        (Pi.single (originalNativeCompactRootPair r α).val.1 1 -
          Pi.single (originalNativeCompactRootPair r α).val.2 1) := by
  change D ((D).symm (Matrix.diagonal _)) = _
  exact (D).apply_symm_apply _

theorem originalNativeCompactCoroot_normalized (α : (h).root) :
    α.1 (originalNativeCompactCoroot r α) = 2 := by
  have hα := (originalNativeCompactRootPair r α).property.2
  have hij := (originalNativeCompactRootPair r α).property.1
  rw [hα, originalNativeCompactCoroot_matrix]
  norm_num [Pi.single_apply, hij, Ne.symm hij]

private theorem single_bracket_diagonal (i j : Fin r) :
    ⁅(Matrix.single i j 1 : M), Matrix.single j i 1⁆ =
      Matrix.diagonal ((Pi.single i 1 : Fin r → ℂ) - Pi.single j 1) := by
  change (Matrix.single i j 1 : M) * Matrix.single j i 1 -
    Matrix.single j i 1 * Matrix.single i j 1 = _
  simp only [Matrix.single_mul_single_same, mul_one]
  ext p q
  by_cases hpq : p = q
  · subst q
    simp [Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply, eq_comm]
  · have hi : ¬ (i = p ∧ i = q) := fun he ↦ hpq (he.1.symm.trans he.2)
    have hj : ¬ (j = p ∧ j = q) := fun he ↦ hpq (he.1.symm.trans he.2)
    simp [Matrix.single_apply, Matrix.diagonal_apply, hpq, hi, hj]

/-- The original coroot is the bracket of vectors in the opposite
original compact root spaces. -/
theorem originalNativeCompactCoroot_bracket (α : (h).root) :
    ∃ (x : rootSpace h (α.1 : h → ℂ))
      (y : rootSpace h (fun H ↦ -α.1 H)),
      ⁅(x : K), (y : K)⁆ = (originalNativeCompactCoroot r α).val := by
  let p := originalNativeCompactRootPair r α
  let i := p.val.1
  let j := p.val.2
  have hij : i ≠ j := p.property.1
  have hα : (α.1 : h → ℂ) = fun H ↦ D H.val i i - D H.val j j :=
    funext p.property.2
  have hneg : (fun H : h ↦ -α.1 H) = fun H ↦ D H.val j j - D H.val i i := by
    funext H
    rw [p.property.2]
    ring
  let x₀ : K := (D).symm (Matrix.single i j 1)
  let y₀ : K := (D).symm (Matrix.single j i 1)
  have hx : x₀ ∈ rootSpace h (α.1 : h → ℂ) := by
    rw [hα, originalNativeCompact_rootSpace_iff r i j hij]
    exact ⟨1, (D).apply_symm_apply _⟩
  have hy : y₀ ∈ rootSpace h (fun H ↦ -α.1 H) := by
    rw [hneg, originalNativeCompact_rootSpace_iff r j i hij.symm]
    exact ⟨1, (D).apply_symm_apply _⟩
  refine ⟨⟨x₀, hx⟩, ⟨y₀, hy⟩, ?_⟩
  apply (D).injective
  change D ⁅(D).symm (Matrix.single i j 1), (D).symm (Matrix.single j i 1)⁆ =
    D (originalNativeCompactCoroot r α).val
  rw [(D).map_lie, (D).apply_symm_apply, (D).apply_symm_apply,
    single_bracket_diagonal, originalNativeCompactCoroot_matrix]

/-- A regular element selecting the usual positive compact roots. -/
def originalNativeCompactPositiveElement : h :=
  (originalNativeCompactCartanCoordinates r).symm (fun i ↦ -(i.val : ℂ))

theorem originalNativeCompactPositiveElement_root (α : (h).root) :
    α.1 (originalNativeCompactPositiveElement r) =
      (((originalNativeCompactRootPair r α).val.2.val : ℂ) -
        ((originalNativeCompactRootPair r α).val.1.val : ℂ)) := by
  rw [(originalNativeCompactRootPair r α).property.2]
  have hm : D (originalNativeCompactPositiveElement r).val =
      Matrix.diagonal (fun i ↦ -(i.val : ℂ)) := (D).apply_symm_apply _
  rw [hm]
  simp only [Matrix.diagonal_apply_eq]
  ring

theorem originalNativeCompactPositiveElement_regular (α : (h).root) :
    (α.1 (originalNativeCompactPositiveElement r)).re ≠ 0 := by
  rw [originalNativeCompactPositiveElement_root]
  simp only [Complex.sub_re, Complex.natCast_re]
  have hij := (originalNativeCompactRootPair r α).property.1
  intro he
  have hv : (originalNativeCompactRootPair r α).val.2.val =
      (originalNativeCompactRootPair r α).val.1.val := by exact_mod_cast (sub_eq_zero.mp he)
  exact hij (Fin.ext hv.symm)

theorem originalNativeCompactPositiveElement_positive_iff (α : (h).root) :
    0 < (α.1 (originalNativeCompactPositiveElement r)).re ↔
      (originalNativeCompactRootPair r α).val.1 < (originalNativeCompactRootPair r α).val.2 := by
  rw [originalNativeCompactPositiveElement_root]
  simp only [Complex.sub_re, Complex.natCast_re, sub_pos, Nat.cast_lt]
  rfl

end ClassicalFPP.SectionFour
