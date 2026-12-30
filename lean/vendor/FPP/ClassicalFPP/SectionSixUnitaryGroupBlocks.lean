import ClassicalFPP.SectionSixUnitaryGroups
import ClassicalFPP.SectionSixUnitaryBlocks

/-! The product of unitary groups on distinct positive rotation levels. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {B : Type*} [Fintype B] [DecidableEq B]
  {I : B → Type*} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]

def complexBlockDiagonalUnitsHom :
    (∀ b, (Matrix (I b) (I b) ℂ)ˣ) →* (Matrix (Sigma I) (Sigma I) ℂ)ˣ where
  toFun g :=
    { val := Matrix.blockDiagonal' (fun b ↦ (g b : Matrix (I b) (I b) ℂ))
      inv := Matrix.blockDiagonal' (fun b ↦ (↑(g b)⁻¹ : Matrix (I b) (I b) ℂ))
      val_inv := by
        rw [← Matrix.blockDiagonal'_mul]
        simp only [Units.mul_inv]
        exact Matrix.blockDiagonal'_one
      inv_val := by
        rw [← Matrix.blockDiagonal'_mul]
        simp only [Units.inv_mul]
        exact Matrix.blockDiagonal'_one }
  map_one' := Units.ext Matrix.blockDiagonal'_one
  map_mul' g h := by
    apply Units.ext
    exact Matrix.blockDiagonal'_mul (fun b ↦ (g b : Matrix (I b) (I b) ℂ))
      (fun b ↦ (h b : Matrix (I b) (I b) ℂ))

theorem unitary_group_blockDiagonal_iff (D : ∀ b, Matrix (I b) (I b) ℝ)
    (X : ∀ b, Matrix (I b) (I b) ℂ) :
    star (Matrix.blockDiagonal' X) * (Matrix.blockDiagonal' D).map (algebraMap ℝ ℂ) *
        Matrix.blockDiagonal' X = (Matrix.blockDiagonal' D).map (algebraMap ℝ ℂ) ↔
      ∀ b, star (X b) * (D b).map (algebraMap ℝ ℂ) * X b = (D b).map (algebraMap ℝ ℂ) := by
  rw [Matrix.blockDiagonal'_map _ _ (map_zero (algebraMap ℝ ℂ))]
  change (Matrix.blockDiagonal' X)ᴴ * _ * Matrix.blockDiagonal' X = _ ↔ _
  rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_mul, Matrix.blockDiagonal'_inj]
  exact funext_iff

def unitaryBlockGroupHom (D : ∀ b, Matrix (I b) (I b) ℝ) (c : B → ℝ) :
    (∀ b, unitarySignatureGroup (D b)) →*
      unitaryWeightedGroup (Matrix.blockDiagonal' D) (fun i : Sigma I ↦ c i.1) where
  toFun g := ⟨complexBlockDiagonalUnitsHom (fun b ↦ (g b).val),
    (unitary_group_blockDiagonal_iff D _).mpr (fun b ↦ (g b).property), by
      change Commute (Matrix.blockDiagonal' (fun b ↦ ((g b).val : Matrix (I b) (I b) ℂ)))
        (complexRotationDiagonal (fun i : Sigma I ↦ c i.1))
      exact (sub_eq_zero.mp (show
        complexRotationDiagonal (fun i : Sigma I ↦ c i.1) * Matrix.blockDiagonal' _ -
          Matrix.blockDiagonal' _ * complexRotationDiagonal (fun i : Sigma I ↦ c i.1) = 0
        from blockDiagonal_mem_complexDiagonalCentralizer c _)).symm⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact Matrix.blockDiagonal'_one
  map_mul' g h := by
    apply Subtype.ext
    exact complexBlockDiagonalUnitsHom.map_mul (fun b ↦ (g b).val) (fun b ↦ (h b).val)

theorem unitaryBlockGroupHom_bijective (D : ∀ b, Matrix (I b) (I b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c) : Function.Bijective (unitaryBlockGroupHom D c) := by
  constructor
  · intro g h he
    have he' : Matrix.blockDiagonal' (fun b ↦ ((g b).val : Matrix (I b) (I b) ℂ)) =
        Matrix.blockDiagonal' (fun b ↦ ((h b).val : Matrix (I b) (I b) ℂ)) :=
      congrArg (fun a ↦ (a.val : Matrix (Sigma I) (Sigma I) ℂ)) he
    have hgh := Matrix.blockDiagonal'_injective he'
    funext b
    exact Subtype.ext (Units.ext (congrFun hgh b))
  · intro g
    have hcent (u : (Matrix (Sigma I) (Sigma I) ℂ)ˣ)
        (hu : Commute (u : Matrix (Sigma I) (Sigma I) ℂ)
          (complexRotationDiagonal (fun i : Sigma I ↦ c i.1))) :
        (u : Matrix (Sigma I) (Sigma I) ℂ) =
          Matrix.blockDiagonal' (Matrix.blockDiag' (u : Matrix (Sigma I) (Sigma I) ℂ)) := by
      apply complexDiagonalCentralizer_eq_blockDiagonal c hc
      exact sub_eq_zero.mpr hu.eq.symm
    have hA := hcent g.val g.property.2
    have hB := hcent g.val⁻¹ g.property.2.units_inv_left
    let A := Matrix.blockDiag' (g.val : Matrix (Sigma I) (Sigma I) ℂ)
    let B' := Matrix.blockDiag' (↑g.val⁻¹ : Matrix (Sigma I) (Sigma I) ℂ)
    have hAB : ∀ b, A b * B' b = 1 := by
      have he : Matrix.blockDiagonal' (fun b ↦ A b * B' b) = 1 := by
        rw [Matrix.blockDiagonal'_mul, ← hA, ← hB]
        exact g.val.val_inv
      intro b
      simpa only [Matrix.blockDiag'_blockDiagonal', Matrix.blockDiag'_one, Pi.one_apply] using
        congrArg (fun M ↦ Matrix.blockDiag' M b) he
    have hBA : ∀ b, B' b * A b = 1 := by
      have he : Matrix.blockDiagonal' (fun b ↦ B' b * A b) = 1 := by
        rw [Matrix.blockDiagonal'_mul, ← hB, ← hA]
        exact g.val.inv_val
      intro b
      simpa only [Matrix.blockDiag'_blockDiagonal', Matrix.blockDiag'_one, Pi.one_apply] using
        congrArg (fun M ↦ Matrix.blockDiag' M b) he
    let u : ∀ b, (Matrix (I b) (I b) ℂ)ˣ := fun b ↦ ⟨A b, B' b, hAB b, hBA b⟩
    have hu : ∀ b, u b ∈ unitarySignatureGroup (D b) := by
      apply (unitary_group_blockDiagonal_iff D A).mp
      rw [← hA]
      exact g.property.1
    refine ⟨fun b ↦ ⟨u b, hu b⟩, Subtype.ext (Units.ext ?_)⟩
    exact hA.symm

def unitaryBlockGroupEquiv (D : ∀ b, Matrix (I b) (I b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c) :
    (∀ b, unitarySignatureGroup (D b)) ≃*
      unitaryWeightedGroup (Matrix.blockDiagonal' D) (fun i : Sigma I ↦ c i.1) :=
  MulEquiv.ofBijective (unitaryBlockGroupHom D c) (unitaryBlockGroupHom_bijective D c hc)

def orthogonalPositiveBlockGroupsEquiv (D : ∀ b, Matrix (I b) (I b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (∀ b, unitarySignatureGroup (D b)) ≃*
      orthogonalWeightedGroup (Matrix.blockDiagonal' D) (fun i : Sigma I ↦ c i.1) :=
  (unitaryBlockGroupEquiv D c hc).trans
    (unitaryWeightedGroupEquiv _ _ (fun i ↦ hpos i.1))

theorem orthogonalPositiveBlockGroupsEquiv_apply (D : ∀ b, Matrix (I b) (I b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b)
    (g : ∀ b, unitarySignatureGroup (D b)) :
    ((orthogonalPositiveBlockGroupsEquiv D c hc hpos g).val :
        Matrix (Sigma I ⊕ Sigma I) (Sigma I ⊕ Sigma I) ℝ) =
      complexMatrixRealification (Matrix.blockDiagonal'
        (fun b ↦ ((g b).val : Matrix (I b) (I b) ℂ))) := rfl

end ClassicalFPP.SectionSix
