import ClassicalFPP.SectionFourLeviPositiveTrace
import ClassicalFPP.SectionFourMatrixLowerTrace
import ClassicalFPP.SectionFourParabolicMatrixSection

/-! The actual Levi half-sum in the lower matrix Borel convention. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {S : Type*} [LieRing S] [LieAlgebra ℂ S] (n : ℕ)
  (e : (Matrix (Fin n) (Fin n) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
  (r : Q.C.h →ₗ⁅ℂ⁆ matrixDiagonalLie n)
  (hr : (matrixDiagonalLie n).incl.comp r =
    ((LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom).comp
      (LieSubalgebra.inclusion Q.cartan_le_levi))

local notation "G" => ℂ ⊗[ℝ] g₀
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "f" => e.toLieHom.comp (LieHom.inl ℂ (Matrix (Fin n) (Fin n) ℂ) S)
local notation "pr" => (LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom
local notation "i" => productMatrixCartanInclusion Q n e r hr

/-- The original positive Levi half-sum restricts to the standard lower
half-sum on an actual matrix direct factor. The spectator contributes zero. -/
theorem productMatrix_rhoL
    (hNi : ∀ x : matrixLowerStrictLie n, (f) x.val ∈ Q.leviPositiveRootSubalgebra)
    (hNr : ∀ x : Q.leviPositiveRootSubalgebra, (pr) (x : Q.l) ∈ matrixLowerStrictLie n)
    (H : matrixDiagonalLie n) :
    Q.rhoL ((i) H) = matrixRowWeight n (fun k ↦ -matrixStandardRho n k) H := by
  let J : matrixLowerStrictLie n →ₗ[ℂ] Q.leviPositiveRootSubalgebra :=
    ((f).toLinearMap.comp (matrixLowerStrictLie n).incl.toLinearMap).codRestrict
      Q.leviPositiveRootSubalgebra.toSubmodule hNi
  let R : Q.leviPositiveRootSubalgebra →ₗ[ℂ] matrixLowerStrictLie n :=
    ((pr).toLinearMap.comp Q.leviPositiveRootSubalgebra.incl.toLinearMap).codRestrict
      (matrixLowerStrictLie n).toSubmodule hNr
  have hRJ : R.comp J = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (e.symm (e (x.val, 0))).1 = x.val
    rw [e.symm_apply_apply]
  let B := matrixLowerCartanAction n H
  let A : Module.End ℂ Q.leviPositiveRootSubalgebra := J.comp (B.comp R)
  have hA (x : Q.leviPositiveRootSubalgebra) :
      ((A x : Q.l) : G) = ⁅((i) H : G), ((x : Q.l) : G)⁆ := by
    have he : (A x : Q.l) = ⁅(j) ((i) H), (x : Q.l)⁆ := by
      apply e.symm.injective
      have hj : (j) ((i) H) = e (H.val, 0) :=
        DFunLike.congr_fun (productMatrixCartanInclusion_square Q n e r hr) H
      change e.symm (e ((B (R x)).val, 0)) = e.symm ⁅(j) ((i) H), (x : Q.l)⁆
      rw [hj, LieEquiv.map_lie, e.symm_apply_apply, e.symm_apply_apply]
      apply Prod.ext
      · exact matrixLowerCartanAction_val n H (R x)
      · exact (zero_lie _).symm
    exact congrArg Subtype.val he
  have ht : LinearMap.trace ℂ Q.leviPositiveRootSubalgebra A =
      LinearMap.trace ℂ (matrixLowerStrictLie n) B := by
    change LinearMap.trace ℂ Q.leviPositiveRootSubalgebra ((J.comp B).comp R) = _
    rw [LinearMap.trace_comp_comm' R (J.comp B), ← LinearMap.comp_assoc,
      hRJ, LinearMap.id_comp]
  calc
    Q.rhoL ((i) H) = (1 / 2 : ℂ) * LinearMap.trace ℂ Q.leviPositiveRootSubalgebra A :=
      leviPositive_half_trace Q ((i) H) A hA
    _ = (1 / 2 : ℂ) * LinearMap.trace ℂ (matrixLowerStrictLie n) B :=
      congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) ht
    _ = _ := matrixLowerCartanAction_half_trace n H

end ClassicalFPP.SectionFour
