import Upq.Aq.BlockStage
import AlgebraicFPP.UnitaryCompactBlockGrading
import AlgebraicFPP.Symplectic.BlockEvaluation
import AlgebraicFPP.UnitaryAxisRadicalTrace

/-! # The central character of a block principal series -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p q : ℕ} {G : UnitaryPair p q} {d : UnitaryBlockDatum p q}
  {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : G.coords.BlockInductionCoordinates d B D)

open UnitaryMatrixCoordinates BlockRestrictions WithConv RationalComodule Matrix
attribute [local instance] AlgHom.convGroup
variable (z : Fin d.length → ℂ)
local notation "t" => z ∘ d.coordinateBlock

theorem central (H : Q.levi) (he : G.coords.lie H.val = diagonal (t))
    (X : Q.levi) : ⁅H,X⁆ = 0 := by
  apply Subtype.ext
  apply (show Function.Injective G.coords.lie from G.coords.lie.injective)
  change G.coords.lie ⁅H.val,X.val⁆ = G.coords.lie 0
  rw [G.coords.lie.map_lie,map_zero,he,Ring.lie_def,sub_eq_zero]
  refine Matrix.ext fun i j ↦ ?_
  rw [diagonal_mul,mul_diagonal]
  by_cases h : d.coordinateBlock i = d.coordinateBlock j
  · simp only [Function.comp_apply,h,mul_comm]
  rw [(Q.levi_entries X.val).mp X.property i j h,mul_zero,zero_mul]

theorem fixed (H : Q.levi) (he : G.coords.lie H.val = diagonal (t))
    (k : B →ₐ[ℂ] ℂ) : atPoint k Q.leviPair.adjoint H = H := by
  apply Subtype.ext
  change Q.levi.incl (atPoint k Q.leviPair.adjoint H) = H.val
  rw [PairLieInclusion.point Q.levi_inclusion,PairCompactRestriction.point
    Q.ambient_restriction (toConv k)]
  apply G.coords.lie.injective
  change G.coords.lie (atPoint _ _ H.val) = G.coords.lie H.val
  rw [adjoint_matrix (C := G.coords),he]
  apply diagonal_conjugation
  · let u := pointPullback Q.restriction (toConv k)
    exact (G.coords.compactMatrix_mul u u⁻¹).symm.trans
      ((congrArg (fun y : WithConv ((ℂ ⊗[ℝ] G.A₀) →ₐ[ℂ] ℂ) ↦
        G.coords.compactCoordinateMatrix.map y.ofConv) (mul_inv_cancel u)).trans G.coords.compactMatrix_one)
  intro i j h
  have hz : Q.restriction (G.coords.compactCoordinateMatrix i j) = 0 := by
    change G.coords.compactCoordinateMatrix i j ∈ RingHom.ker Q.restriction.toAlgHom.toRingHom
    rw [Q.restriction_kernel]
    exact Ideal.subset_span ⟨i,j,fun e ↦ h (congrArg z e),rfl⟩
  change k (Q.restriction (G.coords.compactCoordinateMatrix i j)) = 0
  rw [hz,map_zero]

theorem central_map (H : Q.levi) (he : G.coords.lie H.val = diagonal (t))
    (Z : Representations.{0} Q.leviPair) (c : ℂ) :
    Z.Intertwines Z (Z.action H - c • LinearMap.id) := by
  constructor
  · intro X v
    have hc := Z.action.map_lie H X
    rw [central Q z H he X,map_zero,Ring.lie_def,eq_comm,sub_eq_zero] at hc
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul]
    exact congrArg (· - c • Z.action X v) (LinearMap.congr_fun hc v)
  symm
  exact colinear_of_algebraicPoints Q.leviPairPresentation.separates
    (c := Z.coaction) (d := Z.coaction) (Z.action H - c • LinearMap.id) fun k v ↦ by
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
        Z.atPoint_action,fixed Q z H he]

theorem principal_scalar_of {Z : Representations.{0} Q.leviPair}
    {L : Representations.{0} Q.borelPair} {N : Representations.{0} Q.splitLeviPair}
    {j : Z.V →ₗ[ℂ] N.V} (hN : IsCoinduced (LieSubalgebra.inclusion Q.borel_le) L N)
    (hj : IsZuckerman Q.cartanRestriction.toCoalgHom.toLinearMap N Z j)
    (H : Q.borel) (he : G.coords.lie H.val = diagonal (t)) (c : ℂ)
    (hL : ∀ w, L.action H w = c • w) (v : Z.V) :
    Z.action (LieSubalgebra.inclusion Q.borel_le H) v = c • v := by
  obtain ⟨b,hb⟩ := hN.separating
  let X := LieSubalgebra.inclusion Q.borel_le H
  let F := Z.action X - c • LinearMap.id
  have hF : Z.Intertwines Z F := central_map Q z X he Z _
  have hi := (restrictCompact_intertwines_iff Q.splitCompactRestriction Z N j).mpr hj.1
  have hzero : j.comp F = 0 := by
    apply hb.2 _ _ (intertwines_comp hi (restrictCompact_map Q.splitCompactRestriction hF))
    intro w
    change Z.V at w
    change b (j (Z.action X w - c • w)) = 0
    rw [map_sub,map_smul,map_sub,map_smul,sub_eq_zero]
    have ht : j (Z.action X w) = N.action (LieSubalgebra.inclusion Q.borel_le H) (j w) :=
      hj.1.1 X w
    rw [ht,hb.1.1,hL]
  have hf := hj.map_ext hF (intertwines_zero Z Z) (hzero.trans (LinearMap.comp_zero j).symm)
  exact sub_eq_zero.mp (LinearMap.congr_fun hf v)

theorem principal_scalar {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    (H : Q.borel) (he : G.coords.lie H.val = diagonal (t)) (v : Z.V) :
    Z.action (LieSubalgebra.inclusion Q.borel_le H) v = Q.inducingDifferential H • v := by
  obtain ⟨L,N,j,hL,hN,hj⟩ := hZ
  exact principal_scalar_of Q z hN hj H he _ (hL.2.1 H) v

end Upq.Aq.BlockInduction
end
