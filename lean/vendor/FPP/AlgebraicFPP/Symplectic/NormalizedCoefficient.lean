import AlgebraicFPP.Symplectic.StandardEvaluation
import AlgebraicFPP.Symplectic.BlockCoordinateProjection
import SharedGK.CharacterTwists.DeterminantData

/-! Removing the determinant twist from the image of an evaluation
homomorphism on the parabolic. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

def splitCompactRestriction : GKCoordinates.CompactRestriction Q.leviPair Q.splitLeviPair where
  coordinate := Q.cartanRestriction
  tangent := Q.split_restriction.1.choose
  inclusion_eq := Q.split_restriction.1.choose_spec.2.symm
  tangent_eq t := (Q.split_restriction.1.choose_spec.1 t).symm
  adjoint_eq := by
    letI := Q.leviPair.adjoint
    have e : Q.splitLeviPair.adjoint =
        TauCeti.Comodule.Corestrict Q.cartanRestriction.toCoalgHom := Q.split_restriction.2
    rw [e]
    rfl

open private determinantCoefficient_groupLike from SharedGK.CharacterTwists.DeterminantData

theorem determinant_nonzero (k : B →ₐ[ℂ] ℂ) : k Q.determinantCharacter ≠ 0 := by
  have hu : IsUnit Q.determinantCharacter :=
    (determinantCoefficient_groupLike Q.radicalCoaction).isUnit
  exact (hu.map k).ne_zero

variable {Q : C.BlockInductionCoordinates d B D} {Z : Representations.{0} Q.leviPair}
  {W : Representations.{0} Q.parabolicPair} {M : Representations.{0} Q.ambientPair}
  (e : Z.V ≃ₗ[ℂ] W.V)
  (he : ∀ X v, W.action X (e v) =
    e (Z.action (Q.projection X) v + LinearMap.trace ℂ Q.radical (Q.radicalAction X) • v))
  (hc : W.coact.comp e.toLinearMap =
    (TensorProduct.map e.toLinearMap ((LinearMap.mul ℂ B).flip Q.determinantCharacter)).comp Z.coact)

include hc in
private theorem inflation_at (k : B →ₐ[ℂ] ℂ) (z : Z.V) :
    atPoint k W.coaction (e z) = k Q.determinantCharacter • e (atPoint k Z.coaction z) := by
  change LinearMap.tensorComponent k.toLinearMap ((W.coact.comp e.toLinearMap) z) =
    k Q.determinantCharacter • e (LinearMap.tensorComponent k.toLinearMap (Z.coact z))
  rw [hc,LinearMap.comp_apply]
  generalize Z.coact z = t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,map_zero,smul_zero]
  | add u v hu hv => simp only [map_add,hu,hv,smul_add]
  | tmul u b =>
    rw [TensorProduct.map_tmul,LinearMap.tensorComponent_tmul,LinearMap.tensorComponent_tmul,
      LinearEquiv.coe_coe]
    change k (b * Q.determinantCharacter) • e u = k Q.determinantCharacter • e (k b • u)
    rw [map_mul,map_smul,smul_smul,mul_comm]

variable (f : M.V →ₗ[ℂ] W.V)
  (hf : IntertwinesRestriction Q.parabolic.incl LinearMap.id M W f)

include he hc hf in
theorem normalized_image :
    ∃ T : Z.StableSubmodule, LinearMap.range T.inclusion = LinearMap.range (e.symm.toLinearMap.comp f) := by
  let N := LinearMap.range (e.symm.toLinearMap.comp f)
  have hn (z : Z.V) : z ∈ N ↔ e z ∈ LinearMap.range f := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,(e.apply_symm_apply (f x)).symm⟩
    rintro ⟨x,hx⟩
    exact ⟨x,by change e.symm (f x) = z; rw [hx,e.symm_apply_apply]⟩
  have hp (k : B →ₐ[ℂ] ℂ) (v : Z.V) (hv : v ∈ N) : atPoint k Z.coaction v ∈ N := by
    obtain ⟨x,hx⟩ := (hn v).mp hv
    have hr := atPoint_natural k (c := M.coaction) (d := W.coaction) f hf.2.symm x
    rw [hx,inflation_at e hc] at hr
    apply (hn _).mpr
    exact ⟨(k Q.determinantCharacter)⁻¹ • atPoint k M.coaction x,
      by rw [map_smul,← hr,inv_smul_smul₀ (Q.determinant_nonzero k)]⟩
  have hl (X : Q.levi) (v : Z.V) (hv : v ∈ N) : Z.action X v ∈ N := by
    let Y := LieSubalgebra.inclusion Q.levi_le X
    obtain ⟨x,hx⟩ := (hn v).mp hv
    have hx' := hf.1 Y x
    rw [hx,he,show Q.projection Y = X from Q.projection_levi X] at hx'
    apply (hn _).mpr
    refine ⟨M.action (Q.parabolic.incl Y) x - LinearMap.trace ℂ Q.radical (Q.radicalAction Y) • x,?_⟩
    rw [map_sub,map_smul,hx',hx,map_add,map_smul,add_sub_cancel_right]
  let T : Z.StableSubmodule :=
    ⟨subcomoduleOfAlgebraicPoints Q.leviPairPresentation.separates Z.coaction N hp,hl⟩
  exact ⟨T,N.range_subtype⟩

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
