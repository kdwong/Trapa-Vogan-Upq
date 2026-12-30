import AlgebraicFPP.HCForms
import AlgebraicFPP.Coordinates
import SharedGK.LowestTypes.AlgebraicActions
import ClassicalFPP.RationalPoints
import ClassicalFPP.FirstLevel

/-! Definition 2.1 on ABPTV's Harish–Chandra category. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation)
  (D : CompactWeightData P) (X : HC.{u} R.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "Y" => X.obj.toJointRepresentation

/-- The prescribed compact representation on the negative eigenspace of θ. -/
abbrev isotropyRepresentation :=
  letI := P.adjoint
  R.action D.noncompact.instComodule

/-- Occurrence in the tensor product with the isotropy representation. -/
def Neighbor (τ σ : CompactType A₀) : Prop :=
  ∃ f : (R.action σ.action).IntertwiningMap
    ((R.action τ.action).tprod (isotropyRepresentation R D)), f.toLinearMap ≠ 0

theorem neighbor_iff (τ σ : CompactType A₀) :
    Neighbor R D τ σ ↔ D.IsNeighbor τ σ := by
  let _ := P.adjoint
  let _ := τ.action
  let _ := σ.action
  let _ := D.noncompact.instComodule
  let c := TauCeti.Comodule.tensor ℂ A (Fin τ.dim → ℂ) D.noncompact
  have he : R.action c = (R.action τ.action).tprod (isotropyRepresentation R D) := by
    apply MonoidHom.ext
    intro k
    apply TensorProduct.ext'
    intro v w
    change R.action c k (v ⊗ₜ[ℂ] w) =
      R.action τ.action k v ⊗ₜ[ℂ] R.action D.noncompact.instComodule k w
    rw [R.action_apply, R.action_apply, R.action_apply]
    exact RationalComodule.atPoint_tensor (R.point k) τ.action D.noncompact.instComodule v w
  unfold Neighbor
  rw [← he]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨(R.homEquiv σ.action c).symm f, hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨R.homEquiv σ.action c f, hf⟩

/-- The sum of the full isotypic spaces of all lowest types and their neighbors. -/
def firstLevel : Submodule ℂ X.obj.V :=
  ⨆ σ : CompactType A₀, ⨆ (_ : ∃ τ, D.IsLowestJoint R Y τ ∧
    (σ = τ ∨ Neighbor R D τ σ)), isotypic (R.action σ.action) X.obj.compactAction

section Constituents
variable (R' : P.pairCoordinates.Presentation) (Z : HC.{u} R'.pair) (W : CompactWeightData P)

/-- Every full isotypic component in Definition 2.1 is contained in
the first noncompact level. -/
theorem isotypic_le_firstLevel {τ σ : CompactType A₀}
    (hτ : W.IsLowest (inCoordinates (P := P.pairCoordinates) R' Z).coaction τ)
    (hσ : σ = τ ∨ W.IsNeighbor τ σ) :
    σ.isotypic (inCoordinates (P := P.pairCoordinates) R' Z).coaction ≤ firstLevel R' W Z := by
  have ht : W.IsLowestJoint R' Z.obj.toJointRepresentation τ :=
    (W.lowest_joint_iff (R := R') (inCoordinates (P := P.pairCoordinates) R' Z) τ).mpr hτ
  have hs : σ = τ ∨ Neighbor R' W τ σ := hσ.imp_right (neighbor_iff R' W τ σ).mpr
  rw [← inCoordinates_isotypic (S := P.pairCoordinates) R' Z σ]
  exact le_iSup_of_le σ (le_iSup_of_le ⟨τ,ht,hs⟩ le_rfl)

/-- A positive vector in a lowest type and a negative vector in a
neighboring type give indefiniteness of the original form on the first level. -/
theorem indefinite_firstLevel (H : Z.obj.V →ₗ⋆[ℂ] Z.obj.V →ₗ[ℂ] ℂ)
    {τ σ : CompactType A₀}
    (hτ : W.IsLowest (inCoordinates (P := P.pairCoordinates) R' Z).coaction τ)
    (hσ : W.IsNeighbor τ σ)
    (hp : ∃ v ∈ τ.isotypic (inCoordinates (P := P.pairCoordinates) R' Z).coaction,
      0 < (H v v).re)
    (hn : ∃ w ∈ σ.isotypic (inCoordinates (P := P.pairCoordinates) R' Z).coaction,
      (H w w).re < 0) :
    IndefiniteOn H (firstLevel R' W Z) := by
  obtain ⟨v,hv,hv'⟩ := hp
  obtain ⟨w,hw,hw'⟩ := hn
  exact ⟨v,isotypic_le_firstLevel R' Z W hτ (Or.inl rfl) hv,
    w,isotypic_le_firstLevel R' Z W hτ (Or.inr hσ) hw,hv',hw'⟩

end Constituents
end ClassicalFPP.ABPTV
