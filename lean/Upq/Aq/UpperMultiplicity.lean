import AlgebraicFPP.InductionStageAdmissible
import ClassicalFPP.CompactFiniteMultiplicityCuts
import ClassicalFPP.RelativeInflationActions
import ClassicalFPP.CorestrictionTensor
import Upq.Aq.LeviReductive
import Upq.Aq.CompactTangent
import Upq.Aq.CompactMultiplicity
import Upq.Aq.Minimum

/-! # Inclusion of a compact factor of the Levi subgroup -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

namespace Multiplicities
variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {L : GKCoordinates B g} [L.Presentation] {V : Representations.{0} L}
  {X : Representations.{0} G.pair}
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀

/-- Restriction to the middle factor embeds each space of compact homomorphisms
in a finite-dimensional space for the original representation. -/
theorem of_restriction (hc : X.IsHarishChandra) (b : V.V ≃ₗ[ℂ] X.V) (i : B →ₐc[ℂ] (𝒜))
    (he : ∀ D v, b (V.action (L.inclusion (coordinateTangentMap i D)) v) =
      X.action (G.pair.inclusion D) (b v)) : V.CompactAdmissible := by
  let := finiteTangent G.pair
  let := V.coaction
  let := X.coaction
  let := corestrictRationalComodule i.toCoalgHom V.coaction
  let q : Hom ℂ (𝒜) V.V X.V := ⟨b.toLinearMap,by
    apply colinear_of_lieIntertwining_of_connected G.algebraic.separates
      (CompactProduct.connectedPair G)
    intro D v
    have h := corestrict_coactComponent i.toCoalgHom V.coaction (tangentFunctional (𝒜) D) v
    rw [← coordinateTangentMap_functional i D] at h
    have h' := he D v
    rw [V.differential,X.differential] at h'
    exact (congrArg b h).trans h'⟩
  intro T _ _ _ c
  let := c
  let c' := corestrictRationalComodule i.toCoalgHom c
  let := X.finite_compactHom hc T c'
  let : IsNoetherian ℂ (Hom ℂ (𝒜) T X.V) := comoduleHom_isNoetherian_of_finite
  let F : Hom ℂ B T V.V →ₗ[ℂ] Hom ℂ (𝒜) T V.V :=
    ⟨⟨corestrictHom i.toCoalgHom,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  exact Module.Finite.of_injective ((postcompose q).comp F)
    ((postcompose_injective q b.injective).comp fun _ _ h ↦ Hom.ext fun t ↦ DFunLike.congr_fun h t)

end Multiplicities

/-! ## The middle compact factor of the inducing module -/

namespace Relative.ProductCoordinates
variable {p' q' : ℕ} {H : UnitaryPair p' q'} {e : ℤ} {hn : 0 < p+q} {ha : 0 < m+n}
  {P : Parabolic H (frame p q m n e hn ha)} {X : Representations.{0} G.pair}
  {Z : Representations.{0} P.pair} (C : ProductCoordinates X Z)
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀


abbrev inner := ColumnEmbedding.embedding C.s P.realized G

abbrev inc (D : AlgebraicGroupLieAlgebra ℂ (𝒜)) : P.levi :=
  P.pair.inclusion (coordinateTangentMap C.inner D)

theorem entries (D : AlgebraicGroupLieAlgebra ℂ (𝒜)) (i j) :
    H.coords.lie (C.inc D).val i j =
      tangentFunctional (𝒜) D (GroupMatrix.insert C.s.idx G.coords.compactCoordinateMatrix i j) := by
  rw [P.tangent_inclusion]
  change H.coords.lie (P.realized.ambient.inclusion (coordinateTangentMap C.inner D)) i j = _
  rw [P.realized.ambient_entries,coordinateTangentMap_functional]
  exact congrArg (tangentFunctional (𝒜) D) (ColumnEmbedding.restrict_entry C.s P.realized G i j)

theorem inner_matrix (D : AlgebraicGroupLieAlgebra ℂ (𝒜)) :
    (H.coords.lie (C.inc D).val).submatrix C.s.idx C.s.idx =
      G.coords.lie (G.pair.inclusion D) := by
  ext i j
  rw [Matrix.submatrix_apply,C.entries,GroupMatrix.inside,MatrixPair.tangent]

theorem inner_trace (D : AlgebraicGroupLieAlgebra ℂ (𝒜)) :
    P.layout.traces (H.coords.lie (C.inc D).val) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ Set.range C.s.idx
  · obtain ⟨i,rfl⟩ := hj
    rw [(C.middle_weight i).1, Int.cast_zero, zero_mul]
  rw [C.entries,GroupMatrix.outside _ _ _ _ hj,if_pos rfl]
  change _ * Coalgebra.counit (R := ℂ) (D.val 1) = _
  rw [D.val.map_one_eq_zero,map_zero,mul_zero]

include C in
theorem compact_admissible (hc : X.IsHarishChandra) : Z.CompactAdmissible := by
  apply Multiplicities.of_restriction hc C.f.symm C.inner
  intro D v
  obtain ⟨x,rfl⟩ := C.f.surjective v
  change C.f.symm (Z.action (C.inc D) (C.f x)) = _
  rw [C.action,C.inner_trace,C.inner_matrix,G.coords.lie.symm_apply_apply,
    zero_smul,add_zero,C.f.symm_apply_apply,C.f.symm_apply_apply]

include C in
theorem compact_finite (hc : X.IsHarishChandra) : FiniteTypeMultiplicities Z.coaction :=
  fun m c _ ↦ C.compact_admissible hc (Fin m → ℂ) c

end Relative.ProductCoordinates

/-! ## Admissibility for the enlarged group, in arbitrary degree -/

namespace Relative.ProductCoordinates
variable {H : UnitaryPair (p+2*m) q} {e : ℤ} {hn : 0 < p+q} {hm : 0 < m+0}
  {P : Parabolic H (frame p q m 0 e hn hm)} {X : Representations.{0} G.pair}
  {Z : Representations.{0} P.pair} (C : ProductCoordinates X Z)

include C in
set_option maxHeartbeats 800000 in
theorem admissible (hc : X.IsHarishChandra)
    {Y : Representations.{0} H.pair} (j : ℕ) (a : Y ≅ (P.N.rightInductionFunctor H.algebraic.preservesBracket j).obj Z) :
    FiniteTypeMultiplicities Y.coaction := by
  let U := P.N.normalizedInflationFunctor.obj Z
  have hU : U.CompactAdmissible := by
    intro V _ _ _ c
    let := c
    let M (γ : TauCeti.Comodule ℂ P.B Z.V) := letI := γ; Module.Finite ℂ (Hom ℂ P.B V Z.V)
    exact Eq.mpr (congrArg M (P.N.normalizedInflationFunctor_coaction Z))
      (finite_hom_twist_of_finiteMultiplicity P.leviPresentation.separates
        P.N.determinant.value Z.coaction c (C.compact_admissible hc))
  change Y ≅ P.N.stage.induced j U at a
  have hY : Y.CompactAdmissible :=
    (P.negativeGrading.induced_admissible U (floorWeight p q m e) C.inducing_weight hU j).of_injective
      a.hom (Representations.injective_of_mono a.hom)
  exact fun r c _ ↦ hY (Fin r → ℂ) c

end Relative.ProductCoordinates

end Upq.Aq

end
