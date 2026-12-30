import AlgebraicFPP.CompactRealization
import AlgebraicFPP.Symplectic.Scalar
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.ProductSignature

/-! Normalization on an occurring compact type and transport back to
the original Hermitian form. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  {V : Type} [AddCommGroup V] [Module ℂ V]

variable {X : HC.{0} R.pair} (b : InvariantHermitianForm (P := P) R X)

/-- The subspace is kept fixed when the sign is changed. -/
theorem indefinite_neg (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (S : Submodule ℂ V) :
    IndefiniteOn (-H) S → IndefiniteOn H S := by
  rintro ⟨u,hu,v,hv,hp,hn⟩
  simp only [LinearMap.neg_apply,Complex.neg_re,neg_pos,neg_lt_zero] at hp hn
  exact ⟨v,hv,u,hu,hn,hp⟩

def oppositeForm : InvariantHermitianForm (P := P) R X := by
  refine ⟨-b.toForm,⟨fun v w ↦ ?_⟩,fun k v w ↦ ?_,fun Y v w ↦ ?_⟩
  · simp only [LinearMap.neg_apply,map_neg,b.property.1.eq]
  · exact congrArg Neg.neg (b.property.2.1 k v w)
  · simp only [LinearMap.neg_apply,← neg_add,b.property.2.2 Y v w,neg_zero]

theorem opposite_nondegenerate (hb : b.Nondegenerate) : (oppositeForm b).Nondegenerate := by
  constructor
  · intro v h
    exact hb.1 v fun w ↦ neg_eq_zero.mp (show -b.toForm v w = 0 from h w)
  · intro w h
    exact hb.2 w fun v ↦ neg_eq_zero.mp (show -b.toForm v w = 0 from h v)

theorem normalized (K : CompactRealization A₀) (hb : b.Nondegenerate)
    (δ : CompactType A₀) (hδ : δ.Occurs (inCoordinates (P := P.pairCoordinates) R X).coaction) :
    ∃ c : InvariantHermitianForm (P := P) R X, c.Nondegenerate ∧ (c.toForm = b.toForm ∨ c.toForm = -b.toForm) ∧
      ∃ v ∈ δ.isotypic (inCoordinates (P := P.pairCoordinates) R X).coaction, 0 < (c.toForm v v).re := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  let ε := (complexPointHom A₀).comp K.point
  have hnd := b.isotypic_nondegenerate ε K.separating (fun k ↦ (K.point k).ofConv)
    (fun _ ↦ rfl) K.regular hb δ
  have ht := δ.isotypic_nontrivial_of_occurs _ hδ
  obtain ⟨v,hv,hv₀⟩ := exists_nonisotropic_in_submodule b.toForm (δ.isotypic (inCoordinates (P := P.pairCoordinates) R X).coaction)
    (Submodule.nontrivial_iff_ne_bot.mp ht) hnd
  have him : (b.toForm v v).im = 0 := Complex.conj_eq_iff_im.mp (b.property.1.eq v v)
  have hre : (b.toForm v v).re ≠ 0 := fun h ↦ hv₀ (Complex.ext h him)
  rcases lt_or_gt_of_ne hre with hn|hp
  · refine ⟨oppositeForm b,opposite_nondegenerate b hb,Or.inr rfl,v,hv,?_⟩
    exact neg_pos.mpr hn
  exact ⟨b,hb,Or.inl rfl,v,hv,hp⟩

end ClassicalFPP.ABPTV
