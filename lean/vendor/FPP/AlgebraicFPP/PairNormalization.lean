import AlgebraicFPP.JointNormalization
import ClassicalFPP.SectionFourReductiveHermitianFactors

/-! Normalization on an occurring compact type for an algebraic pair.
The compact group may be disconnected. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [P.Presentation]
  {γ : PairConjugation P} {X : Representations.{0} P}

def negatePairForm (G : X.InvariantHermitianForm γ) : X.InvariantHermitianForm γ where
  toForm := -G.toForm
  hermitian := ⟨fun v w ↦ by simp only [LinearMap.neg_apply,map_neg,G.hermitian.eq]⟩
  lieInvariant x v w := congrArg Neg.neg (G.lieInvariant x v w)
  compactInvariant p v w := congrArg Neg.neg (G.compactInvariant p v w)

theorem normalized_pair (K : CompactRealization A)
    (hreal : ∀ k, γ.coordinate.point (K.complexPoints k) = K.complexPoints k)
    (G : X.InvariantHermitianForm γ) (hG : G.toForm.Nondegenerate)
    (δ : CompactType A) (hδ : δ.Occurs X.coaction) :
    ∃ B : X.InvariantHermitianForm γ, B.toForm.Nondegenerate ∧
      (B.toForm = G.toForm ∨ B.toForm = -G.toForm) ∧
      ∃ u ∈ δ.isotypic X.coaction, 0 < (B.toForm u u).re := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  have hn := G.pair_isotypic_nondegenerate K.complexPoints K.separating hreal K.regular hG δ
  have ht := δ.isotypic_nontrivial_of_occurs _ hδ
  obtain ⟨v,hv,hv₀⟩ := exists_nonisotropic_in_submodule G.toForm (δ.isotypic X.coaction)
    (Submodule.nontrivial_iff_ne_bot.mp ht) hn
  have him : (G.toForm v v).im = 0 := Complex.conj_eq_iff_im.mp (G.hermitian.eq v v)
  have hre : (G.toForm v v).re ≠ 0 := fun h ↦ hv₀ (Complex.ext h him)
  rcases lt_or_gt_of_ne hre with hn|hp
  · refine ⟨negatePairForm G,?_,Or.inr rfl,v,hv,neg_pos.mpr hn⟩
    constructor
    · intro y h
      exact hG.1 y fun z ↦ neg_eq_zero.mp (show -G.toForm y z = 0 from h z)
    · intro z h
      exact hG.2 z fun y ↦ neg_eq_zero.mp (show -G.toForm y z = 0 from h y)
  exact ⟨G,hG,Or.inl rfl,v,hv,hp⟩

end ClassicalFPP.ABPTV
