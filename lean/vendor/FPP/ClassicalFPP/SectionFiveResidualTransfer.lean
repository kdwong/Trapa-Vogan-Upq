import AlgebraicFPP.HCBottomLayerApplications
import AlgebraicFPP.Symplectic.Form
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionThreeLeviProductTransfer
import ClassicalFPP.SectionFiveQuaternionicCompactRealPair
import ClassicalFPP.SectionFiveQuaternionicCompactness
import ClassicalFPP.SectionFourCharacterTwistTypes

/-! Passage from the selected residual constituent to the ambient module. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra ClassicalFPP.SectionThree ClassicalFPP.SectionFour ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {R : GKCoordinates (ℂ ⊗[ℝ] A) l} [R.Presentation]

/-- A compact group of real points separating the complex coordinate algebra. -/
inductive CompactRealization (γ : PairConjugation R) : Prop where
  | mk {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      (ε : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
      (sep : SeparatingPointFamily fun k ↦ (ε k).ofConv)
      (cont : ∀ a, Continuous fun k ↦ (ε k).ofConv a)
      (real : ∀ k, γ.coordinate.point (ε k) = ε k)

section Quaternionic
open CategoryTheory AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj

private local instance (p q : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (p q : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  isKilling_complexification

abbrev quaternionicRealStructure (p q : ℕ) :=
  (originalQuaternionicSymplecticCartanPair p q).pairCoordinatesConjugation
    (originalQuaternionicSymplecticCartanPair_real p q)

local notation "B[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "K[" r "]" => Langlands.AlgebraicGeometry.points ℝ (Spec (CommRingCat.of B[r])) ℝ

private local instance (r : ℕ) : TopologicalSpace K[r] :=
  realPointsTopology (Spec (CommRingCat.of B[r]))
private local instance (r : ℕ) : IsTopologicalGroup K[r] :=
  realPoints_isTopologicalGroup (G := Spec (CommRingCat.of B[r]))
private local instance (r : ℕ) : T2Space K[r] :=
  realPoints_t2Space (Spec (CommRingCat.of B[r]))
private local instance (r : ℕ) : CompactSpace K[r] :=
  compactSpace_quaternionicCompactRealPoints r

theorem quaternionicCompactRealization (p q : ℕ) :
    CompactRealization (quaternionicRealStructure p q) := by
  let _ : MeasurableSpace (K[p] × K[q]) := borel _
  let _ : BorelSpace (K[p] × K[q]) := ⟨rfl⟩
  obtain ⟨hs, hr⟩ := quaternionicCompactPair_real_points p q
  exact .mk (productPointHom B[p] B[q] (CompactRealPoints.pointHom B[p])
    (CompactRealPoints.pointHom B[q])) hs
    (continuous_productPointHom B[p] B[q] _ _ (CompactRealPoints.continuous_evaluation B[p])
      (CompactRealPoints.continuous_evaluation B[q])) hr

end Quaternionic

def ResidualSigns (γ : PairConjugation R) (J : Representations.{0} R) (δ τ : CompactType A) : Prop :=
  ∃ F : J.InvariantHermitianForm γ, ∃ u : δ.isotypic J.coaction, ∃ v : τ.isotypic J.coaction,
    (F.toForm u u).re * (F.toForm v v).re < 0

variable {A₀ g V : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g} [ρP : P.pairCoordinates.Presentation]

/-- The two identifications of the selected residual factor. If there is
no exterior block, the residual module is the given module in the original
coordinates. Otherwise it occurs in the selected Levi product with the
same exterior type on both compact spaces. No signature is assumed. -/
inductive ResidualPosition (D : CompactWeightData P) (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (η Δ : Module.Dual ℂ D.h) (h23 : ABPTV.Theorem23Statement P)
    (γ : PairConjugation R) (J : Representations.{0} R) (δ τ : CompactType A) : Prop where
  | whole (e : J.V ≃ₗ[ℂ] X.obj.V)
      (invariant : ∀ H : ABPTV.InvariantHermitianForm ρP X, ∃ G : J.InvariantHermitianForm γ,
        ∀ x y, G.toForm x y = H.toForm (e x) (e y))
      (base : ∀ x ∈ δ.isotypic J.coaction, e x ∈ μ.isotypic (ABPTV.inCoordinates ρP X).coaction)
      (shifted : ∀ θ, D.IsHighestWeight θ (η + Δ) →
        ∀ x ∈ τ.isotypic J.coaction, e x ∈ θ.isotypic (ABPTV.inCoordinates ρP X).coaction)
  | product {B A₂ l₂ : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A₂] [HopfAlgebra ℝ A₂]
      [LieRing l₂] [LieAlgebra ℂ l₂] {R₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) l₂} [R₂.Presentation]
      {γ₂ : PairConjugation R₂} {W : Representations.{0} R₂}
      {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q}
      (I : ABPTV.BottomLayerInput C X) (hμ : I.lowestType = μ) (hη : I.weight = η)
      (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
        γ γ₂ (I.selectedLevi h23).inducing J W)
      (real : CompactRealization γ₂) (irr : W.IsIrreducible)
      (σ : CompactType A₂) (occ : σ.Occurs W.coaction)
      (U T : CompactType (A ⊗[ℝ] A₂))
      (hU : IsRationalProductCompactType δ σ U) (hT : IsRationalProductCompactType τ σ T)
      (base : (productLeviCompactType L.coordinates U).isotypic (I.selectedLevi h23).inducing.coaction ≤
        (I.selectedLevi h23).lowestType.isotypic (I.selectedLevi h23).inducing.coaction)
      (shifted : C.IsLeviHighestWeight (productLeviCompactType L.coordinates T)
        ((I.selectedLevi h23).lowestWeight + Δ))

/-- The common real scalar cancels in the sign of the product. -/
theorem ResidualPosition.indefinite {D : CompactWeightData P} {X : HC.{0} ρP.pair}
    {μ : CompactType A₀} {η Δ : Module.Dual ℂ D.h} {h23 : ABPTV.Theorem23Statement P}
    {γ : PairConjugation R} {J : Representations.{0} R} {δ τ : CompactType A}
    (pos : ResidualPosition D X μ η Δ h23 γ J δ τ)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ) (hJ : J.IsIrreducible)
    (hadm : HasFiniteMultiplicities J.coaction) (pts : CompactRealization γ)
    (hsigns : ResidualSigns γ J δ τ)
    (hdom : ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q), C.compactDominant (η + Δ))
    (hneighbor : ∃ θ, D.IsHighestWeight θ (η + Δ) ∧ D.IsNeighbor μ θ) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨θ, hw, hn⟩ := hneighbor
  obtain ⟨F, u, v, huv⟩ := hsigns
  have hF : F.toForm ≠ 0 := by intro he; simp [he] at huv
  have hscale (c : ℝ) (hc : c ≠ 0) :
      ((c : ℂ) * F.toForm u u).re * ((c : ℂ) * F.toForm v v).re < 0 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_mul_mul_comm c _ c]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hc) huv
  obtain ⟨ε, hs, hc, hr⟩ := pts
  cases pos with
  | whole e pull base shifted =>
    obtain ⟨G, he⟩ := pull H
    have hG : G.toForm ≠ 0 := by
      intro hz
      let _ := hJ.1
      obtain ⟨z, hz'⟩ := exists_ne (0 : J.V)
      apply hz'
      apply e.injective
      rw [map_zero]
      apply hH.1
      intro y
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [← he, hz, LinearMap.zero_apply, LinearMap.zero_apply]
    obtain ⟨r, hr', h⟩ := Representations.InvariantHermitianForm.pair_exists_nonzero_real_scalar
      ε hs hr F G hc hJ hadm hF hG
    have hp : (H.toForm (e u) (e u)).re * (H.toForm (e v) (e v)).re < 0 := by
      rw [← he, ← he, h]
      exact hscale r hr'
    have hu := ABPTV.isotypic_le_firstLevel ρP X D hlow (Or.inl rfl) (base _ u.property)
    have hv := ABPTV.isotypic_le_firstLevel ρP X D hlow (Or.inr hn) (shifted θ hw _ v.property)
    rcases mul_neg_iff.mp hp with ⟨hp, hm⟩ | ⟨hm, hp⟩
    · exact ⟨_, hu, _, hv, hp, hm⟩
    · exact ⟨_, hv, _, hu, hp, hm⟩
  | product I hμ hη L real irr σ occ U T hU hT base shifted =>
    obtain ⟨b, hb⟩ := (I.selectedLevi_hermiticity h23).mp ⟨H, hH⟩
    have hb' : b.toForm ≠ 0 := by
      intro h
      let _ := (I.selectedLevi h23).irreducible.1
      obtain ⟨z, hz⟩ := exists_ne (0 : (I.selectedLevi h23).inducing.V)
      exact hz (hb.1 z (fun y ↦ by rw [h, LinearMap.zero_apply, LinearMap.zero_apply]))
    obtain ⟨ε₂, hs₂, hc₂, hr₂⟩ := real
    obtain ⟨w, _, r, hr', he, ht⟩ := L.spectator_slice b hb' hJ hadm irr
      ε hs hc hr ε₂ hs₂ hc₂ hr₂ F hF σ occ
    let u' := L.tensorMap (u.val ⊗ₜ[ℂ] w)
    let v' := L.tensorMap (v.val ⊗ₜ[ℂ] w)
    have hu := base (ht δ U hU _ u.property)
    have hv := ht τ T hT _ v.property
    have hp : (b.toForm u' u').re * (b.toForm v' v').re < 0 := by
      unfold u' v'
      rw [he, he]
      exact hscale r hr'
    have hv' : v' ≠ 0 := by intro hz; simp [hz] at hp
    subst μ η
    exact I.first_level_indefinite h23 H hH b hb (productLeviCompactType L.coordinates T)
      θ Δ (leviType_occurs_of_mem_isotypic _ _ hv hv') shifted (hdom _) hw hn
      ⟨u', hu⟩ ⟨v', hv⟩ hp

end ClassicalFPP.SectionFive
