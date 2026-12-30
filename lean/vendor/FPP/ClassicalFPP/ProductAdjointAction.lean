import ClassicalFPP.ProductCartanPairComparison
import ClassicalFPP.ParabolicEnvelopingAction

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

section Coactions

variable {C D g h : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing D] [HopfAlgebra ℂ D] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]

private theorem preserves_bracket_of_hom (d : TauCeti.Comodule ℂ C g)
    (hd : letI := d; letI := tensor ℂ C g g
      ∃ F : Hom ℂ C (g ⊗[ℂ] g) g,
        F.toLinearMap = TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap) :
    EnvelopingCoaction.PreservesBracket d := by
  let _ := d
  let _ := tensor ℂ C g g
  obtain ⟨F, hF⟩ := hd
  intro x y
  have he := F.map_coact_apply (x ⊗ₜ[ℂ] y)
  change F.toLinearMap.rTensor C ((tensor ℂ C g g).coact (x ⊗ₜ[ℂ] y)) =
    d.coact (F.toLinearMap (x ⊗ₜ[ℂ] y)) at he
  rw [hF, tensor_coact, tensorCoact_tmul] at he
  exact he.symm

private theorem bracket_hom (d : TauCeti.Comodule ℂ C g)
    (hd : EnvelopingCoaction.PreservesBracket d) :
    letI := d; letI := tensor ℂ C g g
    ∃ F : Hom ℂ C (g ⊗[ℂ] g) g,
      F.toLinearMap = TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap := by
  let _ := d
  let _ := tensor ℂ C g g
  refine ⟨⟨TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap, ?_⟩, rfl⟩
  apply TensorProduct.ext'
  intro x y
  change (TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap).rTensor C
    ((tensor ℂ C g g).coact (x ⊗ₜ[ℂ] y)) = d.coact ⁅x, y⁆
  rw [tensor_coact, tensorCoact_tmul, hd x y]

theorem corestrict_preserves_bracket (d : TauCeti.Comodule ℂ C g)
    (hd : EnvelopingCoaction.PreservesBracket d) (f : C →ₐc[ℂ] D) :
    EnvelopingCoaction.PreservesBracket (letI := d; Corestrict (M := g) f.toCoalgHom) := by
  let _ := d
  let b := TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap
  let r := f.toAlgHom.toLinearMap
  have hs : (r.lTensor g).comp (b.rTensor C) =
      (b.rTensor D).comp (r.lTensor (g ⊗[ℂ] g)) := by
    apply TensorProduct.ext'
    intro v a
    rfl
  intro x y
  have ht := LinearMap.congr_fun (lTensor_comp_tensorCombine (M := g) (N := g) f.toAlgHom)
    (d.coact x ⊗ₜ[ℂ] d.coact y)
  change r.lTensor (g ⊗[ℂ] g) (tensorCombine (d.coact x ⊗ₜ[ℂ] d.coact y)) =
    tensorCombine (TensorProduct.map (r.lTensor g) (r.lTensor g)
      (d.coact x ⊗ₜ[ℂ] d.coact y)) at ht
  change r.lTensor g (d.coact ⁅x, y⁆) =
    b.rTensor D (tensorCombine (r.lTensor g (d.coact x) ⊗ₜ[ℂ] r.lTensor g (d.coact y)))
  rw [hd x y, ← LinearMap.comp_apply, hs, LinearMap.comp_apply, ht,
    TensorProduct.map_tmul]

private theorem product_bracket_hom (d : TauCeti.Comodule ℂ C g)
    (e : TauCeti.Comodule ℂ C h)
    (hd : EnvelopingCoaction.PreservesBracket d)
    (he : EnvelopingCoaction.PreservesBracket e) :
    letI := product d e; letI := tensor ℂ C (g × h) (g × h)
    ∃ F : Hom ℂ C ((g × h) ⊗[ℂ] (g × h)) (g × h),
      F.toLinearMap = TensorProduct.lift (LieAlgebra.ad ℂ (g × h)).toLinearMap := by
  let _ := d
  let _ := e
  let _ := product d e
  let _ := tensor ℂ C g g
  let _ := tensor ℂ C h h
  let _ := tensor ℂ C (g × h) (g × h)
  obtain ⟨F, hF⟩ := bracket_hom d hd
  obtain ⟨G, hG⟩ := bracket_hom e he
  let p := productFst d e
  let q := productSnd d e
  refine ⟨productLift d e (F.comp (Hom.tensorMap p p)) (G.comp (Hom.tensorMap q q)), ?_⟩
  apply TensorProduct.ext'
  intro x y
  change (F.toLinearMap (x.1 ⊗ₜ[ℂ] y.1), G.toLinearMap (x.2 ⊗ₜ[ℂ] y.2)) = ⁅x, y⁆
  rw [hF, hG]
  rfl

private theorem corestrict_differential (P : GKCoordinates C g)
    (hP : letI := P.adjoint
      ∀ (T : AlgebraicGroupLieAlgebra ℂ C) (x : g),
        coactComponent (tangentFunctional C T) x = ⁅P.inclusion T, x⁆)
    (f : C →ₐc[ℂ] D) :
    letI := P.adjoint; letI := Corestrict (M := g) f.toCoalgHom
    ∀ (T : AlgebraicGroupLieAlgebra ℂ D) (x : g),
      coactComponent (tangentFunctional D T) x = ⁅P.inclusion (coordinateTangentMap f T), x⁆ := by
  let _ := P.adjoint
  let _ := Corestrict (M := g) f.toCoalgHom
  intro T x
  rw [coactComponent_apply]
  change LinearMap.tensorComponent (tangentFunctional D T)
    (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (P.adjoint.coact x)) = _
  rw [LinearMap.tensorComponent_map]
  change LinearMap.tensorComponent ((tangentFunctional D T).comp f.toCoalgHom.toLinearMap)
    (P.adjoint.coact x) = _
  rw [← coordinateTangentMap_functional f T]
  exact hP (coordinateTangentMap f T) x

private theorem product_differential (d : TauCeti.Comodule ℂ C g)
    (e : TauCeti.Comodule ℂ C h)
    (i : AlgebraicGroupLieAlgebra ℂ C →ₗ⁅ℂ⁆ g)
    (j : AlgebraicGroupLieAlgebra ℂ C →ₗ⁅ℂ⁆ h)
    (hd : letI := d; ∀ (T : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C T) x = ⁅i T, x⁆)
    (he : letI := e; ∀ (T : AlgebraicGroupLieAlgebra ℂ C) (x : h),
      coactComponent (tangentFunctional C T) x = ⁅j T, x⁆) :
    letI := product d e
    ∀ (T : AlgebraicGroupLieAlgebra ℂ C) (x : g × h),
      coactComponent (tangentFunctional C T) x = ⁅i.prod j T, x⁆ := by
  let _ := d
  let _ := e
  let _ := product d e
  intro T x
  apply Prod.ext
  · exact (differential_natural T (productFst d e) x).symm.trans (hd T x.1)
  · exact (differential_natural T (productSnd d e) x).symm.trans (he T x.2)

private theorem transport_bracket_hom (d : TauCeti.Comodule ℂ C g)
    (hd : letI := d; letI := tensor ℂ C g g
      ∃ F : Hom ℂ C (g ⊗[ℂ] g) g,
        F.toLinearMap = TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap)
    (E : h ≃ₗ⁅ℂ⁆ g) :
    letI := transport d E.toLinearEquiv; letI := tensor ℂ C h h
    ∃ F : Hom ℂ C (h ⊗[ℂ] h) h,
      F.toLinearMap = TensorProduct.lift (LieAlgebra.ad ℂ h).toLinearMap := by
  let _ := d
  let _ := transport d E.toLinearEquiv
  exact bracket_hom _ (EnvelopingCoaction.preservesBracket_of_injective _ d
    (preserves_bracket_of_hom d hd) E.toLieHom E.injective
    (transportHom d E.toLinearEquiv).map_coact)

private theorem transport_differential (R : GKCoordinates C g)
    (hR : letI := R.adjoint
      ∀ (T : AlgebraicGroupLieAlgebra ℂ C) (x : g),
        coactComponent (tangentFunctional C T) x = ⁅R.inclusion T, x⁆)
    (E : h ≃ₗ⁅ℂ⁆ g) :
    letI := transport R.adjoint E.toLinearEquiv
    ∀ (T : AlgebraicGroupLieAlgebra ℂ C) (x : h),
      coactComponent (tangentFunctional C T) x = ⁅E.symm (R.inclusion T), x⁆ := by
  let _ := R.adjoint
  let _ := transport R.adjoint E.toLinearEquiv
  intro T x
  apply E.injective
  calc
    E (coactComponent (tangentFunctional C T) x) =
        coactComponent (tangentFunctional C T) (E x) :=
      (differential_natural T (transportHom R.adjoint E.toLinearEquiv) x).symm
    _ = ⁅R.inclusion T, E x⁆ := hR T (E x)
    _ = E ⁅E.symm (R.inclusion T), x⁆ := by rw [E.map_lie, E.apply_symm_apply]

end Coactions

universe u

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The adjoint coaction of a product algebraic pair preserves the
Lie bracket when the two factor coactions preserve it. -/
theorem productPairCoordinates_preservesBracket
    {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    (P : GKCoordinates (ℂ ⊗[ℝ] A) g) (Q : GKCoordinates (ℂ ⊗[ℝ] B) h)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint) :
    EnvelopingCoaction.PreservesBracket (productPairCoordinates P Q).adjoint := by
  refine preserves_bracket_of_hom (C := ℂ ⊗[ℝ] (A ⊗[ℝ] B))
    (productPairCoordinates P Q).adjoint ?_
  have hp := corestrict_preserves_bracket (C := ℂ ⊗[ℝ] A) (D := ℂ ⊗[ℝ] (A ⊗[ℝ] B))
    P.adjoint hP (productCoordinateInl A B)
  have hq := corestrict_preserves_bracket (C := ℂ ⊗[ℝ] B) (D := ℂ ⊗[ℝ] (A ⊗[ℝ] B))
    Q.adjoint hQ (productCoordinateInr A B)
  exact product_bracket_hom (C := ℂ ⊗[ℝ] (A ⊗[ℝ] B)) _ _ hp hq


variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  (P : CartanPair A₁ g) (Q : CartanPair A₂ h)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The adjoint action of the original product pair preserves the bracket. -/
theorem productPairCoordinates_adjoint_bracket :
    let R := productPairCoordinates P.pairCoordinates Q.pairCoordinates
    letI := R.adjoint
    letI := tensor ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      ((ℂ ⊗[ℝ] g) × (ℂ ⊗[ℝ] h)) ((ℂ ⊗[ℝ] g) × (ℂ ⊗[ℝ] h))
    ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (((ℂ ⊗[ℝ] g) × (ℂ ⊗[ℝ] h)) ⊗[ℂ] ((ℂ ⊗[ℝ] g) × (ℂ ⊗[ℝ] h)))
      ((ℂ ⊗[ℝ] g) × (ℂ ⊗[ℝ] h)),
      F.toLinearMap = TensorProduct.lift
        (LieAlgebra.ad ℂ ((ℂ ⊗[ℝ] g) × (ℂ ⊗[ℝ] h))).toLinearMap := by
  have hp := corestrict_preserves_bracket (C := ℂ ⊗[ℝ] A₁) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) P.adjoint
    (preserves_bracket_of_hom P.adjoint P.adjoint_bracket) (productCoordinateInl A₁ A₂)
  have hq := corestrict_preserves_bracket (C := ℂ ⊗[ℝ] A₂) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) Q.adjoint
    (preserves_bracket_of_hom Q.adjoint Q.adjoint_bracket) (productCoordinateInr A₁ A₂)
  exact product_bracket_hom (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) _ _ hp hq

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Differentiation of the product adjoint action gives the product Lie bracket. -/
theorem productPairCoordinates_adjoint_differential :
    let R := productPairCoordinates P.pairCoordinates Q.pairCoordinates
    letI := R.adjoint
    ∀ (T : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))
      (x : (ℂ ⊗[ℝ] g) × (ℂ ⊗[ℝ] h)),
      coactComponent (tangentFunctional (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) T) x = ⁅R.inclusion T, x⁆ := by
  have hp := corestrict_differential (C := ℂ ⊗[ℝ] A₁) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    P.pairCoordinates P.adjoint_differential
    (productCoordinateInl A₁ A₂)
  have hq := corestrict_differential (C := ℂ ⊗[ℝ] A₂) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    Q.pairCoordinates Q.adjoint_differential
    (productCoordinateInr A₁ A₂)
  exact product_differential (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) _ _ _ _ hp hq

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3000000 in
/-- Differentiation for a product of algebraic pairs, including pairs
whose Lie algebra is a reductive Levi. -/
theorem productPairCoordinates_differential_of_factors
    {A B G H : Type u} [CommRing A] [HopfAlgebra ℝ A]
    [CommRing B] [HopfAlgebra ℝ B] [LieRing G] [LieAlgebra ℂ G]
    [LieRing H] [LieAlgebra ℂ H]
    (R : GKCoordinates (ℂ ⊗[ℝ] A) G) (S : GKCoordinates (ℂ ⊗[ℝ] B) H)
    (hR : ∀ D x, LinearMap.tensorComponent (tangentFunctional _ D) (R.adjoint.coact x) =
      ⁅R.inclusion D, x⁆)
    (hS : ∀ D x, LinearMap.tensorComponent (tangentFunctional _ D) (S.adjoint.coact x) =
      ⁅S.inclusion D, x⁆)
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A ⊗[ℝ] B))) (x : G × H) :
    LinearMap.tensorComponent (tangentFunctional _ D) ((productPairCoordinates R S).adjoint.coact x) =
      ⁅(productPairCoordinates R S).inclusion D, x⁆ := by
  have h₁ := corestrict_differential (C := ℂ ⊗[ℝ] A) (D := ℂ ⊗[ℝ] (A ⊗[ℝ] B))
    R hR (productCoordinateInl A B)
  have h₂ := corestrict_differential (C := ℂ ⊗[ℝ] B) (D := ℂ ⊗[ℝ] (A ⊗[ℝ] B))
    S hS (productCoordinateInr A B)
  let C := ℂ ⊗[ℝ] (A ⊗[ℝ] B)
  let f := productCoordinateInl A B
  let k := productCoordinateInr A B
  let d : TauCeti.Comodule ℂ C G := letI := R.adjoint; Corestrict f.toCoalgHom
  let e : TauCeti.Comodule ℂ C H := letI := S.adjoint; Corestrict k.toCoalgHom
  let i : AlgebraicGroupLieAlgebra ℂ C →ₗ⁅ℂ⁆ G :=
    R.inclusion.comp (coordinateTangentMap (A := ℂ ⊗[ℝ] A) (B := C) f)
  let j : AlgebraicGroupLieAlgebra ℂ C →ₗ⁅ℂ⁆ H :=
    S.inclusion.comp (coordinateTangentMap (A := ℂ ⊗[ℝ] B) (B := C) k)
  have hd (T : AlgebraicGroupLieAlgebra ℂ C) (y : G) :
      LinearMap.tensorComponent (tangentFunctional C T) (d.coact y) = ⁅i T, y⁆ := h₁ T y
  have he (T : AlgebraicGroupLieAlgebra ℂ C) (y : H) :
      LinearMap.tensorComponent (tangentFunctional C T) (e.coact y) = ⁅j T, y⁆ := h₂ T y
  have h := product_differential (C := C) d e i j hd he D x
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The Cartan pair of the original real product in Corollary 10.2. -/
def productCartanPair : CartanPair (A₁ ⊗[ℝ] A₂) (g × h) := by
  let R := productPairCoordinates P.pairCoordinates Q.pairCoordinates
  let E := productComplexificationLieEquiv g h
  have hb := transport_bracket_hom (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (h := ℂ ⊗[ℝ] (g × h)) R.adjoint
  have hb := hb (productPairCoordinates_adjoint_bracket P Q)
  have hb := hb E
  have hd := transport_differential (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (h := ℂ ⊗[ℝ] (g × h)) R
  have hd := hd (productPairCoordinates_adjoint_differential P Q)
  have hd := hd E
  exact
    { theta := productCartanTheta P.theta Q.theta
      isCartan := isCartanInvolution_product P.theta Q.theta P.isCartan Q.isCartan
      inclusion := productCartanInclusion P Q
      injective_inclusion := productCartanInclusion_injective P Q
      range_eq_fixed := productCartanInclusion_range P Q
      adjoint := transport R.adjoint E.toLinearEquiv
      adjoint_bracket := hb
      adjoint_differential := hd }

end ClassicalFPP
