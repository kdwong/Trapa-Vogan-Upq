import ClassicalFPP.SectionTenPairIdentification
import ClassicalFPP.RationalCoinductionProductParabolic

/-! Passage from an ambient pair to two invariant Lie subalgebras. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule RationalCoinduction

variable {A B g h l m : Type} [CommRing A] [CommRing B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]

section
variable [HopfAlgebra ℂ A]

/-- A morphism of pairs which is the identity on the algebraic group. -/
structure OverIdentity (P₀ : GKCoordinates A l) [P₀.Presentation] (P : GKCoordinates A g) [P.Presentation]
    (f : l →ₗ⁅ℂ⁆ g) : Prop where
  tangent : ∀ t, f (P₀.inclusion t) = P.inclusion t
  adjoint : ∀ p x, f (atPoint p P₀.adjoint x) = atPoint p P.adjoint (f x)

variable {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates A h} [Q.Presentation]
  {P₀ : GKCoordinates A l} [P₀.Presentation] {Q₀ : GKCoordinates A m} [Q₀.Presentation]
  {j : h ≃ₗ⁅ℂ⁆ g} {j₀ : m ≃ₗ⁅ℂ⁆ l}

theorem OverIdentity.of_coaction (P₀ : GKCoordinates A l) [P₀.Presentation] (P : GKCoordinates A g) [P.Presentation]
    (f : l →ₗ⁅ℂ⁆ g) (hi : f.comp P₀.inclusion = P.inclusion)
    (hc : f.toLinearMap.rTensor A ∘ₗ P₀.adjoint.coact =
      P.adjoint.coact ∘ₗ f.toLinearMap) :
    OverIdentity P₀ P f where
  tangent t := DFunLike.congr_fun hi t
  adjoint p x := by
    let _ := P₀.adjoint
    let _ := P.adjoint
    exact (atPoint_natural p f.toLinearMap hc x).symm

theorem OverIdentity.id (P : GKCoordinates A g) [P.Presentation] :
    OverIdentity P P (LieHom.id : g →ₗ⁅ℂ⁆ g) :=
  ⟨fun _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem Identifies.subpair (u : Identifies P Q (BialgEquiv.refl ℂ A) j)
    {f : l →ₗ⁅ℂ⁆ g} {k : m →ₗ⁅ℂ⁆ h}
    (i : OverIdentity P₀ P f) (i' : OverIdentity Q₀ Q k)
    (hf : Function.Injective f) (he : ∀ x, j (k x) = f (j₀ x)) :
    Identifies P₀ Q₀ (BialgEquiv.refl ℂ A) j₀ where
  tangent t := by
    apply hf
    rw [← he,i'.tangent,u.tangent,i.tangent]
  adjoint p x := by
    apply hf
    rw [← he,i'.adjoint,u.adjoint,he,i.adjoint]

end

section
variable [HopfAlgebra ℝ A] [HopfAlgebra ℝ B]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [Q.Presentation]
  {P₀ : GKCoordinates (ℂ ⊗[ℝ] A) l} [P₀.Presentation] {Q₀ : GKCoordinates (ℂ ⊗[ℝ] B) m} [Q₀.Presentation]

theorem OverIdentity.prod {f : l →ₗ⁅ℂ⁆ g} {k : m →ₗ⁅ℂ⁆ h}
    (i : OverIdentity (A := ℂ ⊗[ℝ] A) P₀ P f) (i' : OverIdentity (A := ℂ ⊗[ℝ] B) Q₀ Q k) :
    OverIdentity (A := ℂ ⊗[ℝ] (A ⊗[ℝ] B)) (productPairCoordinates P₀ Q₀) (productPairCoordinates P Q)
      (f.prodMap k) where
  tangent t := Prod.ext (i.tangent _) (i'.tangent _)
  adjoint p x := by
    rw [product_adjoint_atPoint,product_adjoint_atPoint,LieHom.prodMap_apply]
    exact Prod.ext (i.adjoint _ _) (i'.adjoint _ _)

theorem OverIdentity.parabolic (p : LieSubalgebra ℂ g) (q : LieSubalgebra ℂ h)
    {Pp : GKCoordinates (ℂ ⊗[ℝ] A) p} [Pp.Presentation] {Qq : GKCoordinates (ℂ ⊗[ℝ] B) q} [Qq.Presentation]
    (i : OverIdentity (A := ℂ ⊗[ℝ] A) Pp P p.incl) (i' : OverIdentity (A := ℂ ⊗[ℝ] B) Qq Q q.incl) :
    OverIdentity (A := ℂ ⊗[ℝ] (A ⊗[ℝ] B)) (productParabolicPair p q Pp Qq) (productPairCoordinates P Q)
      (LieHom.range (p.incl.prodMap q.incl)).incl where
  tangent t := (i.prod i').tangent t
  adjoint k z := by
    let e := productParabolicEquiv p q
    let T := productPairCoordinates Pp Qq
    let _ := T.adjoint
    let _ := (productParabolicPair p q Pp Qq).adjoint
    let F := transportHom T.adjoint e.symm.toLinearEquiv
    have h := (atPoint_natural k F.toLinearMap F.map_coact z).symm
    change e.symm (atPoint k (productParabolicPair p q Pp Qq).adjoint z) =
      atPoint k T.adjoint (e.symm z) at h
    have h' (x : (p.incl.prodMap q.incl).range) :
        (p.incl.prodMap q.incl) (e.symm x) = x.val :=
      congrArg Subtype.val (e.apply_symm_apply x)
    change (atPoint k (productParabolicPair p q Pp Qq).adjoint z).val =
      atPoint k (productPairCoordinates P Q).adjoint z.val
    rw [← h',h,(i.prod i').adjoint,h']

end
end ClassicalFPP.SectionTen
