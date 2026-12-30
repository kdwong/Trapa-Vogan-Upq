import ClassicalFPP.CompactRelativeChainComplex
import ClassicalFPP.ExteriorCoefficientHom
import ClassicalFPP.RationalTensorMaps

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

variable {B W : Type*} {U U' : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup U'] [Module ℂ U']
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U)
  (d' : TauCeti.Comodule ℂ B U')

local instance compactCoefficientChainsAddGroup {E : Type*} [AddCommGroup E] [Module ℂ E] (n : ℕ) :
    AddCommGroup (Chains W E n) := TensorProduct.addCommGroup

variable (ρ : W →ₗ[ℂ] Module.End ℂ U) (ρ' : W →ₗ[ℂ] Module.End ℂ U')
  (b : W →ₗ[ℂ] W →ₗ[ℂ] W) (H : Submodule ℂ W) (hB : AlgebraicPointsSeparate B)
  (hg : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c (b x y) = b (atPoint p c x) (atPoint p c y))
  (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d (ρ x u) = ρ (atPoint p c x) (atPoint p d u))
  (hf' : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d' (ρ' x u) = ρ' (atPoint p c x) (atPoint p d' u))
  (hH : ∀ p : B →ₐ[ℂ] ℂ, H ≤ H.comap (atPoint p c))
  (f : letI := d; letI := d'; Hom ℂ B U U')
  (fρ : letI := d; letI := d'; ∀ x u, f (ρ x u) = ρ' x (f u))

local notation "R" => rationalRelativeRelations c d ρ b H hB hg hf hH
local notation "R'" => rationalRelativeRelations c d' ρ' b H hB hg hf' hH
local notation "C" => CompactRelativeChains c d ρ b H hB hg hf hH
local notation "C'" => CompactRelativeChains c d' ρ' b H hB hg hf' hH
local notation "p" => compactRelativeAbsoluteProjection c d ρ b H hB hg hf hH
local notation "p'" => compactRelativeAbsoluteProjection c d' ρ' b H hB hg hf' hH

set_option maxHeartbeats 650000 in
private def relativeCoefficientHom (n : ℕ) :
    letI := rationalRelativeChainComodule c d ρ b H hB hg hf hH n
    letI := rationalRelativeChainComodule c d' ρ' b H hB hg hf' hH n
    Hom ℂ B (RelativeChains ρ b H n) (RelativeChains ρ' b H n) := by
  let _ := rationalChainComodule c d n
  let _ := rationalChainComodule c d' n
  let _ := rationalRelativeChainComodule c d' ρ' b H hB hg hf' hH n
  let _ := d
  let _ := d'
  let F := exteriorCoefficientHom c d d' f n
  let S' := R' n
  let _ := RationalComodule.quotient S'
  let G : Hom ℂ B (Chains W U n) (Chains W U' n ⧸ S'.carrier) := (quotientMap S').comp F
  refine liftQuotient (R n) G ?_
  intro v hv
  apply LinearMap.mem_ker.mpr
  change S'.carrier.mkQ (F.toLinearMap v) = 0
  apply Submodule.Quotient.mk_eq_zero _ |>.mpr
  rw [exteriorCoefficientHom_toLinearMap]
  exact exteriorChainMap_respects_relativeRelations ρ b ρ' b LinearMap.id f.toLinearMap
    (fun _ _ ↦ rfl) fρ H H le_rfl n hv

/-- A morphism of coefficients induces a map on relative compact chains. -/
def compactRelativeCoefficientMap (n : ℕ) : C n →ₗ[ℂ] C' n :=
  letI := rationalRelativeChainComodule c d ρ b H hB hg hf hH n
  letI := rationalRelativeChainComodule c d' ρ' b H hB hg hf' hH n
  CompactHecke.coinvariantMap (relativeCoefficientHom c d d' ρ ρ' b H hB hg hf hf' hH f fρ n)

set_option maxHeartbeats 650000 in
theorem compactRelativeCoefficientMap_projection (n : ℕ) (w : Chains W U n) :
    letI := d
    letI := d'
    compactRelativeCoefficientMap c d d' ρ ρ' b H hB hg hf hf' hH f fρ n (p n w) =
      p' n (exteriorChainMap LinearMap.id f.toLinearMap n w) := by
  let _ := d
  let _ := d'
  let _ := rationalChainComodule c d n
  let _ := rationalChainComodule c d' n
  change p' n ((exteriorCoefficientHom c d d' f n).toLinearMap w) = _
  rw [exteriorCoefficientHom_toLinearMap]

variable (hsk : ∀ x y, b y x = -b x y)
  (hρ : ∀ x y u, ρ x (ρ y u) = ρ (b x y) u + ρ y (ρ x u))
  (hρ' : ∀ x y u, ρ' x (ρ' y u) = ρ' (b x y) u + ρ' y (ρ' x u))
  (hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))

local notation "K" => compactRelativeChainComplex c d ρ b H hB hg hf hH hsk hρ hb
local notation "K'" => compactRelativeChainComplex c d' ρ' b H hB hg hf' hH hsk hρ' hb
local notation "F" => compactRelativeCoefficientMap c d d' ρ ρ' b H hB hg hf hf' hH f fρ

set_option maxHeartbeats 700000 in
/-- The relative compact boundary commutes with a morphism of coefficients. -/
def compactRelativeCoefficientChainMap : (K) ⟶ (K') where
  f n := ModuleCat.ofHom (F n)
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hs : Function.Surjective (fun w : Chains W U (j + 1) ↦ (p (j + 1) w : (K).X (j + 1))) :=
      compactRelativeAbsoluteProjection_surjective c d ρ b H hB hg hf hH (j + 1)
    obtain ⟨w, rfl⟩ := hs x
    let _ := d
    let _ := d'
    change ((K').d (j + 1) j).hom (F (j + 1) (p (j + 1) w)) =
      F j (((K).d (j + 1) j).hom (p (j + 1) w))
    rw [compactRelativeCoefficientMap_projection]
    have hd : (K).d (j + 1) j = ModuleCat.ofHom
        (compactRelativeBoundary c d ρ b H hB hg hf hH hsk hρ hb j) :=
      ChainComplex.of_d (fun n ↦ ModuleCat.of ℂ (C n))
        (fun n ↦ ModuleCat.ofHom (compactRelativeBoundary c d ρ b H hB hg hf hH hsk hρ hb n)) j
    have hd' : (K').d (j + 1) j = ModuleCat.ofHom
        (compactRelativeBoundary c d' ρ' b H hB hg hf' hH hsk hρ' hb j) :=
      ChainComplex.of_d (fun n ↦ ModuleCat.of ℂ (C' n))
        (fun n ↦ ModuleCat.ofHom (compactRelativeBoundary c d' ρ' b H hB hg hf' hH hsk hρ' hb n)) j
    rw [hd, hd']
    let e := exteriorChainMap (LinearMap.id : W →ₗ[ℂ] W) f.toLinearMap (j + 1)
    have h₁ := compactRelativeAbsoluteProjection_boundary c d' ρ' b H hB hg hf' hH
      hsk hρ' hb j (e w)
    have h₂ := compactRelativeAbsoluteProjection_boundary c d ρ b H hB hg hf hH
      hsk hρ hb j w
    have hn := LinearMap.congr_fun
      (exteriorChainMap_boundary ρ b ρ' b LinearMap.id f.toLinearMap (fun _ _ ↦ rfl) fρ hsk hsk j) w
    exact h₁.trans ((congrArg (p' j) hn.symm).trans
      ((compactRelativeCoefficientMap_projection c d d' ρ ρ' b H hB hg hf hf' hH f fρ _ _).symm.trans
        (congrArg (F j) h₂.symm)))

end ClassicalFPP.LieCochain

