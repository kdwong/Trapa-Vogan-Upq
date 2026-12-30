import ClassicalFPP.RationalRelativeChain
import ClassicalFPP.CompactCoinvariants

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {B W U : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U)
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
  (hB : AlgebraicPointsSeparate B)
  (hg : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c (b x y) = b (atPoint p c x) (atPoint p c y))
  (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d (ρ x u) = ρ (atPoint p c x) (atPoint p d u))
  (hsk : ∀ x y, b y x = -b x y)

local instance compactAbsoluteExteriorChainsAddCommGroup (n : ℕ) : AddCommGroup (Chains W U n) := TensorProduct.addCommGroup

/-- Exterior Lie algebra chains modulo the rational compact group relations. -/
abbrev CompactAbsoluteChains (n : ℕ) :=
  letI := rationalChainComodule c d n
  CompactHecke.RationalCoinvariants (C := B) (V := Chains W U n)

/-- Projection of exterior chains to rational compact coinvariants. -/
abbrev compactAbsoluteChainProjection (n : ℕ) : Chains W U n →ₗ[ℂ] CompactAbsoluteChains c d n :=
  letI := rationalChainComodule c d n
  (CompactHecke.coinvariantRelations B (Chains W U n)).mkQ

/-- The exterior boundary on rational compact coinvariants. -/
def compactAbsoluteBoundary (n : ℕ) : CompactAbsoluteChains c d (n + 1) →ₗ[ℂ] CompactAbsoluteChains c d n :=
  letI := rationalChainComodule c d (n + 1)
  letI := rationalChainComodule c d n
  CompactHecke.coinvariantMap
    (⟨boundary ρ b n, exteriorBoundary_colinear c d ρ b hB hg hf hsk n⟩ :
      Hom ℂ B (Chains W U (n + 1)) (Chains W U n))

@[simp] theorem compactAbsoluteBoundary_projection (n : ℕ) (x : Chains W U (n + 1)) :
    compactAbsoluteBoundary c d ρ b hB hg hf hsk n (compactAbsoluteChainProjection c d (n + 1) x) =
      compactAbsoluteChainProjection c d n (boundary ρ b n x) := rfl

variable (hρ : ∀ x y u, ρ x (ρ y u) = ρ (b x y) u + ρ y (ρ x u))
  (hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))

include hρ hb in
private theorem compactAbsoluteBoundary_square_zero (n : ℕ) :
    (compactAbsoluteBoundary c d ρ b hB hg hf hsk n).comp
      (compactAbsoluteBoundary c d ρ b hB hg hf hsk (n + 1)) = 0 := by
  apply LinearMap.ext
  intro x
  letI := rationalChainComodule c d (n + 2)
  obtain ⟨v, rfl⟩ := (CompactHecke.coinvariantRelations B (Chains W U (n + 2))).mkQ_surjective x
  change compactAbsoluteBoundary c d ρ b hB hg hf hsk n
    (compactAbsoluteBoundary c d ρ b hB hg hf hsk (n + 1)
      (compactAbsoluteChainProjection c d (n + 2) v)) = 0
  rw [compactAbsoluteBoundary_projection, compactAbsoluteBoundary_projection]
  have he := LinearMap.congr_fun (boundary_square_zero ρ b hsk hρ hb (n := n)) v
  change boundary ρ b n (boundary ρ b (n + 1) v) = 0 at he
  rw [he, map_zero]

/-- The rational compact coinvariants of the ordinary Lie algebra chain complex. -/
def compactAbsoluteChainComplex : ChainComplex (ModuleCat ℂ) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of ℂ (CompactAbsoluteChains c d n))
    (fun n ↦ ModuleCat.ofHom (compactAbsoluteBoundary c d ρ b hB hg hf hsk n))
    (fun n ↦ ModuleCat.hom_ext (compactAbsoluteBoundary_square_zero c d ρ b hB hg hf hsk hρ hb n))

end ClassicalFPP.LieCochain
