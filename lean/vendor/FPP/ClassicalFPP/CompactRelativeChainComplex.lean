import ClassicalFPP.RationalRelativeChain
import ClassicalFPP.CompactCoinvariants

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct
open ClassicalFPP.RationalComodule

variable {B W U : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U)
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W) (H : Submodule ℂ W)
  (hB : AlgebraicPointsSeparate B)
  (hg : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c (b x y) = b (atPoint p c x) (atPoint p c y))
  (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d (ρ x u) = ρ (atPoint p c x) (atPoint p d u))
  (hH : ∀ p : B →ₐ[ℂ] ℂ, H ≤ H.comap (atPoint p c))

local notation "Crel" => RelativeChains ρ b H
local notation "δrel" => rationalRelativeChainComodule c d ρ b H hB hg hf hH

/-- The relative Lie algebra chains modulo the rational compact group relations. -/
abbrev CompactRelativeChains (n : ℕ) :=
  letI := δrel n
  CompactHecke.RationalCoinvariants (C := B) (V := Crel n)

local notation "Ccompact" => CompactRelativeChains c d ρ b H hB hg hf hH

/-- The quotient map to the compact coinvariants of the relative chains. -/
def compactRelativeChainQuotient (n : ℕ) : Crel n →ₗ[ℂ] Ccompact n :=
  letI := δrel n
  (CompactHecke.coinvariantRelations B (Crel n)).mkQ

local notation "q" => compactRelativeChainQuotient c d ρ b H hB hg hf hH

local instance compactAbsoluteChainAddGroup (n : ℕ) : AddCommGroup (Chains W U n) :=
  TensorProduct.addCommGroup

/-- The quotient from absolute chains to relative compact coinvariants. -/
def compactRelativeAbsoluteProjection (n : ℕ) : Chains W U n →ₗ[ℂ] Ccompact n := by
  let p : Chains W U n →ₗ[ℂ] Crel n := (relativeChainRelations ρ b H n).mkQ
  exact (q n).comp p

theorem compactRelativeAbsoluteProjection_surjective (n : ℕ) :
    Function.Surjective (compactRelativeAbsoluteProjection c d ρ b H hB hg hf hH n) :=
  letI := δrel n
  (CompactHecke.coinvariantRelations B (Crel n)).mkQ_surjective.comp
    (relativeChainRelations ρ b H n).mkQ_surjective

variable (hsk : ∀ x y, b y x = -b x y)
  (hρ : ∀ x y u, ρ x (ρ y u) = ρ (b x y) u + ρ y (ρ x u))
  (hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))

local notation "∂" => relativeBoundary ρ b H hsk hρ hb

/-- The relative boundary on rational compact coinvariants. -/
def compactRelativeBoundary (n : ℕ) : Ccompact (n + 1) →ₗ[ℂ] Ccompact n :=
  letI := δrel (n + 1)
  letI := δrel n
  CompactHecke.coinvariantMap
    (⟨∂ n, relativeBoundary_colinear c d ρ b H hB hg hf hH hsk hρ hb n⟩ :
      TauCeti.Comodule.Hom ℂ B (Crel (n + 1)) (Crel n))

local notation "∂c" => compactRelativeBoundary c d ρ b H hB hg hf hH hsk hρ hb

@[simp] theorem compactRelativeBoundary_apply_quotient (n : ℕ) (x : Crel (n + 1)) :
    ∂c n (q (n + 1) x) = q n (∂ n x) := rfl

theorem compactRelativeAbsoluteProjection_boundary (n : ℕ) (w : Chains W U (n + 1)) :
    ∂c n (compactRelativeAbsoluteProjection c d ρ b H hB hg hf hH (n + 1) w) =
      compactRelativeAbsoluteProjection c d ρ b H hB hg hf hH n (boundary ρ b n w) :=
  rfl

theorem compactRelativeBoundary_square_zero (n : ℕ) :
    (∂c n).comp (∂c (n + 1)) = 0 := by
  apply LinearMap.ext
  intro x
  let _ := δrel (n + 2)
  obtain ⟨v, rfl⟩ := (CompactHecke.coinvariantRelations B (Crel (n + 2))).mkQ_surjective x
  change ∂c n (∂c (n + 1) (q (n + 2) v)) = 0
  rw [compactRelativeBoundary_apply_quotient, compactRelativeBoundary_apply_quotient]
  have e := LinearMap.congr_fun (relativeBoundary_square_zero ρ b H hsk hρ hb n) v
  change ∂ n (∂ (n + 1) v) = 0 at e
  rw [e, map_zero]

/-- The relative chain complex on rational compact coinvariants. -/
def compactRelativeChainComplex : ChainComplex (ModuleCat ℂ) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of ℂ (Ccompact n)) (fun n ↦ ModuleCat.ofHom (∂c n))
    (fun n ↦ ModuleCat.hom_ext (compactRelativeBoundary_square_zero c d ρ b H hB hg hf hH hsk hρ hb n))

section Averaging

variable {ι : Type*} [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

/-- Averaging identifies compact relative coinvariants with the invariant relative chains. -/
def compactRelativeAveraging (n : ℕ) :
    letI := δrel n
    Ccompact n ≃ₗ[ℂ] CompactHecke.invariantVectors B (Crel n) :=
  letI := δrel n
  CompactHecke.coinvariantsEquivInvariants D hD i₀ h₀

/-- Under averaging, the compact relative boundary is the boundary on invariant chains. -/
theorem compactRelativeAveraging_boundary (n : ℕ) (x : Ccompact (n + 1)) :
    (compactRelativeAveraging c d ρ b H hB hg hf hH D hD i₀ h₀ n (∂c n x) : Crel n) =
      ∂ n (compactRelativeAveraging c d ρ b H hB hg hf hH D hD i₀ h₀ (n + 1) x : Crel (n + 1)) := by
  let _ := δrel (n + 1)
  let _ := δrel n
  let f : TauCeti.Comodule.Hom ℂ B (Crel (n + 1)) (Crel n) :=
    ⟨∂ n, relativeBoundary_colinear c d ρ b H hB hg hf hH hsk hρ hb n⟩
  exact CompactHecke.coinvariantsEquivInvariants_natural D hD i₀ h₀ f x

end Averaging

end ClassicalFPP.LieCochain
