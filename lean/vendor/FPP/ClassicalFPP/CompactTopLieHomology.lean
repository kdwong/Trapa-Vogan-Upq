import ClassicalFPP.RationalTopLieCycles
import ClassicalFPP.CompactCoinvariantKernel
import ClassicalFPP.CompactAbsoluteChainComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

noncomputable section

open CategoryTheory Limits TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {B W U ι : Type*} [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup U] [Module ℂ U]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U)
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
  (hB : AlgebraicPointsSeparate B)
  (hg : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c (b x y) = b (atPoint p c x) (atPoint p c y))
  (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d (ρ x u) = ρ (atPoint p c x) (atPoint p d u))
  (hsk : ∀ x y, b y x = -b x y)
  (hρ : ∀ x y u, ρ x (ρ y u) = ρ (b x y) u + ρ y (ρ x u))
  (hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))

local instance compactTopHomologyExteriorChainsAddCommGroup {E : Type*} [AddCommGroup E] [Module ℂ E] (n : ℕ) :
    AddCommGroup (Chains W E n) := TensorProduct.addCommGroup

local notation "K" => compactAbsoluteChainComplex c d ρ b hB hg hf hsk hρ hb
local notation "cI" => actionInvariantComodule c d ρ hB hf
local notation "cZ" => topCycleComodule c d ρ hB hf b hg hsk

/-- Compact exterior chains vanish above the dimension of the Lie algebra. -/
theorem compactAbsoluteChain_isZero_above_dim (n : ℕ) (hn : Module.finrank ℂ W < n) :
    IsZero ((K).X n) := by
  letI : FiniteDimensional ℂ (⋀[ℂ]^n W) :=
    Module.Finite.of_basis ((Module.finBasis ℂ W).exteriorPower n)
  letI : Subsingleton (⋀[ℂ]^n W) := (Module.finrank_eq_zero_iff_of_free ℂ _).mp (by
    rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hn])
  have hz (z : Chains W U n) : z = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul x u => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  letI : Subsingleton (Chains W U n) := ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  letI := rationalChainComodule c d n
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (CompactHecke.coinvariantRelations B (Chains W U n)).mkQ_surjective.subsingleton

private def outgoingBoundaryHom (m : ℕ) :
    letI := rationalChainComodule c d m
    letI := rationalChainComodule c d (m - 1)
    Hom ℂ B (Chains W U m) (Chains W U (m - 1)) := by
  letI := rationalChainComodule c d m
  letI := rationalChainComodule c d (m - 1)
  exact ⟨topDegreeBoundary ρ b m, topDegreeBoundary_colinear c d ρ hB hf b hg hsk m⟩

private theorem outgoingBoundary_eq (m : ℕ) :
    letI := rationalChainComodule c d m
    letI := rationalChainComodule c d (m - 1)
    ((K).d m (m - 1)).hom = CompactHecke.coinvariantMap (outgoingBoundaryHom c d ρ b hB hg hf hsk m) := by
  letI := rationalChainComodule c d m
  letI := rationalChainComodule c d (m - 1)
  cases m with
  | zero =>
    have hz : (K).d 0 0 = 0 := (K).shape 0 0 (by decide)
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := (CompactHecke.coinvariantRelations B (Chains W U 0)).mkQ_surjective z
    rw [hz]
    change (0 : CompactAbsoluteChains c d 0) = _
    change 0 = (compactAbsoluteChainProjection c d 0) 0
    exact (map_zero _).symm
  | succ n =>
    change ((K).d (n + 1) n).hom = _
    simp only [compactAbsoluteChainComplex, ChainComplex.of_d]
    rfl

variable (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))
  (htrace : ∀ x, LinearMap.trace ℂ W (b x) = 0)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Top homology on rational compact coinvariants is the determinant line
tensored with Lie-invariant coefficients, followed by compact coinvariants. -/
def compactTopHomologyIso {m : ℕ} (hm : Module.finrank ℂ W = m) :
    letI := rationalChainComodule c (cI) m
    ModuleCat.of ℂ (CompactHecke.RationalCoinvariants (C := B)
      (V := Chains W (actionInvariantSubmodule ρ) m)) ≅ (K).homology m := by
  letI := rationalChainComodule c (cI) m
  letI := rationalChainComodule c d m
  letI := rationalChainComodule c d (m - 1)
  letI := (cZ) m
  let F := outgoingBoundaryHom c d ρ b hB hg hf hsk m
  let e₁ := compactTopDegreeCyclesEquiv c d ρ hB hf b hg hsk htrace hm
  let e₂ := CompactHecke.coinvariantKernelEquiv D hD i₀ h₀ F
  let S := (K).sc' (m + 1) m (m - 1)
  have hout : S.g.hom = CompactHecke.coinvariantMap F := outgoingBoundary_eq c d ρ b hB hg hf hsk hρ hb m
  let e₃ := LinearEquiv.ofEq _ _ (congrArg LinearMap.ker hout.symm)
  have hzero : IsZero ((K).X (m + 1)) :=
    compactAbsoluteChain_isZero_above_dim c d ρ b hB hg hf hsk hρ hb (m + 1) (by omega)
  have hS : S.f = 0 := hzero.eq_of_src _ _
  let eS := (K).isoSc' (m + 1) m (m - 1) (by simp) (by cases m <;> simp)
  exact ((e₁.trans e₂).trans e₃).toModuleIso ≪≫ S.moduleCatCyclesIso.symm ≪≫
    S.asIsoHomologyπ hS ≪≫ (ShortComplex.homologyMapIso eS).symm

end ClassicalFPP.LieCochain
