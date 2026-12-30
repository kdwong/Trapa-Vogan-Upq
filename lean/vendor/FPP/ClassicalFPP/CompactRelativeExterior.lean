import ClassicalFPP.CompactRelativeChainComplex
import ClassicalFPP.CoinvariantQuotient

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {B W U : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U)
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W) (H : Submodule ℂ W)
  (hLie : ∀ x y : H, b (x : W) (y : W) ∈ H)
  (hB : AlgebraicPointsSeparate B)
  (hg : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c (b x y) = b (atPoint p c x) (atPoint p c y))
  (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d (ρ x u) = ρ (atPoint p c x) (atPoint p d u))
  (hH : ∀ p : B →ₐ[ℂ] ℂ, H ≤ H.comap (atPoint p c))
  (cA : TauCeti.Comodule ℂ B (W ⧸ H))
  (hq : (H.mkQ.rTensor B).comp c.coact = cA.coact.comp H.mkQ)
  (n : ℕ)

local instance compactRelativeCoordinateGroup {V : Type*} [AddCommGroup V] [Module ℂ V]
    (j : ℕ) : AddCommGroup (Chains V U j) := TensorProduct.addCommGroup

local notation "Aq" => (W ⧸ H)
local notation "T" => quotientChainMap (U := U) H n
local notation "R" => relativeChainRelations ρ b H n
local notation "J" => quotientDiagonalRelations H n ρ b hLie
local notation "e" => relativeChainQuotientEquiv H n ρ b hLie
local notation "δ" => rationalChainComodule c d n
local notation "δA" => rationalChainComodule cA d n
local notation "δrel" => rationalRelativeChainComodule c d ρ b H hB hg hf hH n

/-- The remaining quotient from exterior chains on the Lie algebra quotient to relative chains. -/
def projectedRelativeChainMap : Chains Aq U n →ₗ[ℂ] RelativeChains ρ b H n :=
  let K : Submodule ℂ (Chains Aq U n) := J
  let E : RelativeChains ρ b H n ≃ₗ[ℂ] (Chains Aq U n ⧸ K) := e
  E.symm.toLinearMap.comp K.mkQ

local notation "f" => projectedRelativeChainMap ρ b H hLie n

@[simp] theorem projectedRelativeChainMap_apply (v : Chains W U n) :
    f (T v) = (R).mkQ v := (e).symm_apply_apply ((R).mkQ v)

include hq in
private theorem quotientChainMap_atPoint (p : B →ₐ[ℂ] ℂ) (v : Chains W U n) :
    T (atPoint p δ v) = atPoint p δA (T v) := by
  let F : Chains W U n →ₗ[ℂ] Chains Aq U n := T
  let L : Module.End ℂ (Chains W U n) := atPoint p δ
  let M : Module.End ℂ (Chains Aq U n) := atPoint p δA
  have h : F.comp L = M.comp F := by
    apply chainMap_ext
    intro w u
    simp only [F, L, M, LinearMap.comp_apply, atPoint_rationalChainComodule, quotientChainMap_apply,
      exteriorChainMap_apply, atPoint_natural p H.mkQ hq]
  exact LinearMap.congr_fun h v

include hq in
/-- The quotient from exterior chains on the Lie algebra quotient is rationally equivariant. -/
def projectedRelativeChainHom :
    letI := δA
    letI := δrel
    Hom ℂ B (Chains Aq U n) (RelativeChains ρ b H n) := by
  letI := δA
  letI := δrel
  refine ⟨f, colinear_of_algebraicPoints hB (c := δA) (d := δrel) f ?_⟩
  intro p x
  obtain ⟨v, rfl⟩ := quotientChainMap_surjective (U := U) H n x
  have ht := quotientChainMap_atPoint c d H cA hq n p v
  rw [← ht, projectedRelativeChainMap_apply, projectedRelativeChainMap_apply,
    atPoint_rationalRelativeChainComodule, mapRelativeChains_mkQ, atPoint_rationalChainComodule]

local notation "F" => projectedRelativeChainHom c d ρ b H hLie hB hg hf hH cA hq n

variable (hδ : letI := rationalChainComodule cA d n
  ∀ x : H, ∃ l : B →ₗ[ℂ] ℂ, l (1 : B) = 0 ∧
    quotientDiagonalAction H n ρ b hLie x =
      CompactHecke.comoduleAction (Chains (W ⧸ H) U n) (toConv l))

include hq hδ in
private theorem projectedRelativeChainHom_ker :
    letI := δA
    letI := δrel
    LinearMap.ker (F).toLinearMap ≤ CompactHecke.coinvariantRelations B (Chains Aq U n) := by
  let _ := δA
  let _ := δrel
  have h₀ : LinearMap.ker (F).toLinearMap = J := by
    change LinearMap.ker ((e).symm.toLinearMap.comp (J).mkQ) = J
    rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr (e).symm.injective]
    exact Submodule.ker_mkQ _
  rw [h₀, quotientDiagonalRelations, iSup_le_iff]
  intro x
  obtain ⟨l, h₁, hl⟩ := hδ x
  rw [hl]
  unfold CompactHecke.coinvariantRelations
  refine le_iSup_of_le (toConv l) ?_
  rw [show (toConv l : WithConv (B →ₗ[ℂ] ℂ)) (1 : B) = 0 from h₁, zero_smul, sub_zero]

include hq hδ in
/-- Under tangent compatibility, only the rational compact coinvariants need be
taken on the exterior powers of the Lie algebra quotient. -/
def compactRelativeExteriorEquiv :
    letI := δA
    CompactRelativeChains c d ρ b H hB hg hf hH n ≃ₗ[ℂ]
      CompactHecke.RationalCoinvariants (C := B) (V := Chains Aq U n) := by
  letI := δA
  letI := δrel
  exact (CompactHecke.coinvariantEquivOfSurjective F
    ((e).symm.surjective.comp (J).mkQ_surjective)
    (projectedRelativeChainHom_ker c d ρ b H hLie hB hg hf hH cA hq n hδ)).symm

include hq hδ in
@[simp] theorem compactRelativeExteriorEquiv_apply (v : Chains W U n) :
    letI := δA
    compactRelativeExteriorEquiv c d ρ b H hLie hB hg hf hH cA hq n hδ
      (compactRelativeChainQuotient c d ρ b H hB hg hf hH n ((R).mkQ v)) =
        (CompactHecke.coinvariantRelations B (Chains Aq U n)).mkQ (T v) := by
  let _ := δA
  let _ := δrel
  apply (LinearEquiv.symm_apply_eq _).mpr
  symm
  change (CompactHecke.coinvariantMap F)
      ((CompactHecke.coinvariantRelations B (Chains Aq U n)).mkQ (T v)) = _
  rw [CompactHecke.coinvariantMap_mkQ]
  exact congrArg (compactRelativeChainQuotient c d ρ b H hB hg hf hH n)
    (projectedRelativeChainMap_apply ρ b H hLie n v)

end ClassicalFPP.LieCochain
