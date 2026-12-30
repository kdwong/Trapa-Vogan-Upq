import ClassicalFPP.CompactRelativeExterior
import ClassicalFPP.RelativeProjectedBoundary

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

local instance projectedCompactChainsGroup {V : Type*} [AddCommGroup V] [Module ℂ V]
    (j : ℕ) : AddCommGroup (Chains V U j) := TensorProduct.addCommGroup

local notation "Aq" => (W ⧸ H)
local notation "δA" => rationalChainComodule cA d

variable (hδ : ∀ n, letI := rationalChainComodule cA d n
    ∀ x : H, ∃ l : B →ₗ[ℂ] ℂ, l (1 : B) = 0 ∧
      quotientDiagonalAction H n ρ b hLie x =
        CompactHecke.comoduleAction (Chains (W ⧸ H) U n) (toConv l))
  (hsk : ∀ x y, b y x = -b x y)
  (hρ : ∀ x y u, ρ x (ρ y u) = ρ (b x y) u + ρ y (ρ x u))
  (hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))

local notation "E" => fun n ↦ compactRelativeExteriorEquiv c d ρ b H hLie hB hg hf hH cA hq n (hδ n)
local notation "q" => fun n ↦ compactRelativeChainQuotient c d ρ b H hB hg hf hH n
local notation "T" => quotientChainMap (U := U) H
local notation "diffC" => compactRelativeBoundary c d ρ b H hB hg hf hH hsk hρ hb

/-- On exterior quotient coordinates the compact relative differential is computed
by the bracket and coefficient action obtained from a section of the quotient map. -/
theorem compactRelativeExterior_boundary (s : Aq →ₗ[ℂ] W) (hs : ∀ a, H.mkQ (s a) = a)
    (n : ℕ) (x : Chains Aq U (n + 1)) :
    letI := δA (n + 1)
    letI := δA n
    E n (diffC n ((E (n + 1)).symm
      ((CompactHecke.coinvariantRelations B (Chains Aq U (n + 1))).mkQ x))) =
        (CompactHecke.coinvariantRelations B (Chains Aq U n)).mkQ
          (boundary (ρ.comp s) (projectedBracket H.mkQ s b) n x) := by
  let _ := δA (n + 1)
  let _ := δA n
  let L : Chains Aq U (n + 1) →ₗ[ℂ] Chains W U (n + 1) := exteriorChainMap s LinearMap.id (n + 1)
  have ht : (T (n + 1)).comp L = LinearMap.id := by
    apply chainMap_ext
    intro v u
    simp only [LinearMap.comp_apply, L, exteriorChainMap_apply, quotientChainMap_apply, LinearMap.id_apply, hs]
  have h₁ : (E (n + 1)).symm ((CompactHecke.coinvariantRelations B (Chains Aq U (n + 1))).mkQ x) =
      q (n + 1) ((relativeChainRelations ρ b H (n + 1)).mkQ (L x)) := by
    apply (E (n + 1)).injective
    rw [LinearEquiv.apply_symm_apply, compactRelativeExteriorEquiv_apply]
    exact congrArg (CompactHecke.coinvariantRelations B (Chains Aq U (n + 1))).mkQ
      (LinearMap.congr_fun ht x).symm
  rw [h₁, compactRelativeBoundary_apply_quotient, relativeBoundary_mkQ, compactRelativeExteriorEquiv_apply]
  exact congrArg (CompactHecke.coinvariantRelations B (Chains Aq U n)).mkQ
    (LinearMap.congr_fun (boundary_projected H.mkQ s b ρ hsk hs n) x)

open CategoryTheory

local notation "Raw" => fun n ↦ Chains Aq U n

/-- The exterior chain term of the quotient Lie algebra coordinates,
with the rational compact coinvariant relations imposed. -/
abbrev ProjectedCompactExteriorChains (n : ℕ) :=
  letI := δA n
  CompactHecke.RationalCoinvariants (C := B) (V := Raw n)

local notation "Cq" => ProjectedCompactExteriorChains d H cA

local notation "R" => fun n ↦ @CompactHecke.coinvariantRelations B _ _ (Raw n) _ _ (δA n)
local notation "sectionBoundary" => fun (s : Aq →ₗ[ℂ] W) ↦ boundary (ρ.comp s) (projectedBracket H.mkQ s b)

variable (s : (W ⧸ H) →ₗ[ℂ] W)
  (hs : ∀ a, H.mkQ (s a) = a)
  (hsEquiv : (s.rTensor B).comp cA.coact = c.coact.comp s)

include hB hg hf hq hsk hsEquiv in
private theorem projectedExteriorBoundary_colinear (n : ℕ) :
    ((sectionBoundary s n).rTensor B).comp (δA (n + 1)).coact = (δA n).coact.comp (sectionBoundary s n) := by
  apply exteriorBoundary_colinear cA d (ρ.comp s) (projectedBracket H.mkQ s b) hB
  · intro p
    exact (projectedAction_atPoint c d ρ b hg hf cA H.mkQ s hq hsEquiv p).1
  · intro p
    exact (projectedAction_atPoint c d ρ b hg hf cA H.mkQ s hq hsEquiv p).2
  · exact projectedBracket_skew H.mkQ s b hsk

/-- The projected exterior boundary on compact coinvariants. -/
def projectedCompactExteriorBoundary (n : ℕ) : Cq (n + 1) →ₗ[ℂ] Cq n :=
  letI := δA n
  letI := δA (n + 1)
  CompactHecke.coinvariantMap
    (⟨sectionBoundary s n, projectedExteriorBoundary_colinear c d ρ b H hB hg hf cA hq hsk s hsEquiv n⟩ :
      Hom ℂ B (Raw (n + 1)) (Raw n))

local notation "quotientBoundary" => projectedCompactExteriorBoundary c d ρ b H hB hg hf cA hq hsk s hsEquiv

@[simp] theorem projectedCompactExteriorBoundary_mkQ (n : ℕ) (x : Raw (n + 1)) :
    quotientBoundary n ((R (n + 1)).mkQ x) = (R n).mkQ (sectionBoundary s n x) := rfl

include hs in
/-- The exterior quotient equivalences intertwine the full compact relative boundary
with the projected exterior boundary. -/
theorem compactRelativeExterior_comm (n : ℕ) :
    (E n).toLinearMap.comp (diffC n) = (quotientBoundary n).comp (E (n + 1)).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, hz⟩ := (R (n + 1)).mkQ_surjective (E (n + 1) x)
  have he := compactRelativeExterior_boundary c d ρ b H hLie hB hg hf hH cA hq hδ hsk hρ hb s hs n z
  rw [hz, LinearEquiv.symm_apply_apply, ← projectedCompactExteriorBoundary_mkQ c d ρ b H hB hg hf cA hq hsk s hsEquiv n z] at he
  rwa [hz] at he

local notation "K" => compactRelativeChainComplex c d ρ b H hB hg hf hH hsk hρ hb

include hδ hs in
/-- The projected exterior boundaries form a chain complex on compact coinvariants. -/
def projectedCompactExteriorComplex : ChainComplex (ModuleCat ℂ) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of ℂ (Cq n)) (fun n ↦ ModuleCat.ofHom (quotientBoundary n)) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := (E (n + 2)).surjective z
    have h (k : ℕ) (y : CompactRelativeChains c d ρ b H hB hg hf hH (k + 1)) : E k (diffC k y) = quotientBoundary k (E (k + 1) y) :=
      LinearMap.congr_fun
        (compactRelativeExterior_comm c d ρ b H hLie hB hg hf hH cA hq hδ hsk hρ hb s hs hsEquiv k) y
    change quotientBoundary n (quotientBoundary (n + 1) (E (n + 2) x)) = 0
    rw [← h, ← h]
    have hz := LinearMap.congr_fun
      (compactRelativeBoundary_square_zero c d ρ b H hB hg hf hH hsk hρ hb n) x
    change diffC n (diffC (n + 1) x) = 0 at hz
    rw [hz, map_zero])

/-- Compact relative homology can be computed in the projected exterior complex. -/
def compactRelativeExteriorComplexIso : K ≅
    projectedCompactExteriorComplex c d ρ b H hLie hB hg hf hH cA hq hδ hsk hρ hb s hs hsEquiv := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n ↦ (E n).toModuleIso) ?_
  intro i j hij
  change j + 1 = i at hij
  subst i
  simp only [compactRelativeChainComplex, projectedCompactExteriorComplex, ChainComplex.of_d]
  exact ModuleCat.hom_ext
    (compactRelativeExterior_comm c d ρ b H hLie hB hg hf hH cA hq hδ hsk hρ hb s hs hsEquiv j).symm

end ClassicalFPP.LieCochain
