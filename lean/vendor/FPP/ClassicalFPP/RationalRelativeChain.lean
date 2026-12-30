import ClassicalFPP.RelativeLieChainNaturality
import ClassicalFPP.RelativeProjectedBoundary
import ClassicalFPP.RationalExteriorPower
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.RationalComoduleExact

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct
open ClassicalFPP.RationalComodule TauCeti.Comodule

variable {B W U : Type*} [CommRing B] [Bialgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

local instance rationalChainsAddCommGroup (n : ℕ) : AddCommGroup (Chains W U n) :=
  TensorProduct.addCommGroup

variable (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U)

/-- The rational coaction on exterior chains is diagonal. -/
@[implicit_reducible] def rationalChainComodule (n : ℕ) : TauCeti.Comodule ℂ B (Chains W U n) :=
  letI := exteriorPowerComodule c n
  letI := d
  tensor ℂ B (⋀[ℂ]^n W) U

theorem atPoint_rationalChainComodule (p : B →ₐ[ℂ] ℂ) (n : ℕ) :
    atPoint p (rationalChainComodule c d n) = exteriorChainMap (atPoint p c) (atPoint p d) n := by
  apply chainMap_ext
  intro v u
  rw [exteriorChainMap_apply]
  change atPoint p (letI := exteriorPowerComodule c n; letI := d; tensor ℂ B (⋀[ℂ]^n W) U)
      (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u) = _
  rw [atPoint_tensor, exteriorPower_atPoint, exteriorPower.map_apply_ιMulti]
  rfl

variable (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W) (H : Submodule ℂ W)
  (hB : AlgebraicPointsSeparate B)
  (hg : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c (b x y) = b (atPoint p c x) (atPoint p c y))
  (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d (ρ x u) = ρ (atPoint p c x) (atPoint p d u))
  (hH : ∀ p : B →ₐ[ℂ] ℂ, H ≤ H.comap (atPoint p c))

variable (hsk : ∀ x y, b y x = -b x y) in
include hB hg hf hsk in
/-- A bracket and coefficient action compatible with the rational group action
give a colinear boundary on exterior chains. -/
theorem exteriorBoundary_colinear (n : ℕ) :
    (boundary ρ b n).rTensor B ∘ₗ (rationalChainComodule c d (n + 1)).coact =
      (rationalChainComodule c d n).coact ∘ₗ boundary ρ b n := by
  apply colinear_of_algebraicPoints hB
  intro p v
  rw [atPoint_rationalChainComodule, atPoint_rationalChainComodule]
  exact (LinearMap.congr_fun (exteriorChainMap_boundary ρ b ρ b (atPoint p c) (atPoint p d)
    (hg p) (hf p) hsk hsk n) v).symm

include hg hf in
/-- The projected bracket and coefficient action are equivariant for an equivariant section. -/
theorem projectedAction_atPoint {A : Type*} [AddCommGroup A] [Module ℂ A]
    (a : TauCeti.Comodule ℂ B A) (q : W →ₗ[ℂ] A) (s : A →ₗ[ℂ] W)
    (hq : (q.rTensor B).comp c.coact = a.coact.comp q)
    (hs : (s.rTensor B).comp a.coact = c.coact.comp s)
    (p : B →ₐ[ℂ] ℂ) :
    (∀ x y, atPoint p a (projectedBracket q s b x y) =
      projectedBracket q s b (atPoint p a x) (atPoint p a y)) ∧
    (∀ x u, atPoint p d ((ρ.comp s) x u) = (ρ.comp s) (atPoint p a x) (atPoint p d u)) := by
  constructor
  · intro x y
    change atPoint p a (q (b (s x) (s y))) = q (b (s (atPoint p a x)) (s (atPoint p a y)))
    rw [atPoint_natural (c := c) (d := a) p q hq, hg p,
      ← atPoint_natural (c := a) (d := c) p s hs, ← atPoint_natural (c := a) (d := c) p s hs]
  · intro x u
    change atPoint p d (ρ (s x) u) = ρ (s (atPoint p a x)) (atPoint p d u)
    rw [hf p, ← atPoint_natural (c := a) (d := c) p s hs]

/-- The relative relations form a rational subcomodule under the compatible compact action. -/
abbrev rationalRelativeRelations (n : ℕ) :
    letI := rationalChainComodule c d n
    TauCeti.Subcomodule ℂ B (Chains W U n) :=
  subcomoduleOfAlgebraicPoints hB (rationalChainComodule c d n) (relativeChainRelations ρ b H n)
    (fun p _ hv ↦ by
      rw [atPoint_rationalChainComodule]
      exact exteriorChainMap_respects_relativeRelations ρ b ρ b (atPoint p c) (atPoint p d)
        (hg p) (hf p) H H (hH p) n hv)

/-- The compact coaction descends to the relative Lie algebra chains. -/
@[implicit_reducible] def rationalRelativeChainComodule (n : ℕ) :
    TauCeti.Comodule ℂ B (RelativeChains ρ b H n) :=
  letI := rationalChainComodule c d n
  RationalComodule.quotient (rationalRelativeRelations c d ρ b H hB hg hf hH n)

theorem atPoint_rationalRelativeChainComodule (p : B →ₐ[ℂ] ℂ) (n : ℕ) :
    atPoint p (rationalRelativeChainComodule c d ρ b H hB hg hf hH n) =
      mapRelativeChains ρ b ρ b (atPoint p c) (atPoint p d) (hg p) (hf p) H H (hH p) n := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (relativeChainRelations ρ b H n).mkQ_surjective x
  let _ := rationalChainComodule c d n
  let R := rationalRelativeRelations c d ρ b H hB hg hf hH n
  let q := (relativeChainRelations ρ b H n).mkQ
  let _ := RationalComodule.quotient R
  have e := atPoint_natural (c := rationalChainComodule c d n)
    (d := rationalRelativeChainComodule c d ρ b H hB hg hf hH n) p q
    (RationalComodule.quotientMap R).map_coact v
  rw [mapRelativeChains_mkQ]
  change atPoint p (rationalRelativeChainComodule c d ρ b H hB hg hf hH n) (q v) =
    q (exteriorChainMap (atPoint p c) (atPoint p d) n v)
  rw [e, atPoint_rationalChainComodule]

variable (hsk : ∀ x y, b y x = -b x y)
  (hρ : ∀ x y u, ρ x (ρ y u) = ρ (b x y) u + ρ y (ρ x u))
  (hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))

/-- The relative boundary is a morphism for the rational compact coactions. -/
theorem relativeBoundary_colinear (n : ℕ) :
    (relativeBoundary ρ b H hsk hρ hb n).rTensor B ∘ₗ
      (rationalRelativeChainComodule c d ρ b H hB hg hf hH (n + 1)).coact =
        (rationalRelativeChainComodule c d ρ b H hB hg hf hH n).coact ∘ₗ
          relativeBoundary ρ b H hsk hρ hb n := by
  apply colinear_of_algebraicPoints hB
  intro p v
  rw [atPoint_rationalRelativeChainComodule, atPoint_rationalRelativeChainComodule]
  exact (LinearMap.congr_fun (relativeBoundary_natural ρ b ρ b (atPoint p c) (atPoint p d)
    (hg p) (hf p) hsk hsk H H (hH p) hρ hb hρ hb n) v).symm

end ClassicalFPP.LieCochain
