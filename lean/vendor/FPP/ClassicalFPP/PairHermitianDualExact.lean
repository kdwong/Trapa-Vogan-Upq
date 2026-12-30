import ClassicalFPP.PairHermitianDualFunctor
import ClassicalFPP.RestrictedDualExact
import ClassicalFPP.PairComplex
import Mathlib.CategoryTheory.Abelian.Exact

noncomputable section

open CategoryTheory TauCeti.Comodule WithConv ClassicalFPP.RationalComodule ClassicalFPP.CompactHecke

namespace ClassicalFPP.Representations

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "C" => fun X ↦ conjugateModule X γ hB
local notation "e" => fun X ↦ ConjugateSpace.of (Langlands.HarishChandra.GK.V X)
local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "ev" => fun X ↦ restrictedHermitianEvaluation X γ hB hP

@[simp] theorem restrictedHermitianDualFunctor_evaluation {X Y : Representations.{u} P}
    (f : X ⟶ Y) (t : ((D).obj (Opposite.op Y)).V) (v : X.V) :
    ev X (linearMap ((D).map f.op) t) v = ev Y t (linearMap f v) := by
  let R := restrictedDualEvaluation (C Y).coaction hB t
  exact (restrictedDualPairMap_evaluation hB hP (conjugatePairMap γ hB f) t (e X v)).trans
    (congrArg R (conjugatePairMap_apply γ hB f v))

instance restrictedHermitianDualFunctor_additive : (D).Additive where
  map_add := by
    intro X Y f g
    apply hom_ext
    apply LinearMap.ext
    intro t
    apply restrictedHermitianEvaluation_injective Y.unop γ hB hP
    apply LinearMap.ext
    intro v
    let s₁ : (restrictedHermitianDual Y.unop γ hB hP).V := linearMap ((D).map f.unop.op) t
    let s₂ : (restrictedHermitianDual Y.unop γ hB hP).V := linearMap ((D).map g.unop.op) t
    change ev Y.unop (linearMap ((D).map (f + g).unop.op) t) v = ev Y.unop (s₁ + s₂) v
    calc
      _ = ev X.unop t (linearMap (f + g).unop v) :=
        restrictedHermitianDualFunctor_evaluation γ hB hP _ t v
      _ = ev X.unop t (linearMap f.unop v) + ev X.unop t (linearMap g.unop v) := by
        rw [unop_add, linearMap_add, LinearMap.add_apply, map_add]
      _ = ev Y.unop s₁ v + ev Y.unop s₂ v :=
        congrArg₂ (· + ·) (restrictedHermitianDualFunctor_evaluation γ hB hP f.unop t v).symm
          (restrictedHermitianDualFunctor_evaluation γ hB hP g.unop t v).symm
      _ = _ := (LinearMap.congr_fun ((ev Y.unop).map_add s₁ s₂) v).symm

private theorem conjugatePairMap_exact (S : ShortComplex (Representations.{u} P)) (hS : S.Exact) :
    Function.Exact (linearMap (conjugatePairMap γ hB S.f)) (linearMap (conjugatePairMap γ hB S.g)) := by
  have he := LinearMap.exact_iff.mpr ((shortComplex_exact_iff_range S).mp hS).symm
  intro z
  obtain ⟨v, rfl⟩ := (e S.X₂).surjective z
  rw [conjugatePairMap_apply]
  constructor
  · intro hv
    have hv' : linearMap S.g v = 0 := (e S.X₃).injective (hv.trans ((e S.X₃).map_zero).symm)
    obtain ⟨w, hw⟩ := (he v).mp hv'
    refine ⟨e S.X₁ w, ?_⟩
    exact (conjugatePairMap_apply γ hB S.f w).trans (congrArg (e S.X₂) hw)
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (e S.X₁).surjective z
    have hw : linearMap S.f w = v :=
      (e S.X₂).injective ((conjugatePairMap_apply γ hB S.f w).symm.trans hz)
    exact (congrArg (e S.X₃) ((he v).mpr ⟨w, hw⟩)).trans (e S.X₃).map_zero

/-- A normalized left integral gives exactness of rational Hermitian duality. -/
theorem restrictedHermitianDualFunctor_map_exact
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)
    (S : ShortComplex (Representations.{u} P)ᵒᵖ) (hS : S.Exact) : (S.map D).Exact := by
  let T := S.unop
  have hT : T.Exact := (S.exact_unop_iff).mpr hS
  let X := C T.X₁
  let Y := C T.X₂
  let Z := C T.X₃
  let := X.coaction
  let := Y.coaction
  let := Z.coaction
  let f : Hom ℂ B X.V Y.V := toComoduleHom (morphism_intertwines (conjugatePairMap γ hB T.f))
  let g : Hom ℂ B Y.V Z.V := toComoduleHom (morphism_intertwines (conjugatePairMap γ hB T.g))
  have he : Function.Exact f g := conjugatePairMap_exact γ hB T hT
  apply shortComplex_exact_of_range
  exact (restrictedDualTranspose_exact X.coaction Y.coaction Z.coaction hB l hl h₁ f g he).linearMap_ker_eq.symm

/-- Exact rational Hermitian duality carries homology in the opposite category to homology. -/
theorem restrictedHermitianDualFunctor_preservesHomology
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1) :
    (D).PreservesHomology :=
  Functor.preservesHomology_of_map_exact D (restrictedHermitianDualFunctor_map_exact γ hB hP l hl h₁)

end ClassicalFPP.Representations
