import ClassicalFPP.PairHermitianDual
import ClassicalFPP.PairCategory

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule
open scoped ComplexConjugate

namespace ClassicalFPP.Representations

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "D" => fun X ↦ restrictedHermitianDual X γ hB hP
local notation "ev" => fun X ↦ restrictedHermitianEvaluation X γ hB hP
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

variable {X Y : Representations.{u} P} (f : X ⟶ restrictedHermitianDual Y γ hB hP)

private def fullHermitianTranspose : Y.V →ₗ[ℂ] FullHermitianDual X.V where
  toFun y :=
    { toFun := fun x ↦ conj (ev Y (linearMap f x) y)
      map_add' := fun x z ↦ by simp only [map_add, LinearMap.add_apply]
      map_smul' := fun c x ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul] }
  map_add' y z := LinearMap.ext fun x ↦ by
    change conj (ev Y (linearMap f x) (y + z)) = _
    simp only [map_add, LinearMap.add_apply]
    rfl
  map_smul' c y := LinearMap.ext fun x ↦ by
    change conj (ev Y (linearMap f x) (c • y)) =
      c • conj (ev Y (linearMap f x) y)
    simp [map_smulₛₗ, smul_eq_mul]

private theorem transpose_atPoint (p : Points) (y : Y.V) (x : X.V) :
    fullHermitianTranspose γ hB hP f (atPoint p.ofConv Y.coaction y) x =
      fullHermitianTranspose γ hB hP f y
        (atPoint (γ.coordinate.point p⁻¹).ofConv X.coaction x) := by
  let q := γ.coordinate.point p⁻¹
  have e : atPoint q.ofConv (D Y).coaction (linearMap f x) =
      linearMap f (atPoint q.ofConv X.coaction x) :=
    atPoint_natural q.ofConv (linearMap f) (morphism_intertwines f).2.symm x
  have eq : γ.coordinate.point q⁻¹ = p := by
    change γ.coordinate.point (γ.coordinate.point p⁻¹)⁻¹ = p
    rw [γ.coordinate.point_inv, γ.coordinate.point_involutive p⁻¹, inv_inv]
  change conj (ev Y (linearMap f x) (atPoint p.ofConv Y.coaction y)) =
    conj (ev Y (linearMap f (atPoint q.ofConv X.coaction x)) y)
  rw [← e, restrictedHermitianDual_atPoint, eq]

private def transposeLift :
    letI := Y.coaction
    letI := (D X).coaction
    TauCeti.Comodule.Hom ℂ B Y.V (D X).V :=
  restrictedHermitianLift X γ hB Y.coaction hP (fullHermitianTranspose γ hB hP f)
    (transpose_atPoint γ hB hP f)

private theorem transposeLift_evaluation (y : Y.V) (x : X.V) :
    letI := Y.coaction
    letI := (D X).coaction
    ev X (transposeLift γ hB hP f y) x = conj (ev Y (linearMap f x) y) :=
  restrictedHermitianLift_evaluation X γ hB Y.coaction hP (fullHermitianTranspose γ hB hP f)
    (transpose_atPoint γ hB hP f) y x

/-- Conjugating a pairing and exchanging its arguments transposes a map to a rational Hermitian dual. -/
def restrictedHermitianTranspose : Y ⟶ D X := by
  letI := Y.coaction
  letI := (D X).coaction
  let F := transposeLift γ hB hP f
  refine ofMap F.toLinearMap ⟨?_, F.map_coact.symm⟩
  intro a y
  apply restrictedHermitianEvaluation_injective X γ hB hP
  apply LinearMap.ext
  intro x
  change ev X (F (Y.action a y)) x = ev X ((D X).action a (F y)) x
  have he := (morphism_intertwines f).1 (γ.lie a) x
  have h := restrictedHermitianDual_action_apply Y γ hB hP (γ.lie a) (linearMap f x) y
  rw [γ.involutive a] at h
  have ht : ev Y (linearMap f (X.action (γ.lie a) x)) y = -ev Y (linearMap f x) (Y.action a y) :=
    (congrArg (fun z : (D Y).V ↦ ev Y z y) he).trans h
  calc
    _ = conj (ev Y (linearMap f x) (Y.action a y)) := transposeLift_evaluation γ hB hP f _ _
    _ = -conj (ev Y (linearMap f (X.action (γ.lie a) x)) y) := by rw [ht, map_neg, neg_neg]
    _ = -ev X (F y) (X.action (γ.lie a) x) :=
      congrArg Neg.neg (transposeLift_evaluation γ hB hP f _ _).symm
    _ = _ := (restrictedHermitianDual_action_apply X γ hB hP a (F y) x).symm

@[simp] theorem restrictedHermitianTranspose_evaluation (y : Y.V) (x : X.V) :
    ev X (linearMap (restrictedHermitianTranspose γ hB hP f) y) x = conj (ev Y (linearMap f x) y) :=
  transposeLift_evaluation γ hB hP f y x

theorem restrictedHermitianTranspose_involutive :
    restrictedHermitianTranspose γ hB hP (restrictedHermitianTranspose γ hB hP f) = f := by
  apply hom_ext
  apply LinearMap.ext
  intro x
  apply restrictedHermitianEvaluation_injective Y γ hB hP
  apply LinearMap.ext
  intro y
  rw [restrictedHermitianTranspose_evaluation, restrictedHermitianTranspose_evaluation, Complex.conj_conj]

/-- Hermitian transposition identifies the two equivariant Hom spaces of an invariant pairing. -/
def restrictedHermitianTransposeEquiv : (X ⟶ D Y) ≃ (Y ⟶ D X) where
  toFun := restrictedHermitianTranspose γ hB hP
  invFun := restrictedHermitianTranspose γ hB hP
  left_inv := restrictedHermitianTranspose_involutive γ hB hP
  right_inv := restrictedHermitianTranspose_involutive γ hB hP

end ClassicalFPP.Representations
