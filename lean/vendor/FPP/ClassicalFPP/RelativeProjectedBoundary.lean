import ClassicalFPP.RelativeLieChainNaturality

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {W A U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup U] [Module ℂ U]

local instance projectedChainsAddCommGroup (n : ℕ) : AddCommGroup (Chains W U n) := TensorProduct.addCommGroup

variable (p : W →ₗ[ℂ] A) (s : A →ₗ[ℂ] W) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)

/-- The bracket on a complement obtained by lifting both arguments and projecting the bracket. -/
def projectedBracket : A →ₗ[ℂ] A →ₗ[ℂ] A := (b.compl₁₂ s s).compr₂ p

theorem projectedBracket_skew (hsk : ∀ x y, b y x = -b x y) (x y : A) :
    projectedBracket p s b y x = -projectedBracket p s b x y := by
  change p (b (s y) (s x)) = -p (b (s x) (s y))
  rw [hsk, map_neg]

variable (ρ : W →ₗ[ℂ] Module.End ℂ U) (hsk : ∀ x y, b y x = -b x y)
  (hps : ∀ x, p (s x) = x)

include hsk hps in
/-- A cochain pulled back from the complement has the projected differential on lifted arguments. -/
theorem differential_projected_apply (n : ℕ) (f : Cochain A U n) (v : Fin (n + 1) → A) :
    differential ρ b n (f.compLinearMap p) (fun i ↦ s (v i)) =
      differential (ρ.comp s) (projectedBracket p s b) n f v := by
  have ha : actionDifferential ρ (f.compLinearMap p) (fun i ↦ s (v i)) =
      actionDifferential (ρ.comp s) f v := by
    simp only [actionDifferential_apply, AlternatingMap.compLinearMap_apply, LinearMap.comp_apply,
      Fin.removeNth, hps]
    rfl
  cases n with
  | zero => exact ha
  | succ n =>
    simp only [differential, LinearMap.sub_apply, AlternatingMap.sub_apply, ha]
    have hproj (x y : A) : p (b (s x) (s y)) = projectedBracket p s b x y := rfl
    simp only [bracketDifferential_apply _ hsk, bracketDifferential_apply _ (projectedBracket_skew p s b hsk),
      AlternatingMap.compLinearMap_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    funext k
    exact Fin.cases (hproj _ _) (fun _ ↦ hps _) k

include hsk hps in
/-- The exterior boundary on the complement is obtained by lifting the chain, taking
the original boundary, and projecting the exterior factor. -/
theorem boundary_projected (n : ℕ) :
    (exteriorChainMap p LinearMap.id n).comp
      ((boundary ρ b n).comp (exteriorChainMap s LinearMap.id (n + 1))) =
      boundary (ρ.comp s) (projectedBracket p s b) n := by
  let F : Chains W U n →ₗ[ℂ] Chains A U n := exteriorChainMap p LinearMap.id n
  have hF : cochainOfMap F = (universalCochain n (W := A) (U := U)).compLinearMap p := by
    apply AlternatingMap.ext
    intro v
    apply LinearMap.ext
    intro u
    simp only [cochainOfMap_apply, F, exteriorChainMap_apply, LinearMap.id_apply,
      AlternatingMap.compLinearMap_apply]
  apply chainMap_ext
  intro v u
  have h := congrArg (fun f : Cochain W (U →ₗ[ℂ] Chains A U n) (n + 1) ↦ f (fun i ↦ s (v i)) u)
    (cochainOfMap_boundary ρ b hsk F)
  simp only [hF, cochainOfMap_apply, LinearMap.comp_apply] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, exteriorChainMap_apply, LinearMap.id_apply, h, boundary_apply]
  have hρ : (dualCoefficientAction (E := Chains A U n) ρ).comp s =
      dualCoefficientAction (ρ.comp s) := rfl
  rw [← hρ]
  exact congrArg (fun f : U →ₗ[ℂ] Chains A U n ↦ f u) (differential_projected_apply p s b
    (dualCoefficientAction ρ) hsk hps n (universalCochain n) v)

end ClassicalFPP.LieCochain
