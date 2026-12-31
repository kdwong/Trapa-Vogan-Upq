import ClassicalFPP.SectionFourMatrixPermutationCenter
import Upq.Aq.NormalizedCenter

/-! # Computation of a central character by a linear functional -/

noncomputable section
section
open ClassicalFPP ClassicalFPP.ParabolicPBW
open scoped Classical
namespace Upq.Aq.Central
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
open ClassicalFPP.SectionFour
variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
open Langlands.RealCoveringGroups
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

/-- The normalized highest row corresponding to the integral row. -/
def highest (f : Fin n → ℤ) (i : Fin n) : ℂ := parameter f i - matrixStandardRho n i

theorem highest_eq (f : Fin n → ℤ) (i : Fin n) :
    highest n f i = (f i : ℂ) + 1 - n + i.val := by
  unfold highest parameter matrixStandardRho
  push_cast
  ring

private theorem diagonal_decompose (H : matrixDiagonalLie n) :
    H.val = ∑ i, H.val i i • Matrix.single i i (1 : ℂ) := by
  simp only [Matrix.smul_single,smul_eq_mul,mul_one,Matrix.sum_single_eq_diagonal]
  exact (Matrix.IsDiag.diagonal_diag H.property).symm

/-- A functional with the indicated diagonal eigenvalues which kills
the strictly lower operators evaluates the entire enveloping centre. -/
theorem matrix_coefficient {V : Type} [AddCommGroup V] [Module ℂ V]
    (d : M →ₗ⁅ℂ⁆ Module.End ℂ V) (F : V →ₗ[ℂ] ℂ) (f : Fin n → ℤ)
    (hl : ∀ i j : Fin n, j < i → ∀ v, F (d (Matrix.single i j (1 : ℂ)) v) = 0)
    (hd : ∀ i : Fin n, ∀ v, F (d (Matrix.single i i (1 : ℂ)) v) = highest n f i * F v)
    (z : Subalgebra.center ℂ (U M)) (v : V) :
    F (lift d z.val v) = character f z * F v := by
  have hl' (x : matrixLowerStrictLie n) (v : V) : F (d x.val v) = 0 := by
    let B := matrixLowerBasis n
    rw [← B.sum_repr x]
    change F (d ((matrixLowerStrictLie n).incl.toLinearMap (∑ i, B.repr x i • B i)) v) = _
    rw [map_sum,map_sum,LinearMap.sum_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,map_smul,LinearMap.smul_apply,map_smul]
    change _ • F (d (matrixLowerBasis n i).val v) = _
    rw [matrixLowerBasis_single,hl _ _ i.property,smul_zero]
  have hd' (x : matrixDiagonalLie n) (v : V) :
      F (d x.val v) = matrixCartanLieCharacter n (highest n f) x • F v := by
    change F (d x.val v) = (∑ i, highest n f i * x.val i i) * F v
    conv in d x.val => rw [diagonal_decompose]
    rw [map_sum,LinearMap.sum_apply,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul]
    change _ * F (d (Matrix.single i i (1 : ℂ)) v) = _
    rw [hd,mul_left_comm,mul_assoc]
  have he := enveloping_evaluation_of_positive_congruence
    (matrixDiagonalLie n) (matrixLowerStrictLie n) d F (matrixCartanLieCharacter n (highest n f))
    hl' hd' z.val (lowerCartanProjection n z) (lowerCartanProjection_spec n z) v
  exact he

theorem coefficient (F : U M →ₗ[ℂ] ℂ) (f : Fin n → ℤ) (h₁ : F 1 = 1)
    (hl : ∀ i j : Fin n, j < i → ∀ v, F (ι (Matrix.single i j (1 : ℂ)) * v) = 0)
    (hd : ∀ i : Fin n, ∀ v, F (ι (Matrix.single i i (1 : ℂ)) * v) = highest n f i * F v)
    (z : Subalgebra.center ℂ (U M)) :
    F z.val = character f z := by
  let A := Algebra.lmul ℂ (U M)
  let d := A.toLieHom.comp (ι : M →ₗ⁅ℂ⁆ U M)
  have hA : lift d = A := ((UniversalEnvelopingAlgebra.lift_unique ℂ d A).mp rfl).symm
  have he := matrix_coefficient n d F f hl hd z 1
  rw [hA,h₁,mul_one] at he
  change F (z.val * 1) = _ at he
  rwa [mul_one] at he

section
/-! ## Evaluation in a specified order of the diagonal coordinates -/

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] (E : g ≃ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ)

def place (σ : Equiv.Perm (Fin n)) : M →ₗ⁅ℂ⁆ g :=
  E.symm.toLieHom.comp (Matrix.reindexLieEquiv σ).toLieHom

theorem place_unit (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    place n E σ (Matrix.single i j 1) = E.symm (Matrix.single (σ i) (σ j) 1) := by
  change E.symm (Matrix.reindexLieEquiv (R := ℂ) σ _) = _
  rw [Matrix.reindexLieEquiv_apply,Matrix.reindex_apply,Matrix.submatrix_single_equiv]
  rfl

theorem place_center (σ : Equiv.Perm (Fin n)) (z : Subalgebra.center ℂ (U g)) :
    inc (place n E σ) (envelopingCenterMapOfLieEquiv E z).val = z.val := by
  rw [place,TauCeti.UniversalEnvelopingAlgebra.map_comp,AlgHom.comp_apply,
    matrixPermutation_envelopingCenter_fixed]
  exact (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ E).symm_apply_apply z.val

theorem reordered (F : U g →ₗ[ℂ] ℂ) (σ : Equiv.Perm (Fin n)) (f : Fin n → ℤ)
    (h₁ : F 1 = 1)
    (hl : ∀ i j : Fin n, j < i → ∀ v, F (ι (E.symm (Matrix.single (σ i) (σ j) 1)) * v) = 0)
    (hd : ∀ i : Fin n, ∀ v, F (ι (E.symm (Matrix.single (σ i) (σ i) 1)) * v) = highest n f i * F v)
    (z : Subalgebra.center ℂ (U g)) :
    F z.val = character f (envelopingCenterMapOfLieEquiv E z) := by
  let φ := inc (place n E σ)
  let T := F.comp φ.toLinearMap
  have he (i j : Fin n) (v : U M) :
      T (ι (Matrix.single i j (1 : ℂ)) * v) =
        F (ι (E.symm (Matrix.single (σ i) (σ j) 1)) * φ v) := by
    change F (φ (_ * v)) = _
    rw [map_mul,TauCeti.UniversalEnvelopingAlgebra.map_ι,place_unit]
  refine Eq.trans (congrArg F (place_center n E σ z).symm) (coefficient n T f ?_ ?_ ?_ _)
  · change F (φ 1) = _
    rw [map_one,h₁]
  · intro i j h v
    rw [he,hl i j h]
  intro i v
  rw [he,hd]
  rfl
end

end Upq.Aq.Central
end

section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open Langlands.RealCoveringGroups CategoryTheory
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
namespace Parabolic
variable (P : Parabolic G J)

section
/-! ## Evaluation on the relative projection -/

open Central

theorem project_mul {i j : Fin (p+q)} (h : P.layout.block i ≤ P.layout.block j) (v : U G.g) :
    P.centralSplit.π (ι (G.coords.lie.symm (Matrix.single i j 1)) * v) =
      ι (P.N.projection (P.root h)) * P.centralSplit.π v := by
  have he : inc P.N.parabolic.incl (ι (P.root h)) =
      ι (G.coords.lie.symm (Matrix.single i j 1)) :=
    TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ _ _
  rw [← he,ParabolicPBW.projection_left,TauCeti.UniversalEnvelopingAlgebra.map_ι]
  rfl

/-- The functional on the Levi enveloping algebra need only compute
the action of its center. The ordered roots determine the ambient row. -/
theorem spectrum_by_functional (Z : Representations.{0} P.pair)
    {X : Representations.{0} G.pair} {j : ℕ} (e : X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z)
    (μ : U P.levi →ₗ[ℂ] ℂ) (h₁ : μ 1 = 1)
    (hc : ∀ (a : Subalgebra.center ℂ (U P.levi)) (v : Z.V),
      lift (P.normalized Z) a.val v = μ a.val • v)
    (σ : Equiv.Perm (Fin (p+q))) (hs : Antitone (P.layout.block ∘ σ))
    (f : Fin (p+q) → ℤ)
    (hl : ∀ i j : Fin (p+q), j < i → ∀ h : P.layout.block (σ i) = P.layout.block (σ j),
      ∀ v, μ (ι (P.N.projection (P.root h.le)) * v) = 0)
    (hd : ∀ i : Fin (p+q), ∀ v,
      μ (ι (P.N.projection (P.root (i := σ i) le_rfl)) * v) = highest _ f i * μ v) :
    Spectrum G X (List.ofFn f) := by
  apply P.spectrum_of_levi Z e f
  intro z v
  refine (hc (P.centralSplit.centralProjection z) v).trans ?_
  have he := reordered _ G.coords.lie (μ.comp P.centralSplit.π) σ f
    (by rw [LinearMap.comp_apply,ParabolicPBW.projection_one,h₁])
    (by
      intro a b h w
      rw [LinearMap.comp_apply,P.project_mul (hs h.le)]
      rcases lt_or_eq_of_le (hs h.le) with lt|eq
      · rw [P.project_zero lt,map_zero,zero_mul,map_zero]
      exact hl _ _ h eq _)
    (by
      intro a w
      rw [LinearMap.comp_apply,P.project_mul le_rfl]
      exact hd a _) z
  exact congrArg (· • v) he
end

/-! ## The sum of the inducing and normalizing differentials -/

def plus {g : Type} [LieRing g] [LieAlgebra ℂ g] (a b : g →ₗ⁅ℂ⁆ ℂ) :
    g →ₗ⁅ℂ⁆ ℂ where
  toLinearMap := a.toLinearMap + b.toLinearMap
  map_lie' := by
    intro x y
    change a ⁅x,y⁆ + b ⁅x,y⁆ = ⁅a x + b x,a y + b y⁆
    rw [a.map_lie,b.map_lie]
    simp [LieRing.of_associative_ring_bracket,mul_comm]

def scalarTwist : P.levi →ₗ⁅ℂ⁆ ℂ :=
  plus (P.realized.char.differential.comp P.toDiagonal)
    (P.N.determinant.differential.comp P.into)

theorem scalarTwist_eq (x : P.levi) :
    P.scalarTwist x = P.layout.traces (G.coords.lie x.val) +
      P.N.determinant.differential (P.into x) := by
  change P.realized.char.differential (P.toDiagonal x) + _ = _
  rw [P.realized.char_differential]
  rfl

theorem scalarTwist_root {i j : Fin (p+q)} (h : P.layout.block i = P.layout.block j) :
    P.scalarTwist (P.N.projection (P.root h.le)) = if i = j then (P.weight i : ℂ) else 0 := by
  rw [P.scalarTwist_eq,P.det_project,P.root_weight h]

theorem normalized_line {Z : Representations.{0} P.pair} (hZ : P.character Z)
    (a : U P.levi) (v : Z.V) :
    lift (P.normalized Z) a v = lift P.scalarTwist a • v := by
  refine Langlands.HarishChandra.intertwines_of_generators (lift (P.normalized Z))
    ((Algebra.ofId ℂ (Module.End ℂ Z.V)).comp (lift P.scalarTwist)) LinearMap.id ?_ a v
  intro x w
  change lift (P.normalized Z) (ι x) w = lift P.scalarTwist (ι x) • w
  rw [UniversalEnvelopingAlgebra.lift_ι_apply,UniversalEnvelopingAlgebra.lift_ι_apply,
    P.normalized_apply,hZ.2.1,P.scalarTwist_eq,add_smul]

theorem spectrum_line {Z : Representations.{0} P.pair} (hZ : P.character Z)
    {X : Representations.{0} G.pair} {j : ℕ} (e : X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z)
    (σ : Equiv.Perm (Fin (p+q))) (hs : Antitone (P.layout.block ∘ σ))
    (f : Fin (p+q) → ℤ) (hf : ∀ i, f i + 1 - (↑(p+q) : ℤ) + i.val = P.weight (σ i)) :
    Spectrum G X (List.ofFn f) := by
  refine P.spectrum_by_functional Z e (lift P.scalarTwist).toLinearMap
    (map_one (lift P.scalarTwist)) (fun a ↦ P.normalized_line hZ a.val) σ hs f ?_ ?_
  · intro i j hij h v
    rw [AlgHom.toLinearMap_apply,map_mul,UniversalEnvelopingAlgebra.lift_ι_apply,
      P.scalarTwist_root h,if_neg (σ.injective.ne hij.ne'),zero_mul]
  intro i v
  rw [AlgHom.toLinearMap_apply,map_mul,UniversalEnvelopingAlgebra.lift_ι_apply,
    P.scalarTwist_root rfl,if_pos rfl,Central.highest_eq,← hf]
  push_cast
  rfl

end Parabolic
end Upq.Aq
end

end
