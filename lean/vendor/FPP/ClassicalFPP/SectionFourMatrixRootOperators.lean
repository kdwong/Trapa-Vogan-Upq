import ClassicalFPP.SectionFourMatrixBorel
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.LocallyNilpotentWeightReflection
import LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.EnvelopingLocalNilpotence
import TauCeti.Algebra.Lie.Sl2.Basic
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

@[simp] theorem matrixDiagonalCoordinates_apply (H : matrixDiagonalLie n) (i : Fin n) :
    matrixDiagonalCoordinates n H i = H.val i i := rfl

@[simp] theorem matrixDiagonalCoordinates_parameter (a : Fin n → ℂ) :
    matrixDiagonalCoordinates n (matrixDiagonalParameter n a) = a :=
  (matrixDiagonalCoordinates n).apply_symm_apply a

def matrixDiagonalEntry (i : Fin n) : Module.Dual ℂ (matrixDiagonalLie n) :=
  (LinearMap.proj i).comp (matrixDiagonalCoordinates n).toLinearMap

def matrixDiagonalDifference (i j : Fin n) : Module.Dual ℂ (matrixDiagonalLie n) :=
  matrixDiagonalEntry n i - matrixDiagonalEntry n j

@[simp] theorem matrixDiagonalDifference_apply (i j : Fin n) (H : matrixDiagonalLie n) :
    matrixDiagonalDifference n i j H = H.val i i - H.val j j := rfl

def matrixCoroot (i j : Fin n) : matrixDiagonalLie n :=
  matrixDiagonalParameter n (Pi.single i 1 - Pi.single j 1)

theorem matrixCoroot_coe (i j : Fin n) :
    (matrixCoroot n i j : M) = Matrix.single i i 1 - Matrix.single j j 1 := by
  change Matrix.diagonal (fun k ↦ (Pi.single i (1 : ℂ) : Fin n → ℂ) k -
    (Pi.single j (1 : ℂ) : Fin n → ℂ) k) = _
  rw [← Matrix.diagonal_sub, Matrix.diagonal_single, Matrix.diagonal_single]

theorem matrixDiagonalDifference_coroot (i j : Fin n) (hij : i ≠ j) :
    matrixDiagonalDifference n i j (matrixCoroot n i j) = 2 := by
  change matrixDiagonalCoordinates n (matrixCoroot n i j) i -
    matrixDiagonalCoordinates n (matrixCoroot n i j) j = 2
  rw [matrixCoroot, matrixDiagonalCoordinates_parameter]
  norm_num [Pi.single_apply, hij, hij.symm]

theorem matrixDiagonal_lie_single (H : matrixDiagonalLie n) (i j : Fin n) :
    ⁅(H : M), Matrix.single i j (1 : ℂ)⁆ =
      matrixDiagonalDifference n i j H • Matrix.single i j (1 : ℂ) := by
  let a := H.val.diag
  have hH : H.val = Matrix.diagonal a := H.property.diagonal_diag.symm
  rw [hH]
  ext k l
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp only [mul_one, one_mul]
    rfl
  all_goals simp

theorem matrixSingle_ad_nilpotent (i j : Fin n) (hij : i ≠ j) :
    IsNilpotent (LieAlgebra.ad ℂ M (Matrix.single i j 1)) := by
  apply LieAlgebra.ad_nilpotent_of_nilpotent
  refine ⟨2, ?_⟩
  rw [pow_two]
  exact Matrix.single_mul_single_of_ne (1 : ℂ) i j i hij.symm (1 : ℂ)

def matrixDiagonalPermute (π : Equiv.Perm (Fin n)) :
    matrixDiagonalLie n →ₗ[ℂ] matrixDiagonalLie n :=
  (matrixDiagonalCoordinates n).symm.toLinearMap.comp
    ((LinearMap.pi fun i ↦ LinearMap.proj (π.symm i)).comp
      (matrixDiagonalCoordinates n).toLinearMap)

@[simp] theorem matrixDiagonalPermute_coordinates (π : Equiv.Perm (Fin n))
    (H : matrixDiagonalLie n) :
    matrixDiagonalCoordinates n (matrixDiagonalPermute n π H) =
      fun i ↦ H.val (π.symm i) (π.symm i) :=
  (matrixDiagonalCoordinates n).apply_symm_apply _

@[simp] theorem matrixDiagonalPermute_diagonal (π : Equiv.Perm (Fin n))
    (H : matrixDiagonalLie n) (i : Fin n) :
    (matrixDiagonalPermute n π H).val i i = H.val (π.symm i) (π.symm i) :=
  (matrixDiagonalCoordinates_apply n _ i).symm.trans
    (congrFun (matrixDiagonalPermute_coordinates n π H) i)

theorem matrixDiagonalPermute_one : matrixDiagonalPermute n 1 = LinearMap.id := by
  apply LinearMap.ext
  intro H
  apply (matrixDiagonalCoordinates n).injective
  funext i
  simp only [matrixDiagonalCoordinates_apply, matrixDiagonalPermute_diagonal, LinearMap.id_apply]
  rfl

theorem matrixDiagonalPermute_mul (π σ : Equiv.Perm (Fin n)) :
    matrixDiagonalPermute n (π * σ) =
      (matrixDiagonalPermute n π).comp (matrixDiagonalPermute n σ) := by
  apply LinearMap.ext
  intro H
  apply (matrixDiagonalCoordinates n).injective
  funext i
  simp only [matrixDiagonalCoordinates_apply, LinearMap.comp_apply, matrixDiagonalPermute_diagonal]
  rfl

theorem matrixDiagonalPermute_swap (i j : Fin n) (hij : i ≠ j) (H : matrixDiagonalLie n) :
    matrixDiagonalPermute n (Equiv.swap i j) H =
      H - matrixDiagonalDifference n i j H • matrixCoroot n i j := by
  apply (matrixDiagonalCoordinates n).injective
  simp only [map_sub, map_smul, matrixDiagonalPermute_coordinates,
    matrixCoroot, matrixDiagonalCoordinates_parameter]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, matrixDiagonalCoordinates_apply,
    matrixDiagonalDifference_apply]
  change H.val ((Equiv.swap i j).symm k) ((Equiv.swap i j).symm k) =
    H.val k k - (H.val i i - H.val j j) * ((Pi.single i 1 - Pi.single j 1) : Fin n → ℂ) k
  by_cases hi : k = i
  · subst k
    simp [hij, hij.symm, Equiv.swap_apply_left, Pi.single_apply]
  by_cases hj : k = j
  · subst k
    simp [hij, hij.symm, Equiv.swap_apply_right, Pi.single_apply]
  · simp [Equiv.swap_apply_of_ne_of_ne hi hj, Pi.single_apply, hi, hj,
      Ne.symm hi, Ne.symm hj]

variable {n}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (Matrix (Fin n) (Fin n) ℂ) V]
  [LieModule ℂ (Matrix (Fin n) (Fin n) ℂ) V]

/-- Local nilpotence of a pair of opposite matrix root operators reflects
every occurring diagonal weight by the corresponding coordinate swap. -/
theorem matrix_weight_reflection (i j : Fin n) (hij : i ≠ j)
    (hE : ∀ v : V, ∃ k : ℕ, (toEnd ℂ M V (Matrix.single i j 1) ^ k) v = 0)
    (hF : ∀ v : V, ∃ k : ℕ, (toEnd ℂ M V (Matrix.single j i 1) ^ k) v = 0)
    (ξ : Module.Dual ℂ (matrixDiagonalLie n)) (v : V) (hv : v ≠ 0)
    (hξ : ∀ H : matrixDiagonalLie n, ⁅(H : M), v⁆ = ξ H • v) :
    ∃ w : V, w ≠ 0 ∧ ∀ H : matrixDiagonalLie n,
      ⁅(H : M), w⁆ = (ξ.comp (matrixDiagonalPermute n (Equiv.swap i j))) H • w := by
  have ht : IsSl2Triple (matrixCoroot n i j : M) (Matrix.single i j 1) (Matrix.single j i 1) := by
    rw [matrixCoroot_coe]
    exact TauCeti.isSl2Triple_matrix_single i j hij
  obtain ⟨w, hw, hwξ⟩ := exists_reflected_weight_of_locallyNilpotent_root_operators
    (matrixDiagonalLie n) (matrixCoroot n i j) _ _ ht (matrixDiagonalDifference n i j) ξ
    (matrixDiagonalDifference_coroot n i j hij) (fun H ↦ matrixDiagonal_lie_single n H i j)
    (fun H ↦ by
      rw [matrixDiagonal_lie_single]
      change (H.val j j - H.val i i) • _ = -(H.val i i - H.val j j) • _
      rw [neg_sub]) hE hF v hv hξ
  refine ⟨w, hw, fun H ↦ (hwξ H).trans ?_⟩
  congr 1
  rw [LinearMap.comp_apply, matrixDiagonalPermute_swap n i j hij H, map_sub, map_smul]
  change ξ H - ξ (matrixCoroot n i j) * matrixDiagonalDifference n i j H =
    ξ H - matrixDiagonalDifference n i j H * ξ (matrixCoroot n i j)
  rw [mul_comm (ξ (matrixCoroot n i j))]

section Permutations

variable {r : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) W]
  [LieModule ℂ (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) W]

/-- Opposite locally nilpotent simple matrix operators make the entire
diagonal weight set invariant under every coordinate permutation. -/
theorem matrix_weight_permutation
    (hN : ∀ a : Fin r,
      (∀ v : W, ∃ k : ℕ, (toEnd ℂ (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) W
        (Matrix.single a.castSucc a.succ 1) ^ k) v = 0) ∧
      (∀ v : W, ∃ k : ℕ, (toEnd ℂ (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) W
        (Matrix.single a.succ a.castSucc 1) ^ k) v = 0))
    (π : Equiv.Perm (Fin (r + 1)))
    (ξ : Module.Dual ℂ (matrixDiagonalLie (r + 1))) (v : W) (hv : v ≠ 0)
    (hξ : ∀ H : matrixDiagonalLie (r + 1),
      ⁅(H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ), v⁆ = ξ H • v) :
    ∃ w : W, w ≠ 0 ∧ ∀ H : matrixDiagonalLie (r + 1),
      ⁅(H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ), w⁆ =
        (ξ.comp (matrixDiagonalPermute (r + 1) π)) H • w := by
  let Occurs (η : Module.Dual ℂ (matrixDiagonalLie (r + 1))) : Prop :=
    ∃ w : W, w ≠ 0 ∧ ∀ H : matrixDiagonalLie (r + 1),
      ⁅(H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ), w⁆ = η H • w
  let S : Submonoid (Equiv.Perm (Fin (r + 1))) :=
    { carrier := {τ | ∀ η, Occurs η → Occurs (η.comp (matrixDiagonalPermute (r + 1) τ))}
      one_mem' := by
        intro η hη
        simpa only [matrixDiagonalPermute_one, LinearMap.comp_id] using hη
      mul_mem' := by
        intro τ σ hτ hσ η hη
        simpa only [matrixDiagonalPermute_mul, LinearMap.comp_assoc] using hσ _ (hτ η hη) }
  have hS : Set.range (fun a : Fin r ↦ Equiv.swap a.castSucc a.succ) ⊆ S := by
    rintro _ ⟨a, rfl⟩ η ⟨z, hz, hzη⟩
    exact matrix_weight_reflection a.castSucc a.succ a.castSucc_lt_succ.ne
      (hN a).1 (hN a).2 η z hz hzη
  have hclosure := Submonoid.closure_le.mpr hS
  have hπ : π ∈ S := hclosure (by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ r]
    trivial)
  exact hπ ξ ⟨v, hv, hξ⟩

end Permutations

end ClassicalFPP.SectionFour
