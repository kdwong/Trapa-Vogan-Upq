import Upq.TensorCommutant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Infinitesimal invariance of matrix coefficients on tensor powers -/

noncomputable section
namespace Upq.Invariant
open Finset Matrix
open scoped Matrix
variable {α ι β : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Sum of the single-factor actions, linear in the Lie algebra element. -/
def delta (ι : Type) [Fintype ι] [DecidableEq ι] : Mat α →ₗ[ℂ] Mat (ι → α) where
  toFun := derivation ι
  map_add' A B := by
    ext x y
    simp only [derivation,Matrix.sum_apply,spot,box_update,Matrix.add_apply,add_mul,
      sum_add_distrib]
  map_smul' c A := by
    ext x y
    simp only [derivation,Matrix.sum_apply,spot,box_update,RingHom.id_apply,Matrix.smul_apply,
      smul_mul_assoc,smul_sum]

omit [Fintype α] in
theorem delta_one : delta ι (1 : Mat α) = Fintype.card ι • (1 : Mat (ι → α)) := by
  change (∑ i : ι, spot i (1 : Mat α)) = _
  have e (i : ι) : spot i (1 : Mat α) = 1 := by
    unfold spot
    convert box_one (ι := ι) (α := α) using 2
    exact Function.update_eq_self _ _
  simp [e]

private theorem box_deriv (X : ι → Mat α) (E : Mat α) (x y : ι → α) :
    HasDerivAt (fun t : ℂ ↦ box (fun i ↦ X i + t • (X i * E - E * X i)) x y)
      ((box X * derivation ι E - derivation ι E * box X) x y) 0 := by
  let B i := X i * E - E * X i
  have h : ∀ i ∈ (univ : Finset ι), HasDerivAt
      (fun t : ℂ ↦ (X i + t • B i) (x i) (y i)) (B i (x i) (y i)) 0 := by
    intro i _
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const (B i (x i) (y i))).const_add (X i (x i) (y i))
  convert HasDerivAt.fun_finsetProd h using 1 <;> try rfl
  simp only [derivation,Finset.mul_sum,Finset.sum_mul,Matrix.sub_apply,Matrix.sum_apply,
    mul_spot,spot_mul,box_update,zero_smul,add_zero,← sum_sub_distrib,B,smul_eq_mul,sub_mul,
    mul_comm]

def coefficient (L : β → ι → Mat α) : Mat (ι → α) →ₗ[ℂ] (β → ℂ) where
  toFun A z := trace (A * box (L z))
  map_add' A B := by funext z; simp [add_mul]
  map_smul' c A := by funext z; simp

variable {L : β → ι → Mat α}

theorem coeff_deriv (C : Mat (ι → α)) (E : Mat α) (z : β) (u : ℂ → β)
    (hu : ∀ t i, L (u t) i = L z i + t • (L z i * E - E * L z i)) :
    HasDerivAt (fun t ↦ coefficient L C (u t))
      (coefficient L (derivation ι E * C - C * derivation ι E) z) 0 := by
  let X := L z
  have hf (t : ℂ) : coefficient L C (u t) =
      trace (C * box (fun i ↦ X i + t • (X i * E - E * X i))) := by
    change trace (C * box (L (u t))) = _
    rw [show L (u t) = _ from funext (hu t)]
  have hd : coefficient L (derivation ι E * C - C * derivation ι E) z =
      trace (C * (box X * derivation ι E - derivation ι E * box X)) := by
    change trace ((derivation ι E * C - C * derivation ι E) * box X) = _
    rw [sub_mul,trace_sub,mul_sub,trace_sub,trace_mul_cycle' C,Matrix.mul_assoc,
      Matrix.mul_assoc]
  simp_rw [hf,hd]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply (M := C)]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (box_deriv X E j i).const_mul _

/-- Invariance on the parameter space lifts to a commuting coefficient.
Orthogonal projection removes precisely those coefficients whose
restrictions to the parameter space are zero. -/
theorem invariant_coefficient {D G : Set (Mat α)} (hD : Closed D)
    (hg : ∀ E ∈ G, Eᴴ ∈ G) (hgen : central D ≤ Submodule.span ℂ (insert 1 G))
    {f : β → ℂ} (hf : f ∈ LinearMap.range (coefficient L))
    (hi : ∀ E ∈ G, ∀ z, ∃ u : ℂ → β,
      (∀ t i, L (u t) i = L z i + t • (L z i * E - E * L z i)) ∧
      HasDerivAt (fun t ↦ f (u t)) 0 0) :
    ∃ C ∈ actions ι D, coefficient L C = f := by
  obtain ⟨A,rfl⟩ := hf
  let S := LinearMap.ker (coefficient L)
  obtain ⟨P,hp,_,ho⟩ := projection S
  let C := A - P A
  have he : coefficient L C = coefficient L A := by
    unfold C
    rw [map_sub,LinearMap.mem_ker.mp (hp A),sub_zero]
  refine ⟨C,schur_weyl hD _ ?_,he⟩
  have ht (E) (hE : E ∈ G) (B : Mat (ι → α)) (hb : B ∈ S) :
      derivation ι E * B - B * derivation ι E ∈ S := by
    apply LinearMap.mem_ker.mpr
    funext z
    obtain ⟨u,hu,_⟩ := hi E hE z
    have hd := coeff_deriv B E z u hu
    rw [LinearMap.mem_ker.mp hb] at hd
    exact hd.unique (hasDerivAt_const _ _)
  have hc (E) (hE : E ∈ G) : Commute C (derivation ι E) := by
    have hm : derivation ι E * C - C * derivation ι E ∈ S := by
      apply LinearMap.mem_ker.mpr
      funext z
      obtain ⟨u,hu,hd⟩ := hi E hE z
      rw [← he] at hd
      exact (coeff_deriv C E z u hu).unique hd
    apply Eq.symm
    apply sub_eq_zero.mp
    apply trace_separates S hm
    intro B hb
    have hz := ho A _ (ht Eᴴ (hg _ hE) B hb)
    change trace (_ * C) = 0 at hz
    rw [← derivation_adj,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,sub_mul,trace_sub,trace_mul_cycle (derivation ι E) Bᴴ C,trace_mul_cycle C (derivation ι E) Bᴴ] at hz
    rw [mul_sub,trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc]
    exact hz
  intro B hb
  change Commute C (delta ι B)
  have h := hgen hb
  clear hb
  induction h using Submodule.span_induction with
  | mem B h =>
    rcases h with rfl | h
    · rw [delta_one]; exact (Commute.one_right C).smul_right _
    exact hc _ h
  | zero => rw [map_zero]; exact Commute.zero_right _
  | add _ _ _ _ ha hb => rw [map_add]; exact ha.add_right hb
  | smul c _ _ ha => rw [map_smul]; exact ha.smul_right c

end Upq.Invariant
