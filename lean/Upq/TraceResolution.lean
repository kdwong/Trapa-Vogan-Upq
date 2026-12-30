import Upq.TensorColumn
import Upq.MultiplicityTrace

/-! # Trace on a tensor product of compact representations -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq
open Angular
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V} {L : Space n} {S : L.Bundle →ₗ[ℂ] V}

theorem trace_resolution (L : Space n) (H : Sesqui V) (R T : L.V →ₗ[ℂ] V)
    {ι : Type} [Fintype ι] (u : ι → L.V)
    (hu : ∀ v, ∑ i, ⟪u i,v⟫_ℂ • u i = v) :
    tracePair L H R T = ∑ i, H (R (u i)) (T (u i)) := by
  let b := stdOrthonormalBasis ℂ L.V
  have he (v : L.V) : H (R v) (T v) = ∑ i, H (R (u i)) (T (⟪v,u i⟫_ℂ • v)) := by
    conv_lhs => arg 1; arg 2; rw [← hu v]
    simp only [map_sum,LinearMap.sum_apply,map_smul,map_smulₛₗ,LinearMap.smul_apply,
      inner_conj_symm]
  rw [tracePair_apply]
  conv_lhs => simp only [he]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ ↦ ?_)
  rw [← map_sum,← map_sum]
  have hb := b.sum_repr (u i)
  simp only [OrthonormalBasis.repr_apply_apply] at hb
  rw [show (∑ j, ⟪b j,u i⟫_ℂ • b j) = u i from hb]

theorem Angular.Space.insert_resolution (L : Space n) (x : L.Bundle) :
    let b := stdOrthonormalBasis ℂ L.V
    ∑ i, ∑ j, ⟪L.insertAt i (b j),x⟫_ℂ • L.insertAt i (b j) = x := by
  dsimp only
  refine Eq.trans ?_ (L.decompose x)
  apply sum_congr rfl
  intro i _
  have he (v : L.V) : ⟪L.insertAt i v,x⟫_ℂ = ⟪v,L.component i x⟫_ℂ := by
    rw [← inner_conj_symm,L.insert_inner,inner_conj_symm]
  have hb := (stdOrthonormalBasis ℂ L.V).sum_repr (L.component i x)
  simp only [OrthonormalBasis.repr_apply_apply] at hb
  simp only [he,← map_smul,← map_sum,hb]

theorem trace_tensor (L : Space n) (H : Sesqui V) (R T : L.Bundle →ₗ[ℂ] V) :
    tracePair L.defining H R T = ∑ i, tracePair L H (L.columns R i) (L.columns T i) := by
  let b := stdOrthonormalBasis ℂ L.V
  let u : Fin n × Fin (Module.finrank ℂ L.V) → L.Bundle :=
    fun ij ↦ L.insertAt ij.1 (b ij.2)
  rw [trace_resolution L.defining H R T u (fun v ↦ by
    rw [Fintype.sum_prod_type]
    exact L.insert_resolution v),Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ ↦ (tracePair_apply L H (L.columns R i) (L.columns T i)).symm

end Upq
