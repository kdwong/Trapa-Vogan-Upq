import Upq.ImagePropagation
import Upq.UpperIrreducible

/-! # Lemma 7.1. Propagation of surjectivity by irreducibility -/

noncomputable section
open Finset
namespace Upq.Aux
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V}
variable {t : ℝ} (h : TensorPair.MatrixUnits E)

include h in
theorem entry_difference (i j : Fin n) {v : V} (hv : v ∈ covered E t)
    {y : ℝ} (hy : t < y) :
    ((offset p n - y : ℝ) : ℂ) • Axes.D E i j v - CB E i j v ∈ covered E t := by
  let s := ((offset p n - y : ℝ) : ℂ)
  have hh := covered_entry h hy i j hv
  rw [P,quad_apply,add_sub_assoc] at hh
  have hs : (if i = j then (s * (s - p)) • v else 0) ∈ covered E t := by
    split
    · exact Submodule.smul_mem _ _ hv
    · exact Submodule.zero_mem _
  simpa [s] using (covered E t).sub_mem hh hs

include h in
theorem covered_stable : Kernel.CoefficientsStable E (covered E t) := by
  have hd (i j : Fin n) (v : V) (hv : v ∈ covered E t) : Axes.D E i j v ∈ covered E t := by
    have he := (covered E t).sub_mem (entry_difference h i j hv (y := t+1) (by linarith))
      (entry_difference h i j hv (y := t+2) (by linarith))
    rw [sub_sub_sub_cancel_right,← sub_smul,← Complex.ofReal_sub,
      show offset p n - (t+1) - (offset p n - (t+2)) = 1 by ring,Complex.ofReal_one,one_smul] at he
    exact he
  refine ⟨hd,fun i j v hv ↦ ?_⟩
  have he := entry_difference h i j hv (y := t+1) (by linarith)
  simpa using (covered E t).sub_mem ((covered E t).smul_mem ((offset p n - (t+1) : ℝ) : ℂ) (hd i j v hv)) he

open ClassicalFPP
variable {G : UnitaryPair p n} {T : Representations.{0} G.pair}

theorem full_image (hi : T.IsIrreducible)
    {v : T.V} (hv : v ∈ covered (G.units T) t) (hn : v ≠ 0) :
    ∀ x ∈ fixed (G.units T), x ∈ image (G.units T) t := by
  have hh := G.upper_irreducible T hi (S := covered (G.units T) t) (fun _ h ↦ h.1)
    (show covered (G.units T) t ≠ ⊥ by
      intro he
      rw [he,Submodule.mem_bot] at hv
      exact hn hv) (covered_stable (G.matrix_units T))
  intro x hx
  rw [← sum_at x]
  apply Submodule.sum_mem
  intro i _
  have hm : x i ∈ covered (G.units T) t := by rw [hh]; exact hx i
  exact hm.2 i

end Upq.Aux
