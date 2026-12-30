import AlgebraicFPP.SpectralSelectedPolynomial

/-! A common polynomial for all the higher blocks of an interval. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial

namespace Block

variable {ι : Type} [LinearOrder ι] {s : ℝ} {B : ι → Block}

def higherTrace (B : ι → Block) (U : Finset ι) (i : ι) : ℝ[X] →ₗ[ℝ] ℝ :=
  ∑ j ∈ U with i < j, (B j).trace

theorem above_product (U : Finset ι)
    (h : ∀ i ∈ U, ∃ D : Block, D.Above s ∧ B i = D.reduction (higherTrace B U i)) :
    let t := ∑ i ∈ U, (B i).trace
    ∃ d : ℝ[X], 0 < d.eval s ∧ 0 < (reduceBy t d).eval s ∧
      (∀ p, reduceBy t (d*p) = reduceBy t d * p) ∧
      ∀ i ∈ U, ∀ g, (B i).Absent s (d*g) := by
  dsimp only
  induction U using Finset.induction_on_min with
  | empty =>
    have he : reduceBy (0 : ℝ[X] →ₗ[ℝ] ℝ) = LinearMap.id := by
      apply LinearMap.ext
      intro p
      apply Polynomial.funext
      simp [eval_reduceBy]
    refine ⟨1,by simp,?_,?_,by simp⟩ <;> simp [he]
  | insert i U hi ih =>
    have hn : i ∉ U := fun e ↦ (hi i e).false
    let t := ∑ j ∈ U, (B j).trace
    have h₀ : higherTrace B (insert i U) i = t := by
      rw [higherTrace,filter_insert,if_neg (lt_irrefl i),filter_true_of_mem hi]
    obtain ⟨D,hD,eq⟩ := h i (mem_insert_self _ _)
    rw [h₀] at eq
    obtain ⟨d,hd,ht,he,hj⟩ := ih (by
      intro j hj
      obtain ⟨F,hF,e⟩ := h j (mem_insert_of_mem hj)
      unfold higherTrace at e
      rw [filter_insert,if_neg (hi j hj).not_gt] at e
      exact ⟨F,hF,e⟩)
    obtain ⟨f,hf,hv,hu,ha⟩ := hD.polynomial
    have es : (∑ j ∈ insert i U, (B j).trace) = t + D.trace.comp (reduceBy t) := by
      rw [sum_insert hn,eq,reduction_trace,add_comm]
    have er (p : ℝ[X]) :
        reduceBy (t + D.trace.comp (reduceBy t)) (d*f*p) =
          reduceBy D.trace f * (reduceBy t d * p) := by
      rw [← reduceBy_reduceBy,LinearMap.comp_apply,mul_assoc,he,
        mul_left_comm (reduceBy t d) f,hu]
    have er₁ := er 1
    simp only [mul_one] at er₁
    rw [es]
    refine ⟨d*f,by rw [eval_mul]; exact mul_pos hd hf,?_,?_,?_⟩
    · rw [er₁,eval_mul]
      exact mul_pos hv ht
    · intro p
      rw [er,er₁,mul_assoc]
    intro j h' g
    rw [mul_assoc]
    rcases mem_insert.mp h' with rfl|hj'
    · rw [eq]
      exact (ha g).restrict hd ht he
    exact hj j hj' _

theorem interval_polynomial (U : Finset ι) {L D : Block} (hd : D.Boundary s)
    (hl : L = D.reduction (∑ i ∈ U, (B i).trace))
    (h : ∀ i ∈ U, ∃ E : Block, E.Above s ∧ B i = E.reduction (higherTrace B U i)) :
    ∃ f, L.Selects s f ∧ ∀ i ∈ U, (B i).Absent s f := by
  obtain ⟨d,h₁,h₂,h₃,h₄⟩ := above_product U h
  obtain ⟨f,hf⟩ := hd
  rw [hl]
  exact ⟨d*f,Selects.restrict hf h₁ h₂ h₃,fun i hi ↦ h₄ i hi f⟩

end Block

end SpectralPolynomial

end ClassicalFPP
