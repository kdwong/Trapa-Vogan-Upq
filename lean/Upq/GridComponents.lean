import Upq.GridHarmonicDegree

/-! # Homogeneous components of a highest weight polynomial -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}

theorem layer_nat (p q r s n : ℕ) :
    layer p q r s (n:ℝ) = homogeneousSubmodule (Slot p q r s) ℂ n := by
  ext f
  simp only [mem_layer,Homogeneous,mem_homogeneousSubmodule,MvPolynomial.IsHomogeneous,
    IsWeightedHomogeneous,mem_support_iff,Nat.cast_inj,Finsupp.degree_eq_weight_one]
  rfl

theorem layer_finite (p q r s : ℕ) (d : ℝ) : FiniteDimensional ℂ (layer p q r s d) := by
  by_cases h : ∃ n : ℕ, (n:ℝ) = d
  · obtain ⟨n,rfl⟩ := h
    rw [layer_nat]
    exact Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  have he : layer p q r s d = ⊥ := by
    refine eq_bot_iff.mpr fun f hf ↦ (mem_bot _).mpr ?_
    by_contra hn
    obtain ⟨m,hm⟩ := support_nonempty.mpr hn
    exact h ⟨_,(mem_layer _ _).mp hf m hm⟩
  rw [he]
  infer_instance

theorem layer_component (n : ℕ) (f : Poly p q r s) :
    homogeneousComponent n f ∈ layer p q r s n := by
  rw [layer_nat]
  exact homogeneousComponent_mem _ _

theorem component_eq {d : ℝ} {f : Poly p q r s} (h : f ∈ layer p q r s d) (n : ℕ) :
    homogeneousComponent n f = if d = (n:ℝ) then f else 0 := by
  ext m
  rw [coeff_homogeneousComponent]
  by_cases hm : m ∈ f.support
  · simp only [← (mem_layer _ _).mp h m hm,Nat.cast_inj,apply_ite (coeff m),coeff_zero]
  · simp [notMem_support_iff.mp hm,apply_ite (coeff m)]

theorem component_commute (T : Module.End ℂ (Poly p q r s))
    (h : ∀ d, ∀ f ∈ layer p q r s d, T f ∈ layer p q r s d)
    (n : ℕ) (f) : homogeneousComponent n (T f) = T (homogeneousComponent n f) := by
  conv_lhs => rw [← sum_homogeneousComponent f,map_sum,map_sum]
  conv_rhs => rw [← sum_homogeneousComponent f,map_sum,map_sum]
  apply sum_congr rfl
  intro k _
  rw [component_eq (h _ _ (layer_component k f)),component_eq (layer_component k f)]
  split <;> simp

theorem upper_component {w : Index p q → ℝ} {f : Poly p q r s}
    (hf : f ∈ upperRows r s w) (n : ℕ) : homogeneousComponent n f ∈ upperRows r s w := by
  intro i j hij
  let T := (first r s True i j).toLinearMap - (first r s False j i).toLinearMap
  have ht (k : Poly p q r s) : T k = row i j k := (row_decomposition _ _ (same_row hij) _).symm
  have hh := component_commute T (fun d k hk ↦ by rw [ht]; exact row_mem hk i j) n f
  rw [ht,ht,hf _ _ hij,map_smul] at hh
  exact hh.symm

end Upq.Oscillator.Grid
end
