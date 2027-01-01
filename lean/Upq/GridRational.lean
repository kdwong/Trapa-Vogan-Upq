import Upq.GridBrackets

/-! # Local finiteness and integral weights on the polynomial ring -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Classical

variable {σ : Type}

def action (D : Index p q → Index p q → FieldOp σ) : Action p q (MvPolynomial σ ℂ) :=
  fun i j ↦ (D i j).toLinearMap

variable (D : Index p q → Index p q → FieldOp σ)

theorem stable_mul {V W : Submodule ℂ (MvPolynomial σ ℂ)}
    (hv : Stable (action D) V) (hw : Stable (action D) W) :
    Stable (action D) (V * W) := by
  intro i j hij f hf
  change D i j f ∈ V * W
  refine Submodule.mul_induction_on (C := fun f ↦ D i j f ∈ V * W) hf ?_ ?_
  · intro x hx y hy
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
    exact add_mem (mul_mem_mul hx (hw _ _ hij _ hy)) (mul_mem_mul (hv _ _ hij _ hx) hy)
  · intro x y hx hy
    rw [map_add]; exact add_mem hx hy

theorem finite_polynomial [Fintype σ]
    (h : ∀ i j, sign i = sign j → ∀ u, ∃ c : ℂ, ∃ w, D i j (X u) = c • X w)
    (f : MvPolynomial σ ℂ) :
    ∃ U, f ∈ U ∧ Stable (action D) U ∧ FiniteDimensional ℂ U := by
  let W := span ℂ (Set.range (X : σ → MvPolynomial σ ℂ))
  have hW : W.FG := fg_span (Set.finite_range _)
  have hw : Stable (action D) W := by
    intro i j hij
    change W ≤ W.comap (action D i j)
    refine span_le.mpr ?_
    rintro _ ⟨u,rfl⟩
    obtain ⟨c,w,he⟩ := h i j hij u
    change D i j (X u) ∈ W
    rw [he]
    exact W.smul_mem _ (subset_span ⟨w,rfl⟩)
  suffices ∃ U, f ∈ U ∧ Stable (action D) U ∧ U.FG by
    obtain ⟨U,hf,hs,hu⟩ := this
    exact ⟨U,hf,hs,Module.Finite.of_fg hu⟩
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨ℂ ∙ C c,mem_span_singleton_self _,?_,fg_span_singleton _⟩
    intro i j _ v hv
    obtain ⟨z,rfl⟩ := mem_span_singleton.mp hv
    rw [map_smul]
    change z • D i j (C c) ∈ _
    rw [derivation_C,smul_zero]
    exact zero_mem _
  | add f g hf hg =>
    obtain ⟨U,hu,hU,hu'⟩ := hf
    obtain ⟨V,hv,hV,hv'⟩ := hg
    refine ⟨U ⊔ V,mem_sup.mpr ⟨f,hu,g,hv,rfl⟩,?_,hu'.sup hv'⟩
    intro i j hij z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hz
    rw [map_add]
    exact mem_sup.mpr ⟨_,hU _ _ hij _ hx,_,hV _ _ hij _ hy,rfl⟩
  | mul_X f u hf =>
    obtain ⟨U,hu,hU,hu'⟩ := hf
    exact ⟨U*W,mul_mem_mul hu (subset_span ⟨u,rfl⟩),stable_mul D hU hw,hu'.mul hW⟩

theorem integral_polynomial
    (h : ∀ i u, ∃ c : ℤ, D i i (X u) = (c : ℂ) • X u)
    (f : MvPolynomial σ ℂ) :
    f ∈ span ℂ {v | IntegralVector (action D) v} := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine subset_span ⟨0,fun i ↦ ?_⟩
    simp [action]
  | add f g hf hg => exact add_mem hf hg
  | mul_X f u hf =>
    induction hf using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨c,hc⟩ := hv
      choose a ha using fun i ↦ h i u
      refine subset_span ⟨fun i ↦ c i + a i,fun i ↦ ?_⟩
      change D i i (v * X u) = _
      have hv : D i i v = _ := hc i
      rw [Derivation.leibniz,hv,ha,smul_eq_mul,smul_eq_mul,mul_smul_comm,mul_smul_comm,
        Int.cast_add,add_smul,add_comm,mul_comm (X u)]
    | zero => rw [zero_mul]; exact zero_mem _
    | add _ _ _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul c _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

end Upq.Oscillator.Grid
end
