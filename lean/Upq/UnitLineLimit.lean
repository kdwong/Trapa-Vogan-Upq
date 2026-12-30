import Upq.Crossing

/-! # Limits of joint unit eigenvectors -/

noncomputable section
open LinearMap Module.End Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {A B : ℝ → Module.End ℂ V} {M : Module.End ℂ V} {s t : ℝ} {x v : V}
namespace Crossing

variable {u : ℕ → ℝ} {y : ℕ → V}

theorem unit_subseq (hy : ∀ i, ‖y i‖ = 1) :
    ∃ (v : V) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 v) := by
  let : ProperSpace V := FiniteDimensional.proper ℂ V
  have hm (i) : y i ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere,dist_zero_right,hy]
  obtain ⟨v,_,φ,hφ,ht⟩ := (isCompact_sphere _ _).tendsto_subseq hm
  exact ⟨v,φ,hφ,ht⟩

omit [FiniteDimensional ℂ V] in
theorem square_limit (hc : Continuous fun p : ℝ × V ↦ A p.1 p.2)
    (ht : Tendsto u atTop (𝓝 t)) (hv : Tendsto y atTop (𝓝 v)) :
    Tendsto (fun i ↦ square (A (u i)) (y i)) atTop (𝓝 (square (A t) v)) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    (((hc.tendsto _).comp (ht.prodMk_nhds hv)).inner hv)

omit [FiniteDimensional ℂ V] in
theorem eigen_limit (hc : Continuous fun p : ℝ × V ↦ A p.1 p.2)
    (ht : Tendsto u atTop (𝓝 t)) (hv : Tendsto y atTop (𝓝 v))
    (he : ∀ i, A (u i) (y i) = (square (A (u i)) (y i) : ℂ) • y i) :
    A t v = (square (A t) v : ℂ) • v :=
  tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto _).comp (ht.prodMk_nhds hv))
    ((square_limit hc ht hv).ofReal.smul hv) (Eventually.of_forall he)

theorem line_limit (h : Crossing A B M) (ht : Tendsto u atTop (𝓝 t))
    (hv : Tendsto y atTop (𝓝 v)) (he : ∀ i, UnitLine (A (u i)) (B (u i)) (y i)) :
    UnitLine (A t) (B t) v :=
  ⟨tendsto_nhds_unique_of_eventuallyEq hv.norm tendsto_const_nhds
      (Eventually.of_forall fun i ↦ (he i).1),
   eigen_limit h.continuous_left ht hv (fun i ↦ (he i).2.1),
   eigen_limit h.cont ht hv (fun i ↦ (he i).2.2)⟩

end Crossing
end Upq.Hermitian
