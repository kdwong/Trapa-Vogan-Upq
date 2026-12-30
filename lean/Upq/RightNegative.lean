import Upq.EarlierNegative

/-! # An increasing pencil cannot approach zero from below on the right -/

noncomputable section
open LinearMap Module.End Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {A B : ℝ → Module.End ℂ V} {M : Module.End ℂ V} {s t : ℝ} {x v : V}
namespace Crossing

variable (h : Crossing A B M)
include h

omit [FiniteDimensional ℂ V] in
theorem right_negative (hv : UnitLine (A t) (B t) v) (hx : UnitLine (A s) (B s) x)
    (hs : t ≤ s) (ha : square (A s) x < 0)
    (hp : 0 < crossingPair (M v) v x) (he : 0 < ‖⟪v,x⟫_ℂ‖^2) :
    square (A t) v < 0 := by
  have hn := mul_nonneg (sub_nonneg.mpr hs) hp.le
  rw [← h.slope_identity hv hx] at hn
  exact lt_of_le_of_lt (sub_nonneg.mp (nonneg_of_mul_nonneg_left hn he)) ha

theorem inf_line (hn : (negative A B).Nonempty) :
    ∃ v, UnitLine (A (sInf (negative A B))) (B (sInf (negative A B))) v ∧
      square (A (sInf (negative A B))) v < 0 ∧ square (B (sInf (negative A B))) v ≤ 0 := by
  have hb : BddBelow (negative A B) := ⟨0,fun _ ht ↦ ht.1.1.le⟩
  obtain ⟨u,_,htu,hu⟩ := exists_seq_tendsto_sInf hn hb
  choose y hy ha hd using fun i ↦ (hu i).2
  obtain ⟨v,φ,hφ,hv⟩ := unit_subseq (fun i ↦ (hy i).1)
  have ht := htu.comp hφ.tendsto_atTop
  have he := h.line_limit ht hv (fun i ↦ hy (φ i))
  refine ⟨v,he,?_,le_of_tendsto (square_limit h.cont ht hv)
    (Eventually.of_forall fun i ↦ (hd (φ i)).le)⟩
  have hp : 0 < crossingPair (M v) v v := by
    simp only [crossingPair,inner_self_eq_norm_sq_to_K,he.1,map_one,one_pow,mul_one]
    exact h.strict _ he.1
  have hh : 0 < ‖⟪v,v⟫_ℂ‖^2 := by
    simp only [inner_self_eq_norm_sq_to_K,he.1,map_one,one_pow,norm_one]
    exact zero_lt_one
  have hl : Tendsto (fun i ↦ ‖⟪v,(y ∘ φ) i⟫_ℂ‖^2) atTop (𝓝 (‖⟪v,v⟫_ℂ‖^2)) :=
    (tendsto_const_nhds.inner hv).norm.pow 2
  obtain ⟨i,hi,hj⟩ := (((pair_limit hv).eventually (lt_mem_nhds hp)).and
    (hl.eventually (lt_mem_nhds hh))).exists
  exact h.right_negative he (hy (φ i)) (csInf_le hb (hu _)) (ha _) hi hj

end Crossing
end Upq.Hermitian
