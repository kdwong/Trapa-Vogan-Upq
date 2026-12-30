import Upq.EarlierLine

/-! # Strict negativity at a smaller positive parameter -/

noncomputable section
open LinearMap Module.End Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {A B : ℝ → Module.End ℂ V} {M : Module.End ℂ V} {s t : ℝ} {x v : V}
namespace Crossing

def negative (A B : ℝ → Module.End ℂ V) : Set ℝ :=
  {t | t ∈ Ioo (0:ℝ) 1 ∧ ∃ v, UnitLine (A t) (B t) v ∧
    square (A t) v < 0 ∧ square (B t) v < 0}

theorem earlier (h : Crossing A B M) (ht : t ∈ Ioc (0:ℝ) 1)
    (hv : UnitLine (A t) (B t) v) (ha : square (A t) v ≤ 0) (hb : square (B t) v < 0) :
    ∃ s ∈ negative A B, s < t := by
  obtain ⟨u,_,hu,ht'⟩ := exists_seq_strictMono_tendsto' ht.1
  choose y hy ha' hc using fun i ↦ h.earlier_vector hv ha (hu i).2
  obtain ⟨x,φ,hφ,hx⟩ := unit_subseq (fun i ↦ (hy i).1)
  have hu' := ht'.comp hφ.tendsto_atTop
  have he := h.line_limit hu' hx (fun i ↦ hy (φ i))
  have hm : square M v ≤ Module.finrank ℂ V * crossingPair (M v) v x :=
    ge_of_tendsto (tendsto_const_nhds.mul (pair_limit hx))
      (Eventually.of_forall fun i ↦ hc (φ i))
  have hp := pos_of_mul_pos_right ((h.strict v hv.1).trans_le hm) (Nat.cast_nonneg _)
  have hl := square_limit h.cont hu' hx
  rw [h.equal_value hv he hp] at hl
  obtain ⟨i,hi⟩ := (hl.eventually (gt_mem_nhds hb)).exists
  have hi' := hu (φ i)
  exact ⟨u (φ i),⟨⟨hi'.1,hi'.2.trans_le ht.2⟩,y (φ i),hy _,ha' _,hi⟩,hi'.2⟩

end Crossing
end Upq.Hermitian
