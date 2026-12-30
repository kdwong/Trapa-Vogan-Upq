import Upq.PictureProduct

/-! # Uniqueness in compact Frobenius reciprocity -/

noncomputable section
open ClassicalFPP Finset
open scoped InnerProductSpace
namespace Upq.Picture
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
  {γ : Angular.Weight n} {C : Picture G T γ} {L : Space n}
  {S R : L.V →ₗ[ℂ] T.V} {x : L.V}

theorem zero_trace (h : tracePair L C.metric S S = 0) : S = 0 :=
  tracePair_zero L C.positive h

theorem Reciprocity.unique (hc : C.Reciprocity) (hl : L.Rational)
    (hs : C.Represents S x) (hr : C.Represents R x) : S = R := by
  have hd : C.Represents (S-R) 0 := by
    refine ⟨(BalancedTensor.intertwiners _ _).sub_mem hs.1 hr.1,Submodule.zero_mem _,?_⟩
    intro v
    simp [hs.2.2,hr.2.2]
  apply sub_eq_zero.mp
  exact zero_trace ((hc.pairing L hl _ _ _ _ hd hd).trans (inner_zero_left _))

theorem Represents.sum {ι : Type} [Fintype ι] {F : ι → L.V →ₗ[ℂ] T.V} {v : ι → L.V}
    (h : ∀ i, C.Represents (F i) (v i)) : C.Represents (∑ i, F i) (∑ i, v i) := by
  refine ⟨(BalancedTensor.intertwiners _ _).sum_mem (fun i _ ↦ (h i).1),
    Submodule.sum_mem _ (fun i _ ↦ (h i).2.1),?_⟩
  intro u
  rw [LinearMap.sum_apply,map_sum,sum_inner]
  exact sum_congr rfl fun k _ ↦ (h k).2.2 u

end Upq.Picture
