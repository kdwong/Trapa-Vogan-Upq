import Upq.Aq.RealGrading

/-! # Projection to the paired characters of a maximal grade -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

namespace Fibre
variable {D : Units q h V}

private theorem separate (D : Units q h V) (x : AllSlots q h → ℤ)
    (S : Finset (AllSlots q h → ℤ)) :
    ∃ P : Module.End ℂ V, ∀ y, paired y = paired x ∨ y ∈ S →
      ∀ v, WeightVector D y v → P v = if paired y = paired x then v else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨LinearMap.id,fun y h v _ ↦ (if_pos (h.resolve_right (notMem_empty _))).symm⟩
  | @insert a S _ ih =>
    obtain ⟨P,hP⟩ := ih
    by_cases ha : paired a = paired x
    · refine ⟨P,fun y hy ↦ hP y ?_⟩
      rcases hy with h|h
      · exact .inl h
      rcases mem_insert.mp h with rfl|h
      · exact .inl ha
      exact .inr h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    let d := (paired x i : ℂ) - paired a i
    have hn : d ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hi.symm)
    let T := d⁻¹ • (D (.inl i) (.inl i) - (paired a i:ℂ) • LinearMap.id)
    refine ⟨P.comp T,fun y hy v hv ↦ ?_⟩
    have ht : T v = (d⁻¹ * ((paired y i : ℂ) - paired a i)) • v := by
      simp only [T,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,hv (.inl i),
        ← sub_smul,smul_smul]
      rfl
    rw [LinearMap.comp_apply,ht,map_smul]
    split
    · next he =>
      rw [he,show (paired x i:ℂ) - paired a i = d from rfl,inv_mul_cancel₀ hn,one_smul,
        hP _ (.inl he) _ hv,if_pos he]
    next he =>
      rcases mem_insert.mp (hy.resolve_left he) with rfl|hy
      · simp
      rw [hP _ (.inr hy) _ hv,if_neg he,smul_zero]

def Projects (D : Units q h V) (x : AllSlots q h → ℤ) (P : Module.End ℂ V) :=
  ∀ y v, WeightVector D y v → P v = if paired y = paired x then v else 0

theorem projection [FiniteDimensional ℂ V] (D : Units q h V) (x : AllSlots q h → ℤ) :
    ∃ P, Projects D x P := by
  obtain ⟨P,hP⟩ := separate D x (weights_finite D).toFinset
  refine ⟨P,fun y v hv ↦ ?_⟩
  by_cases hn : v = 0
  · simp [hn]
  exact hP y (.inr ((weights_finite D).mem_toFinset.mpr ⟨v,hv,hn⟩)) v hv

namespace Projects
variable {P : Module.End ℂ V} (hp : Projects D x P) (hd : Integral σ D)
include hp hd

theorem diagonal (i : Pos q) (v : V) :
    P (D (.inl i) (.inl i) v) = (x (.inl i) : ℂ) • P v ∧
      D (.inl i) (.inl i) (P v) = (x (.inl i) : ℂ) • P v := by
  induction hd.span v using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => simp only [map_add,smul_add,hx.1,hx.2,hy.1,hy.2,and_self]
  | smul c _ _ hv =>
    simp only [map_smul,hv.1,hv.2]
    rw [smul_comm]
    exact ⟨rfl,rfl⟩
  | mem v hv =>
    obtain ⟨y,hy⟩ := hv
    rw [hy,map_smul,hp y _ hy]
    split
    · next e => rw [hy,show y (.inl i) = x (.inl i) from congrFun e i]; exact ⟨rfl,rfl⟩
    · simp

theorem residual (i j : Fin h) (v : V) :
    P (D (rest i) (rest j) v) = D (rest i) (rest j) (P v) := by
  induction hd.span v using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => simp [hx,hy]
  | smul _ _ _ hv => simp [hv]
  | mem v hv =>
    obtain ⟨y,hy⟩ := hv
    have e : paired (move y (rest i) (rest j)) = paired y := by
      funext k; simp [paired,move,rest]
    rw [hp _ _ (hd.shift (rest i) (rest j) le_rfl _ _ hy),hp y _ hy,e]
    split <;> simp

theorem radical (hm : ∀ a ∈ weights D, degree σ a ≤ degree σ x)
    (i j : AllSlots q h) (h : level σ i < level σ j) (v : V) :
    P (D i j v) = 0 := by
  induction hd.span v using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => simp [hx,hy]
  | smul _ _ _ hv => simp [hv]
  | mem v hv =>
    obtain ⟨y,hy⟩ := hv
    by_cases hn : v = 0
    · simp [hn]
    rw [hp _ _ (hd.shift _ _ h.le _ _ hy)]
    apply if_neg
    intro he
    have he' : degree σ (move y i j) = degree σ x := by
      apply sum_congr rfl
      exact fun k _ ↦ congrArg (_ * ·) (congrFun he k)
    rw [degree_move] at he'
    have := hm _ ⟨v,hy,hn⟩
    omega

end Projects
end Fibre

end Upq.Aq.Pf.Isotropic
end
