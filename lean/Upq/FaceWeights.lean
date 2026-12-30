import Upq.AppendRow
import Upq.Chain

/-! # Extending the two families of test weights across a strict cut -/

noncomputable section
namespace Upq.Angular
open Multiset
variable {n : ℕ} {γ δ : Weight n} {b : ℤ}

theorem First.extend (h : First γ δ) (hb : ∀ i, b ≤ δ i) :
    First (extendWeight γ b) (extendWeight δ b) := by
  refine ⟨extend_antitone h.1 hb,?_⟩
  obtain ⟨_,i,j,hij,rfl⟩ := h
  refine ⟨i.castSucc,j.castSucc,Fin.castSucc_lt_castSucc_iff.mpr hij,?_⟩
  funext a
  induction a using Fin.lastCases with
  | last => simp [box,(Fin.castSucc_ne_last i).symm,(Fin.castSucc_ne_last j).symm]
  | cast => simp [box]

theorem Subtract.extend (h : Subtract γ δ) (hb : ∀ i, b ≤ δ i) :
    Subtract (extendWeight γ b) (extendWeight δ b) := by
  refine ⟨extend_antitone h.1 hb,?_⟩
  obtain ⟨_,j,rfl⟩ := h
  refine ⟨j.castSucc,?_⟩
  funext a
  induction a using Fin.lastCases with
  | last => simp [box,(Fin.castSucc_ne_last j).symm]
  | cast => simp [box]

theorem First.bound (h : First γ δ) (i) : γ i - 1 ≤ δ i := by
  obtain ⟨_,j,k,_,rfl⟩ := h
  simp only [Pi.sub_apply,Pi.add_apply,box]
  split_ifs <;> omega

theorem Subtract.bound (h : Subtract γ δ) (i) : γ i - 1 ≤ δ i := by
  obtain ⟨_,j,rfl⟩ := h
  simp only [Pi.sub_apply,box]
  split <;> omega

variable {D R : Rows}

theorem Cut.dual (h : Cut D R) : Cut (dual R) (dual D) := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  simpa using h v hv u hu

theorem Cut.extend_bound {A : Order n} (hc : Cut D R) (ha : A.Presents D)
    (hd : ∀ i, A.γ i - 1 ≤ δ i) :
    ∀ y ∈ R, ∀ i, y.γ ≤ A.γ i ∧ y.γ ≤ δ i := by
  intro y hy i
  have he : y.γ < A.γ i := hc _ (ha.1 ▸ A.mem_rows i) _ hy
  exact ⟨he.le,le_trans (by omega) (hd i)⟩

end Upq.Angular
