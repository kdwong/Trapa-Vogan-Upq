import Upq.CompactDecomposition

/-! # Orthogonal expansion on a fixed weight space -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L M : Space n} {γ δ : Weight n}
namespace Decomposition
variable (D : M.Decomposition)

def join (v : ∀ i, (D.L i).V) : M.V := ∑ i, (D.emb i).f (v i)

theorem pairing (v : ∀ i, (D.L i).V) (j : Fin D.r) (y : (D.L j).V) :
    ⟪D.join v,(D.emb j).f y⟫_ℂ = ⟪v j,y⟫_ℂ := by
  rw [join,sum_inner,sum_eq_single j]
  · exact (D.emb j).isometry _ _
  · exact fun i _ hi ↦ D.orth i j hi _ _
  · simp

theorem pair_join (v w : ∀ i, (D.L i).V) :
    ⟪D.join v,D.join w⟫_ℂ = ∑ j, ⟪v j,w j⟫_ℂ := by
  change ⟪D.join v,∑ j, (D.emb j).f (w j)⟫_ℂ = _
  rw [inner_sum]
  exact sum_congr rfl (fun j _ ↦ D.pairing v j _)

theorem join_injective : Function.Injective D.join := by
  intro v w hw
  funext i
  apply ext_inner_right ℂ
  intro y
  rw [← D.pairing v,← D.pairing w,hw]

theorem action (v : ∀ i, (D.L i).V) (a b : Fin n) :
    M.E a b (D.join v) = D.join (fun i ↦ (D.L i).E a b (v i)) := by
  rw [join,map_sum,join]
  exact sum_congr rfl (fun i _ ↦ (D.emb i).equiv a b _)

theorem join_smul (v : ∀ i, (D.L i).V) (c : ℂ) :
    c • D.join v = D.join (fun i ↦ c • v i) := by
  simp only [join,map_smul,smul_sum]

theorem expand {x : M.V} (hx : x ∈ M.weight γ) :
    ∃ v : ∀ i, (D.L i).V, (∀ i, v i ∈ (D.L i).weight γ) ∧ x = D.join v := by
  obtain ⟨v,he⟩ := D.complete x
  change x = D.join v at he
  refine ⟨v,fun i j ↦ ?_,he⟩
  have h := hx j
  rw [he,D.action,D.join_smul] at h
  exact congrFun (D.join_injective h) i

end Decomposition
end Upq.Angular.Space
