import Upq.PolynomialDifference
import Upq.FirstEquivalence

/-! # The upper Casimir bound on first auxiliary multiplicities -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
variable {b : ℤ}

theorem Subtract.bounded (hd : Subtract A.γ δ) (ha : A.Presents D)
    (hb : AtMost b D) (i : Fin n) : δ i ≤ b := by
  obtain ⟨_,j,rfl⟩ := hd
  have hi : A.γ i ≤ b := hb _ (by rw [← ha.1]; exact Multiset.mem_map.mpr ⟨i,mem_univ i,rfl⟩)
  simp only [Pi.sub_apply,box]
  split <;> omega

namespace Space.Decomposition
variable (U : L.defining.Decomposition)
    (hu : U.Types (AddBox δ)) (hl : L.Simple δ)
include hu hl

theorem slope_diagonal (c : ℝ) (v : ∀ i, (U.L i).V) :
    ∃ a : Fin U.r → ℝ, (∀ i, ∃ k : Fin n, a i = c-1-(δ k : ℝ)+k.val) ∧
      L.slope c (U.join v) = U.join (fun i ↦ (a i : ℂ) • v i) := by
  choose k hk using fun i ↦ (hu.1 i).2
  refine ⟨fun i ↦ c-1-(δ (k i) : ℝ)+(k i).val,fun i ↦ ⟨k i,rfl⟩,?_⟩
  rw [join,map_sum,join]
  apply sum_congr rfl
  intro i _
  have he := U.simple i
  rw [hk i] at he
  rw [(U.emb i).slope hl he,map_smul]

end Space.Decomposition
namespace Opposition

theorem slope_bound (ht : tests D) (ha : A.Presents D) (hb : AtMost b D)
    (hd : Subtract A.γ δ) (hl : L.Simple δ) {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ)
    (c : ℝ) :
    (c-b-1) * (⟪A.H L.defining x,x⟫_ℂ).re ≤
      (⟪A.H L.defining (L.slope c x),x⟫_ℂ).re := by
  obtain ⟨U,hu⟩ := (Space.External.pieri hl).1
  obtain ⟨v,hv,rfl⟩ := U.expand hx
  obtain ⟨a,he,hs⟩ := U.slope_diagonal hu hl c v
  rw [hs,U.opposition_pair hl.rational.defining,U.opposition_pair hl.rational.defining,
    Complex.re_sum,Complex.re_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [map_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
  apply mul_le_mul_of_nonneg_right _ (first_summand ht ha hd (hu.1 i) (U.simple i) _ (hv i))
  obtain ⟨k,hk⟩ := he i
  rw [hk]
  have hh : (δ k : ℝ) ≤ b := by exact_mod_cast hd.bounded ha hb k
  linarith [Nat.cast_nonneg (α := ℝ) k.val]

end Opposition
end Upq.Angular
