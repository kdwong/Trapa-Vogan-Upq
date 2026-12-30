import Upq.ContractSegment
import Upq.ProductSymmetry

/-! # Evaluation of the numerical product on symmetric tensors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V}
    {E : Fin (d+1) → Module.End ℂ V} {u : ℝ}
namespace Contractions
variable (c : Contractions n J B E)
include c


theorem portion (hu : 0 < u) (k : ℕ) (hk : k ≤ d+1) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : V, (∀ i j, i ≠ j → J i j x = x) →
      (((List.finRange (d+1)).drop k).map (diagonal E u)).prod x =
      (r:ℂ) • (((u:ℂ)+d) • x - (((List.finRange (d+1)).drop k).map fun j ↦ E j x).sum) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    have h : (u:ℂ)+d ≠ 0 := by exact_mod_cast (show u+(d:ℝ) ≠ 0 by positivity)
    refine ⟨(u+d)⁻¹,by positivity,fun x _ ↦ ?_⟩
    rw [List.drop_eq_nil_of_le (show (List.finRange (d+1)).length ≤ d+1 by simp)]
    simp [inv_smul_smul₀ h]
  | of_succ k hk ih =>
    obtain ⟨r,hr,he⟩ := ih
    let i : Fin (d+1) := ⟨k,hk⟩
    have hl : (List.finRange (d+1)).drop k = i :: (List.finRange (d+1)).drop (k+1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hk),List.getElem_finRange]
      rfl
    have hn := (List.nodup_finRange (d+1)).sublist (List.drop_sublist k _)
    rw [hl,List.nodup_cons] at hn
    refine ⟨r*(u+i.val),by positivity,fun x hx ↦ ?_⟩
    have hl' : ((List.finRange (d+1)).drop (k+1)).length = d-i.val := by
      simp [i]
    rw [hl,List.map_cons,List.prod_cons,Module.End.mul_apply,he x hx,map_smul,
      c.segment i _ hn.1 hl' u hx,smul_smul,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_natCast]

theorem evaluate (hu : 0 < u) (h : Fusion H J B) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : V, (∀ i j, i ≠ j → J i j x = x) →
      products (attached E B u) x =
      (r:ℂ) • (((u:ℂ)+d) • products B x - ∑ i, E i (products B x)) := by
  obtain ⟨r,hr,he⟩ := c.portion hu 0 (Nat.zero_le _)
  refine ⟨r,hr,fun x hx ↦ ?_⟩
  rw [c.separate]
  simpa only [List.drop_zero,← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange] using he _ (h.preserves hx)

end Contractions
end Fusion
end Upq.Hermitian
