import Upq.WeightSpectrum

/-! # Inversion of the compact exchange before the first negative pole -/

noncomputable section
open LinearMap Finset
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {γ : Weight n} {i j : Fin n} {x : L.V} {t : ℝ}

theorem Rational.exchange_reverse (hl : L.Rational) (hij : i ≠ j) (ha : γ j ≤ γ i)
    (ht : t < 0) (hs : 0 < t + diff γ i j / 2 + 1) (hx : x ∈ L.weight γ) :
    L.exchange γ i j t (L.exchange γ j i (-t) x) = x ∧
    L.exchange γ j i (-t) (L.exchange γ i j t x) = x := by
  have hd : diff γ j i = diff γ i j := by
    unfold diff
    rw [← neg_sub,Int.natAbs_neg]
  obtain ⟨v,hv,he⟩ := hl.strings hij hx
  have h (k) : L.exchange γ i j t (L.exchange γ j i (-t) (v k)) = v k ∧
      L.exchange γ j i (-t) (L.exchange γ i j t (v k)) = v k := by
    obtain ⟨m,hm⟩ := he k
    have hm' : L.String γ j i m (v k) := by
      refine ⟨hm.1,?_⟩
      rw [hl.casimir_of_ge ha hm.1,hd,← Module.End.mul_apply,← hl.casimir_of_le ha,hm.2]
    have e := scalar_inverse (diff γ i j) m (x := t) (by
      intro l _
      constructor <;> intro hh <;>
        linarith [Nat.cast_nonneg (α := ℝ) l,Nat.cast_nonneg (α := ℝ) (diff γ i j)])
    rw [hm'.exchange,hm.exchange,map_smul,map_smul,hm'.exchange,hm.exchange,
      smul_smul,smul_smul,hd,mul_comm (scalar _ _ (-t) : ℂ),← Complex.ofReal_mul,e,
      Complex.ofReal_one,one_smul]
    exact ⟨rfl,rfl⟩
  rw [← hv,map_sum,map_sum,map_sum,map_sum]
  exact ⟨sum_congr rfl (fun k _ ↦ (h k).1),sum_congr rfl (fun k _ ↦ (h k).2)⟩

end Upq.Angular.Space
