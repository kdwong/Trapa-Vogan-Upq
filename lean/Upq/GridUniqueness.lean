import Upq.GridWeyl

/-! # Uniqueness of a covariant form with prescribed vacuum coefficient -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

variable {g : RealGroup p q} {H : Sesqui (Poly p q r s)}

namespace Covariant
variable (h : Covariant g H)
include h

theorem creation_zero (u v : Poly p q r s)
    (hu : ∀ z : Slot p q r s, H (pderiv z u) v = 0)
    (hv : ∀ z : Slot p q r s, H u (pderiv z v) = 0) (z : Slot p q r s) :
    H (X z * u) v = 0 ∧ H u (X z * v) = 0 := by
  obtain ⟨i,j⟩ := z
  have hd (l : Both p q) : lowered H j l u v = 0 := by
    cases l with
    | inl k => exact hu (k,j)
    | inr k => exact hv (k,j)
  have ha : xa H j u v = pull ((twist j).comp (starRingEnd ℂ)) (graph g) (db H j u v) := by
    apply (graph_iff _ _ _ _).mpr
    funext k
    by_cases e : sign j = 1
    · simpa only [left_creator,right_annihilator,if_pos e,pull,twist,RingHom.comp_apply,
        RingHom.id_apply] using h.first j u v k
    · simpa only [left_annihilator,right_creator,if_neg e,mul_neg,sum_neg_distrib,neg_inj,
        pull,twist,RingHom.comp_apply,starRingEnd_self_apply] using h.second j u v k
  have hb : xb H j u v = pull (twist j) (Matrix.conjTranspose (graph g)) (da H j u v) := by
    apply (graph_other_iff _ _ _ _).mpr
    apply (graph_iff _ _ _ _).mpr
    funext k
    by_cases e : sign j = 1
    · simpa only [left_annihilator,right_creator,if_pos e,pull,twist,RingHom.id_apply] using
        h.second j u v k
    · simpa only [left_creator,right_annihilator,if_neg e,mul_neg,sum_neg_distrib,neg_inj,
        pull,twist] using h.first j u v k
  have he (t : Both p q) : raised H j t u v = 0 := by
    rw [← exchange_twice t]
    cases exchange t with
    | inl k => simpa only [xb,pull,da,hd,mul_zero,sum_const_zero] using congrFun hb k
    | inr k => simpa only [xa,pull,db,hd,mul_zero,sum_const_zero] using congrFun ha k
  exact ⟨he (.inl i),he (.inr i)⟩

theorem zero (hz : H 1 1 = 0) : H = 0 := by
  apply on_monomials
  intro m n
  change H (mon m) (mon n) = 0
  generalize he : m.degree + n.degree = d
  induction d using Nat.strong_induction_on generalizing m n with
  | h d ih =>
    have hp (m n : Expo p q r s) (e : m.degree + n.degree < d) (z) :
        H (X z * mon m) (mon n) = 0 ∧ H (mon m) (X z * mon n) = 0 := by
      apply h.creation_zero
      · intro i
        rw [mon_partial,map_smulₛₗ,LinearMap.smul_apply]
        by_cases hi : m i = 0
        · simp [hi]
        have hd := Gaussian.drop_degree m i hi
        rw [ih ((m - Finsupp.single i 1).degree + n.degree) (by omega) _ _ rfl,smul_zero]
      · intro i
        rw [mon_partial,map_smul]
        by_cases hi : n i = 0
        · simp [hi]
        have hd := Gaussian.drop_degree n i hi
        rw [ih (m.degree + (n - Finsupp.single i 1).degree) (by omega) _ _ rfl,smul_zero]
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · simpa [hm,hn,mon,monomial_zero'] using hz
      obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hn
      have hd := Gaussian.drop_degree n i hi
      have ht := (hp m (n - Finsupp.single i 1) (by omega) i).2
      rwa [mon_X,Gaussian.reduce n i hi] at ht
    obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hm
    have hd := Gaussian.drop_degree m i hi
    have ht := (hp (m - Finsupp.single i 1) n (by omega) i).1
    rwa [mon_X,Gaussian.reduce m i hi] at ht

end Covariant
end Upq.Oscillator.Grid
end
