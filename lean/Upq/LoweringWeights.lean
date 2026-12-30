import Upq.LoweringColumns

/-! # The weight of the two lowering maps -/

noncomputable section
open LinearMap Finset
open scoped TensorProduct InnerProductSpace
namespace Upq.Angular.JointFace
open Interlacing
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c : ℤ} {A : Order n} {x : Row} {m : Fin (n+1)}
    (F : JointFace S L N M x.γ)

theorem bilinear_weight (g : L.Bundle →ₗ[ℂ] N.Bundle →ₗ[ℂ] M.V)
    (hl : ∀ q, (g.flip q) ∈ L.defining.intertwiners (S.leftBlock M).T)
    (hr : ∀ p, (g p) ∈ N.defining.intertwiners (S.rightBlock M).T)
    (h : ∀ p q, M.E S.mark S.mark (g p q) = (x.γ:ℂ) • g p q)
    (p : (S.L A).coeff L) (q : (S.R A).coeff N) (m : Fin (n+1)) :
    g p.val q.val ∈ M.weight (A.adjoinAt x S.mark m).γ := by
  intro j
  rcases S.mark.eq_self_or_eq_succAbove j with e|⟨i,e⟩ <;> subst j
  · rw [h,Order.γ,Order.adjoin_new]
  rw [Order.γ,Order.adjoin_old]
  change M.E (S.mark.succAbove i) (S.mark.succAbove i) (g p.val q.val) = (A.γ i:ℂ) • _
  rcases S.cases i with ⟨i,rfl⟩|⟨k,rfl⟩
  · have hp := (L.defining.mem_weight _ _).mp p.property
    have e := (hl q.val (i,i) p.val).symm
    rw [hp,map_smul,S.Lγ,Int.cast_neg,neg_smul] at e
    exact neg_injective e
  · have hq := (N.defining.mem_weight _ _).mp q.property
    have e := (hr p.val (k,k) q.val).symm
    rw [hq,map_smul,S.Rγ] at e
    exact e

theorem Φ_weight (hm : M.Rational) (m : Fin (n+1)) (z : Double (S.Z A L N)) :
    F.Φ A z ∈ M.weight (A.adjoinAt x S.mark m).γ := by
  refine double_induction (V := (S.L A).coeff L) (W := (S.R A).coeff N)
    (P := fun u ↦ F.Φ A u ∈ M.weight (A.adjoinAt x S.mark m).γ) ?_ ?_ ?_ ?_ z
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro p q
    rw [Φ_left]
    exact bilinear_weight F.twoL (F.twoL_left hm) (F.twoL_right hm) (F.twoL_level hm) p q m
  · intro p q
    rw [Φ_right]
    exact bilinear_weight F.twoR (F.twoR_left hm) (F.twoR_right hm) (F.twoR_level hm) p q m

theorem old_weight (hm : M.Rational) (z : Double (S.Z A L N)) :
    F.Φ A z ∈ (M.omitAt S.mark).weight A.γ := Space.omit_weight (F.Φ_weight hm 0 z)

end Upq.Angular.JointFace
