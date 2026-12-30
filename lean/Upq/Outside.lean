import Upq.InducedTransfer
import Upq.Rectangular
import Upq.LeadingDeletion

/-! # Lemma 9.3. Positivity outside the open interval of the inserted row -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Order

theorem old_shift (ha : A.Presents D) (hm : M.Rational) (hp : Opposition.positive D)
    {z : ℝ} (hac : 0 ≤ (z-x.u)*(z-x.v)) (hP : A.PolyNonnegative (M.omitAt j) z)
    (s : ℝ) (hs : 0 < s) (v : M.Bundle) (hv : v ∈ M.defining.weight (A.adjoinAt x j 0).γ)
    (he : A.H (M.defining.omitAt j) ((A.adjoinAt x j 0).P M z v + (s:ℂ) • v) = 0) :
    A.H (M.defining.omitAt j) v = 0 := by
  let N := M.omitAt j
  let q := M.remainder j v
  let R := M.rowContraction j
  let T := M.rowExpansion j
  obtain ⟨_,hq⟩ := Space.omit_defining hv
  have hn := hm.omitAt j
  have hr : R q ∈ N.weight A.γ := by
    intro i
    rw [Space.contraction_equivariant hm j,hq,map_smul]
  have hR : 0 ≤ (⟪A.H N.defining (T (R q)),q⟫_ℂ).re := by
    rw [Space.old_expansion A j hm,← inner_conj_symm _ q,← Space.row_pair hm,inner_conj_symm]
    exact hp A ha _ hn _ hr
  rw [Space.old_zero A j hm] at he ⊢
  obtain ⟨h₁,h₂⟩ := he
  obtain ⟨he,hf⟩ := A.marked_matrix M x j z v
  rw [map_add,map_smul,he,← Complex.ofReal_intCast,← Complex.ofReal_intCast,
    ← Complex.ofReal_sub,← Complex.ofReal_sub] at h₁
  rw [map_add,map_smul,hf,← Complex.ofReal_intCast,← Complex.ofReal_sub] at h₂
  have hel := Hermitian.rectangle_eliminate (Space.old_expansion A j hm) h₁ h₂
  have hz := Hermitian.rectangle_null hac hs (hP _ hq) (hp A ha _ hn.defining _ hq) hR hel
  have hq₀ := (hp A ha _ hn.defining).null ha hn.defining hq hz
  refine ⟨Hermitian.rectangle_first hac hs h₁ ?_,hq₀⟩
  rw [Space.old_contraction A j hm,hq₀,map_zero]

end Order
namespace Opposition

theorem outside {mixed} : (signs mixed).Outside := by
  intro x D z hp hp' hz hP n B hb M hm
  cases n with
  | zero =>
    have h := B.card _ hb
    simp at h
  | succ n =>
    obtain ⟨A,j,k,ha,rfl⟩ := Order.mark hb
    have hac : 0 ≤ ((z:ℝ)-x.u)*(z-x.v) := by
      rcases hz with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (by exact_mod_cast h.trans x.valid)) (sub_nonpos.mpr (by exact_mod_cast h))
      · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
          (sub_nonneg.mpr (by exact_mod_cast x.valid.trans h))
    apply Order.poly_of_induced ha hb hm _ (hp' _ hb _ hm.defining)
    exact Order.old_shift ha hm hp hac (hP A ha _ (hm.omitAt j))

end Opposition
end Upq.Angular
