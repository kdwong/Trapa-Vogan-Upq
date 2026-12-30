import Upq.DetMatrix

/-! # Descent to the quotient of the full list for the determinant block -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace DetOrder
variable (Y : DetOrder A B g a b)
variable (X : SignedMap A Y.σ Y.u Y.v) {x : M.Bundle}

def kernel (hb : B.Presents D) : StableFamily A where
  vanishes U w := A.Generated U w ∧ B.H (U.subrank Y.S.old) (X.f U w) = 0
  natural := by
    intro U V hu hv f hf w _ h
    refine ⟨.natural hu hv f hf h.1,?_⟩
    rw [X.natural hu hv f hf,Space.opposition_map (hu.subrank Y.S.inj_old)
      (hv.subrank Y.S.inj_old) f (fun _ _ ↦ hf _ _) B,h.2,map_zero]
  lowest := by
    intro U hu w hw h
    have hw' := Y.S.wt hw
    have hk (i j : Fin n) (hij : i < j) : (U.subrank Y.S.old).E i j w = 0 := by
      apply highest_le hu hw (Y.S.inj_old.ne hij.ne)
      have he := hb.2.1 hij.le
      rw [← Y.S.old_γ,← Y.S.old_γ] at he
      exact he
    have he := h.2
    rwa [X.fixes hu.rational w hw (hu.kill_highest hw),
      fixes_highest hb (hu.rational.subrank Y.S.inj_old) hw' hk] at he
  auxiliary := by
    intro U hu w hw h
    refine ⟨.auxiliary hu 0 h.1,?_⟩
    rw [X.polynomial hu w hw]
    exact Y.old_radical hb hu (X.weight hu.defining _ hw)
      (X.generated_highest Y.endpoints Y.successive Y.ordered h.1) h.2 _

end DetOrder
end Upq.Angular.Order
