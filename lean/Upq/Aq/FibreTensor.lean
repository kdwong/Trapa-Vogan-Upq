import Upq.Aq.DiagonalTensor
import Upq.Aq.RealStandard
import Upq.Aq.IsotropicBasis

/-! # Integral weights for a tensor product restricted to the inducing parabolic -/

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
variable {D : Units q h V} {R : Units q h U}

private theorem diagonal_bracket (hd : Integral σ D) (k i j) (hij : level σ i ≤ level σ j)
    (v : V) : D k k (D i j v) - D i j (D k k v) =
      (if k = i then D k j v else 0) - (if k = j then D i k v else 0) := by
  induction hd.span v using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [map_add,add_sub_add_comm,hu,hv]
    split_ifs <;> abel
  | smul c v _ hv =>
    rw [map_smul,map_smul,map_smul,map_smul,← smul_sub,hv]
    split_ifs <;> simp [smul_sub]
  | mem u hu =>
    obtain ⟨b,hb⟩ := hu
    rw [hd.shift i j hij b u hb k,hb k,map_smul,move,Int.cast_sub,Int.cast_add,sub_smul,add_smul]
    split_ifs <;> subst_vars <;> simp

theorem tensor_integral (hd : Integral σ D) (hr : TensorPair.MatrixUnits R)
    (hs : ∀ v, v ∈ Submodule.span ℂ {y | ∃ b, WeightVector R b y}) :
    Integral σ (together D R) := by
  refine ⟨together_span hd.span hs,?_,?_⟩
  · intro i j hij b v hv k
    have e := together_bracket k k i j (diagonal_bracket hd k i j hij) (hr k k i j) v
    rw [hv k,map_smul] at e
    rw [sub_eq_iff_eq_add.mp e,move,Int.cast_sub,Int.cast_add,sub_smul,add_smul]
    split_ifs <;> subst_vars <;> simp <;> abel
  intro i j k l v
  have hD (z) : D (rest i) (rest j) (D (rest k) (rest l) z) -
      D (rest k) (rest l) (D (rest i) (rest j) z) =
      (if rest (q := q) j = rest k then D (rest i) (rest l) z else 0) -
      (if rest (q := q) i = rest l then D (rest k) (rest j) z else 0) := by
    simpa [rest] using hd.bracket i j k l z
  simpa only [rest,Sum.inr.injEq] using
    together_bracket (rest i) (rest j) (rest k) (rest l) hD (hr _ _ _ _) v

end Fibre


end Upq.Aq.Pf.Isotropic
end
