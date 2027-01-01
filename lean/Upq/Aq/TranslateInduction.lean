import Upq.Aq.InitialWedge
import Upq.Aq.TensorImage
import Upq.Aq.InducedQuotient

/-! # Translation of a real induced module by an exterior line -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}

namespace InitialLines
open Transfer Representations
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D R : Units q h V}
  {a : Axial p q h} {M : Representations.{0} G.pair}

theorem translate {k : ℕ} (hc : M.IsHarishChandra) (H : Induced a σ D M)
    (hd : ∀ i j v, D i j v = R i j v + weight σ k i j • v) :
    ∃ N : Representations.{0} G.pair, N.IsHarishChandra ∧ Nonempty (Induced a σ R N) := by
  obtain ⟨T,ht,w,f,hw,hpar,hlev⟩ := exists_line a G σ k
  obtain ⟨J⟩ := Transfer.tensor T H
  let d := together D (dualUnits T a)
  let π := (LinearMap.applyₗ (R := ℂ) (M₂ := V) w).comp (Transfer.eval T V).toLinearMap
  let s := (TensorProduct.mk ℂ V (Module.Dual ℂ T.V)).flip f
  have hπ : Fibre.Map σ d R π := by
    intro i j hij z
    change Transfer.eval T V (together D (dualUnits T a) i j z) w = R i j (Transfer.eval T V z w)
    rw [eval_action,hpar i j hij,hd,map_smul,add_sub_cancel_right]
  have hπs (v : V) : π (s v) = v := by
    change Transfer.eval T V (v ⊗ₜ[ℂ] f) w = v
    rw [eval_tmul,hw,one_smul]
  have hs (i j) (hij : level σ i = level σ j) (v : V) : s (R i j v) = d i j (s v) := by
    apply (Transfer.eval T V).injective
    ext x
    change Transfer.eval T V ((R i j v) ⊗ₜ[ℂ] f) x =
      Transfer.eval T V (together D (dualUnits T a) i j (v ⊗ₜ[ℂ] f)) x
    rw [eval_action,eval_tmul,eval_tmul,eval_tmul,hlev _ _ hij,hd,map_smul,mul_smul,
      add_sub_cancel_right]
  obtain ⟨N,φ,K,ho,_⟩ := J.quotient hπ hπs
    ⟨fun _ ↦ hs _ _ rfl,fun _ _ ↦ hs _ _ rfl⟩
  exact ⟨N,hc_image (hc_tensor T hc) ho,⟨K⟩⟩

end InitialLines
end Upq.Aq.Pf.Isotropic
end
