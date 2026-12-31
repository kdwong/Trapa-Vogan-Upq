import Upq.Aq.RealKernel
import Upq.Aq.RealStandard
import Upq.Aq.RealNumerator

/-! # The composition class of induction from an arbitrary integral fibre -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

variable {a : Axial p q h} {D : Units q h V} {R : Units q h U}
  {M N : Representations.{0} G.pair} {E : Compact.Action p q W}

open Representations

/-- Existence and composition classes for induction of irreducible Levi modules. -/
def SimpleInduction (a : Axial p q h) (σ : Perm (Fin q))
    (I : (AllSlots q h → ℤ) → Virtual G) : Prop :=
  ∀ x, Antitone (remaining p x) → ∃ M : Representations.{0} G.pair,
    Series G M (I x) ∧ Nonempty (Induced a σ (Fibre.standard p σ x) M)

namespace Induced

theorem trivial (H : Induced a σ D M) (hz : Subsingleton V) : Subsingleton M.V := by
  have h (v : M.V) : v = 0 := H.faithful (S := ⊤) (fun _ _ _ _ _ ↦ Submodule.mem_top)
    (fun _ _ ↦ LinearMap.mem_ker.mpr (hz.elim _ _)) Submodule.mem_top
  exact ⟨fun x y ↦ (h x).trans (h y).symm⟩

variable {I : (AllSlots q h → ℤ) → Virtual G}
  [FiniteDimensional ℂ V] {F : RingOf (AllSlots q h)}

/-- Use the quotient with maximal paired degree. Its compact section
makes the induced map surjective, and its kernel has smaller dimension. -/
theorem series (hi : SimpleInduction a σ I) (hd : Fibre.Integral σ D)
    (hc : IsCharacter (Fibre.diagonal D) F) (H : Induced a σ D M) :
    Series G M (evalInd p σ I (F * numerator blocks (offset p σ))) := by
  induction en : Module.finrank ℂ V using Nat.strong_induction_on generalizing V F M with
  | h n ih =>
    cases subsingleton_or_nontrivial V with
    | inl hz =>
      have he : F = 0 := by
        apply moment_ext
        intro l
        rw [hc l,map_zero]
        have hh : operators (Fibre.diagonal D) l = 0 := LinearMap.ext fun _ ↦ hz.elim _ _
        rw [hh,map_zero]
      rw [he,zero_mul,map_zero]
      exact .nil (H.trivial hz)
    | inr hn =>
      obtain ⟨x,f,s,hx,hf,hs,hfs⟩ := hd.quotient p
      obtain ⟨N,hN,⟨J⟩⟩ := hi x hx
      obtain ⟨φ,he⟩ := H.map J hf
      have ht := ExactPair.kernel φ (H.onto J hs hfs he)
      obtain ⟨K⟩ := H.kernel J hf ht he
      have ho : Function.Surjective f := fun v ↦ ⟨s v,hfs v⟩
      have hlt : Module.finrank ℂ f.ker < n := by
        have hh := f.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr ho,finrank_top,en] at hh
        have hpos : 0 < Module.finrank ℂ (residualSpace p x).V := by
          obtain ⟨w,_,hw,_⟩ := (residual_simple hx).highest
          exact Module.finrank_pos_iff.mpr ⟨⟨w,0,hw⟩⟩
        omega
      have hk := ih _ hlt (hd.restrict hf.kernel)
        (Fibre.ker_character hf ho hc (Fibre.standard_character p σ x)) K rfl
      rw [sub_mul,map_sub,fibre_numerator σ hx,eval_numerator σ I hx] at hk
      exact (ht.extension hN).mpr hk

end Induced


end Upq.Aq.Pf.Isotropic
end
