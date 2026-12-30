import Upq.Cofactor
import Mathlib.Topology.Instances.Irrational

/-! # Continuation of the normalized inverse at repeated endpoints -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A L u v)

theorem dense_off : Dense {z | A.Off z} := by
  apply dense_irrational.mono
  intro z (hz : Irrational z)
  exact ⟨fun _ ↦ hz.ne_int _,fun _ ↦ hz.ne_int _⟩

theorem off_ext {V : Type} [TopologicalSpace V] [T2Space V] {f g : ℝ → V}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ z, A.Off z → f z = g z) (t : ℝ) :
    f t = g t := congrFun (Continuous.ext_on A.dense_off hf hg (fun z hz ↦ h z hz)) t

theorem down_cont {f : ℝ → L.Bundle} (hf : Continuous f) :
    Continuous fun z ↦ A.down L u z (f z) := by
  have h (z) : A.down L u z (f z) = A.down L u 0 (f z) + (z:ℂ) • f z := by
    simpa using A.down_linear L u 0 z (f z)
  simp_rw [h]
  exact ((A.down L u 0).continuous_of_finiteDimensional.comp hf).add
    (Complex.continuous_ofReal.smul hf)

theorem eliminate_cont (l : List (Fin n)) {f : ℝ → L.Bundle} (hf : Continuous f) :
    Continuous fun z ↦ A.eliminateList L u z l (f z) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih =>
    simp only [eliminateList,Module.End.mul_apply]
    apply ih
    simp only [eliminate,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
      comp_apply,LinearMap.sub_apply]
    have hc := (L.component i).continuous_of_finiteDimensional
    exact ((Complex.continuous_ofReal.sub continuous_const).smul hf).add
      ((L.insertAt i).continuous_of_finiteDimensional.comp
        ((hc.comp hf).sub (hc.comp (A.down_cont L u hf))))

theorem cofactor_cont {f : ℝ → L.Bundle} (hf : Continuous f) :
    Continuous fun z ↦ A.cofactor L u v z (f z) :=
  A.reverse.eliminate_cont L v _ (A.eliminate_cont L u _ hf)

theorem adjugate_cont {f : ℝ → L.Bundle} (hf : Continuous f) :
    Continuous fun z ↦ A.adjugate L z (f z) := A.cofactor_cont L _ _ hf

end Order
end Upq.Angular
