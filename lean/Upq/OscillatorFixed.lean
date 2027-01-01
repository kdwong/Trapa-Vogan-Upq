import Upq.OscillatorQuotient
import Upq.OscillatorPairing
import Upq.HighestImages

/-! # The compact source invariants as an ABPTV submodule -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule

namespace Stage

def generator (i j : Index D.p D.q) :=
  D.G.coords.generatorUnit (finSumFinEquiv i) (finSumFinEquiv j)

end Stage

namespace Joint
variable (J : Joint D r s)

def sourceAction : Compact.Action D.p D.q J.B.V :=
  fun i j ↦ J.ρ (Stage.generator (D := D) i j)

def fixedSpace : Submodule ℂ J.B.V :=
  ⨅ i, ⨅ j, ⨅ _ : sign i = sign j, LinearMap.ker (J.sourceAction i j)

theorem fixed_stable : J.G.StableLie J.B J.fixedSpace := by
  intro Z v hv
  simp only [fixedSpace,mem_iInf,LinearMap.mem_ker,sourceAction] at hv ⊢
  intro i j h
  rw [← J.commute,hv i j h,map_zero]

def fixedModule : Representations.{0} J.G.pair :=
  GK.submodule (X := J.B) (Aq.CompactProduct.jointSubspace J.G J.fixedSpace J.fixed_stable)

end Joint

/-- The polynomial tensors and infinitesimal actions of the dual pair,
before passing to either compact invariants or Lie algebra coinvariants. -/
structure Stage (S : Source D P) (r s : ℕ) where
  J : Joint D r s
  E : Tensor S r s J.B.V
  differential : E.Derivative J.ρ
  invariant : ∀ g Z x y, E.matrix g (J.B.action Z x) y =
    E.matrix g x (-(J.B.action (J.G.context.conjugation.lie Z) y))
  transport : ∀ i j, sign i = sign j → ∀ u x,
    J.G.units J.B i j (E.pure u x) = E.pure (E.poly.E i j u) x

namespace Stage
variable (F : Stage S r s)

abbrev fixedSpace := F.J.fixedSpace
abbrev sourceAction := F.J.sourceAction

def tensors (U : Submodule ℂ F.E.Y) : Submodule ℂ F.J.B.V :=
  span ℂ {v | ∃ u ∈ U, ∃ x, F.E.pure u x = v}

def elementary (x : D.X.V) : F.E.Y →ₗ[ℂ] F.J.B.V := F.E.pure.flip x

theorem intertwines (x : D.X.V) :
    Intertwines F.E.poly.E (F.J.G.units F.J.B) (F.elementary x) := by
  rintro ⟨⟨i,j⟩,h⟩ u
  exact (F.transport i j h u x).symm

theorem stable_grade (d : ℝ) :
    Stable (F.J.G.units F.J.B) (F.tensors (F.E.poly.grade d)) := by
  intro i j hij v hv
  induction hv using span_induction with
  | mem v hv =>
    obtain ⟨u,hu,x,rfl⟩ := hv
    rw [F.transport i j hij]
    exact subset_span ⟨_,F.E.poly.stable d i j hij u hu,_,rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c _ _ hx => rw [map_smul]; exact smul_mem _ c hx

def W : Model D r s where
  V := F.fixedSpace
  E := F.J.G.units F.J.fixedModule
  rational := (F.J.G.differential_decomposition F.J.fixedModule).1
  grade d := (F.tensors (F.E.poly.grade d)).comap F.fixedSpace.subtype
  stable d i j h v hv := F.stable_grade d i j h v.val hv
  monomial d η v hv hw hn := by
    have he : HasWeight (F.J.G.units F.J.B) η v.val :=
      fun i ↦ congrArg Subtype.val (hw i)
    have ht : v.val ∈ span ℂ {w | ∃ x, ∃ u ∈ F.E.poly.grade d, F.elementary x u = w} := by
      refine (show F.tensors (F.E.poly.grade d) ≤ _ from span_le.mpr ?_) hv
      rintro _ ⟨u,hu,x,rfl⟩
      exact subset_span ⟨x,u,hu,rfl⟩
    obtain ⟨u,hu,hw,hn⟩ := Split.weight_in_source F.E.poly.rational _ F.intertwines
      (F.E.poly.stable d) ht he (fun e ↦ hn (Subtype.ext e))
    exact F.E.poly.monomial d η u hu hw hn

abbrev ι : F.W.V →ₗ[ℂ] F.J.B.V := F.fixedSpace.subtype

theorem fixed (k : Rotation D.p D.q) (g : RealGroup D.p D.q) (x : F.W.V) (y : F.J.B.V) :
    F.E.matrix (g*k.val) (F.ι x) y = F.E.matrix g (F.ι x) y := by
  obtain ⟨T,hT,he⟩ := rotation_path D.G k
  have hx : F.ι x ∈ F.fixedSpace := x.property
  simp only [fixedSpace,Joint.fixedSpace,mem_iInf,LinearMap.mem_ker] at hx
  have h0 : F.J.ρ (D.G.pair.inclusion T) (F.ι x) = 0 :=
    D.G.tangent_induction (fun Z ↦ F.J.ρ Z (F.ι x) = 0) (by simp)
      (fun U V hU hV ↦ by simp [hU,hV]) (fun c U hU ↦ by simp [hU]) hx T
  let f (t : ℝ) := F.E.matrix (g * path D.G hT t) (F.ι x) y
  have h (t) : HasDerivAt f 0 t := by
    simpa only [f,h0,map_zero,LinearMap.zero_apply] using F.differential _ hT (F.ι x) y g t
  have eq := is_const_of_deriv_eq_zero (fun t ↦ (h t).differentiableAt)
    (fun t ↦ (h t).deriv) 1 0
  simpa only [f,he,path_zero,mul_one] using eq

theorem injective : Function.Injective F.ι := Subtype.val_injective

theorem compact : Intertwines F.W.E (F.J.G.units F.J.B) F.ι := fun _ _ ↦ rfl

theorem grade_eq (d : ℝ) :
    (F.W.grade d).map F.ι = F.tensors (F.E.poly.grade d) ⊓ F.fixedSpace := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx,x.property⟩
  rintro x ⟨hx,hf⟩
  exact ⟨⟨x,hf⟩,hx,rfl⟩

end Stage
end Upq.Oscillator
end
