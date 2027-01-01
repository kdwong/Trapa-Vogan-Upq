import Upq.HarmonicInvariants
import Upq.Schur

/-! # The compact Cauchy summands of the oscillator factor -/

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
variable (F : Stage S r s)
variable {F} (A : F.Actions)

namespace Actions
open scoped TensorProduct
variable {A} {Q : Shape D.p D.q}

/-- The classical Cauchy decomposition before tensoring with the source.
Only the source compact action enters the identification. -/
def Cauchy (A : F.Actions) (a b : ℤ) (Q : Shape D.p D.q) : Prop :=
  ∃ f : ((Fin (D.G.rep (translate a b Q.pos)).dim → ℂ) ⊗[ℂ]
      (Fin (D.G.rep Q.neg).dim → ℂ)) →ₗ[ℂ] F.E.Y,
    Function.Injective f ∧ LinearMap.range f = F.E.poly.initial (Q.target r s) ∧
      Intertwines (D.G.diff (D.G.tensorC (translate a b Q.pos) Q.neg)) A.U f

abbrev jointTop (A : F.Actions) (Q : Shape D.p D.q) (μ : D.Weight) :=
  F.E.poly.initial (Q.target r s) ⊓ highest A.U μ

theorem Cauchy.multiplicity (h : A.Cauchy a b Q) (μ : D.Weight) :
    FiniteDimensional ℂ (A.jointTop Q μ) ∧
    Module.finrank ℂ (A.jointTop Q μ) = Q.multiplicity D.G a b μ := by
  obtain ⟨f,hf,hr,he⟩ := h
  let U := highest (D.G.diff (D.G.tensorC (translate a b Q.pos) Q.neg)) μ
  let g : U →ₗ[ℂ] A.jointTop Q μ :=
    f.restrict (fun v hv ↦ ⟨hr ▸ LinearMap.mem_range_self f v,he.map_highest hv⟩)
  have hb : Function.Bijective g := by
    refine ⟨fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h)),?_⟩
    rintro ⟨y,hy,ht⟩
    rw [← hr] at hy
    obtain ⟨x,rfl⟩ := hy
    refine ⟨⟨x,?_⟩,rfl⟩
    intro i j h
    apply hf
    rw [he ⟨(i,j),same_row h⟩,map_smul]
    exact ht i j h
  let e := LinearEquiv.ofBijective g hb
  exact ⟨Module.Finite.equiv e,e.finrank_eq.symm.trans (D.G.mult_top _ _ _).symm⟩

def Frames (A : F.Actions) (a b : ℤ) (Q : Shape D.p D.q) :=
  ∀ μ : D.Weight, Sesqui.Frame (F.E.ω 1) (A.jointTop Q μ) (Q.multiplicity D.G a b μ)

def Cauchy.frames (h : A.Cauchy a b Q) (ha : A.Unitary) : A.Frames a b Q := fun μ ↦ by
  obtain ⟨hf,he⟩ := h.multiplicity μ
  exact Sesqui.frame F.E.metric_symm ha.positive _ he

namespace Frames
variable (b₀ : A.Frames a b Q) (i : D.Summand a b Q)

abbrev vector : F.E.Y := (b₀ i.1.val).e i.2

theorem mem : b₀.vector i ∈ F.E.poly.initial (Q.target r s) := ((b₀ _).mem i.2).1

theorem highest_mem : b₀.vector i ∈ highest A.U i.1.val := ((b₀ _).mem i.2).2

theorem unit : F.E.ω 1 (b₀.vector i) (b₀.vector i) = 1 := (b₀ _).unit i.2

theorem nonzero : b₀.vector i ≠ 0 := (b₀ _).nonzero i.2

theorem orthogonal (ha : A.Unitary) (j : D.Summand a b Q) (hij : i ≠ j) :
    F.E.ω 1 (b₀.vector i) (b₀.vector j) = 0 := by
  by_cases he : i.1 = j.1
  · rcases i with ⟨μ,i⟩
    rcases j with ⟨ν,j⟩
    cases he
    exact ((b₀ μ.val).ortho i j).trans (if_neg fun h ↦ hij (by cases h; rfl))
  exact ha.adjoint.top_orthogonal (b₀.highest_mem i) (b₀.highest_mem j)
    (fun h ↦ he (Subtype.ext h))

end Frames
end Actions
end Stage
end Upq.Oscillator
end
