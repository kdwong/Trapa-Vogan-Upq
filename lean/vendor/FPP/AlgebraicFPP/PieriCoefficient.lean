import AlgebraicFPP.PieriPositiveForm

/-! Coefficients of a compact tensor map with one matrix factor. -/
noncomputable section
open Finset
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryPieri

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
variable {I : Type} [Fintype I] [DecidableEq I]
  (b : I → I → (W →ₗ[ℂ] V)) (g : PositiveForm V)
local notation "EndV" => Module.End ℂ V
local notation "EndW" => Module.End ℂ W

/-- The compact matrix unit with indices $a,b$ acts by the endomorphisms
$M,N$ on the first factor and the domain respectively. -/
def Coefficient (M : EndV) (N : EndW) (i j : I) : Prop :=
  ∀ u v y, b u v (N y) = M (b u v y) +
    (if u = i then b j v y else 0) - (if v = j then b u i y else 0)

def JointlyInjective : Prop := ∀ y, (∀ u v, b u v y = 0) → y = 0

def pullForm : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ :=
  ∑ i, ∑ j, (g.form.compl₂ (b i j)).comp (b i j)

theorem pullForm_apply (x y : W) :
    pullForm b g x y = ∑ i, ∑ j, g.form (b i j x) (b i j y) := by
  simp only [pullForm,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.compl₂_apply]

theorem pullForm_symm : (pullForm b g).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [pullForm_apply,map_sum,g.symm.eq]

theorem pullForm_pos (hb : JointlyInjective b) (y : W) (hy : y ≠ 0) :
    0 < (pullForm b g y y).re := by
  have hn : ∃ i j, b i j y ≠ 0 := by
    by_contra! h
    exact hy (hb y h)
  obtain ⟨i,j,hij⟩ := hn
  simp only [pullForm_apply,Complex.re_sum]
  refine sum_pos' (fun k _ ↦ sum_nonneg fun l _ ↦ g.nonneg _) ⟨i,mem_univ _,?_⟩
  exact sum_pos' (fun l _ ↦ g.nonneg _) ⟨j,mem_univ _,g.pos _ hij⟩

def pulled (hb : JointlyInjective b) : PositiveForm W :=
  ⟨pullForm b g,pullForm_symm b g,pullForm_pos b g hb⟩

def IsAdjoint (M M' : EndV) : Prop := ∀ x y, g.form (M x) y = g.form x (M' y)

theorem IsAdjoint.symm {g : PositiveForm V} {M M' : EndV}
    (h : IsAdjoint g M M') : IsAdjoint g M' M := by
  intro x y
  rw [← g.symm.eq y,← h, g.symm.eq]

end UnitaryPieri

end ClassicalFPP
