import Upq.OscillatorActions

/-! # From generation by harmonics to reciprocity on the quotient -/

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

/-- Generation of the highest space by its harmonic part under
the smaller Lie algebra, as in Loke–Ma, proof of Proposition 2.1. -/
def Generated : Prop :=
  ∀ η : Dominant r s, ∀ M : Submodule ℂ F.E.Y, F.E.poly.initial η ≤ M →
    (∀ Z, ∀ u ∈ M, A.σ Z u ∈ M) → highest F.E.poly.E η ≤ M

def eval (x : D.X.V) : F.E.Y →ₗ[ℂ] F.J.lift.V :=
  F.J.map.comp (F.elementary x)

theorem eval_span :
    ⊤ ≤ span ℂ {v | ∃ x u, eval (F := F) x u = v} := by
  intro v hv
  clear hv
  obtain ⟨y,rfl⟩ := F.J.onto v
  induction y using F.E.induction with
  | hp u x => exact subset_span ⟨x,u,rfl⟩
  | hz => rw [map_zero]; exact zero_mem _
  | ha _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | hs c _ hx => rw [map_smul]; exact smul_mem _ c hx

theorem eval_intertwines (x : D.X.V) :
    Intertwines F.E.poly.E (F.J.G.units F.J.lift) (eval (F := F) x) :=
  Intertwines.comp (T := F.elementary x) (fun _ _ ↦ F.J.equivariant _ _ _) (F.intertwines x)

theorem eval_lie (Z : D.G.g) (u : F.E.Y) (x : D.X.V) :
    eval (F := F) x (A.σ Z u) =
      -eval (F := F) (D.X.action (D.G.context.conjugation.lie Z) x) u := by
  have h : F.J.ρ Z (F.E.pure u x) ∈ LinearMap.ker F.J.map := by
    rw [F.J.kernel]
    exact subset_span ⟨_,_,rfl⟩
  rw [LinearMap.mem_ker,A.joint,map_add] at h
  exact eq_neg_of_add_eq_zero_left h

include A in
/-- Replace an elementary tensor by a source-compact invariant of
the same degree and target highest weight, modulo the Lie relations. -/
theorem harmonic_lift {η : Dominant r s} {u : F.E.Y} (hu : u ∈ F.E.poly.initial η)
    (x : D.X.V) :
    eval (F := F) x u ∈ (F.W.initial η).map (F.J.map.comp F.ι) := by
  let d := degree 0 (D.q-D.p) η.val
  let C := F.tensors (F.E.poly.grade d) ⊓ F.J.G.hw F.J.B η
  have hc : Stable F.sourceAction C :=
    fun i j hij v hv ↦ ⟨stable_tensors A d i j hij v hv.1,stable_highest η i j hij v hv.2⟩
  let N := C ⊓ F.J.relations
  have hh : ∀ i j, sign i = sign j → ∀ v ∈ C, F.sourceAction i j v ∈ N :=
    fun i j hij v hv ↦ ⟨hc i j hij v hv,subset_span ⟨_,v,rfl⟩⟩
  have hz : F.E.pure u x ∈ C :=
    ⟨subset_span ⟨u,hu.1,x,rfl⟩,(F.intertwines x).map_highest hu.2⟩
  obtain ⟨y,hy,he⟩ := reynolds F.source_rational N (fun i j h v hv ↦ hh i j h v hv.1)
    (F.E.pure u x) (fun i j h ↦ hh i j h _ hz)
  have hcy : y ∈ C := by simpa using C.sub_mem hz he.1
  have hfy : y ∈ (F.W.grade d).map F.ι := by
    rw [F.grade_eq]
    refine ⟨hcy.1,?_⟩
    exact (mem_iInf _).mpr fun i ↦ (mem_iInf _).mpr fun j ↦
      (mem_iInf _).mpr fun h ↦ LinearMap.mem_ker.mpr (hy i j h)
  obtain ⟨w,hw,rfl⟩ := hfy
  refine ⟨w,⟨hw,?_⟩,?_⟩
  · intro i j hij
    apply F.injective
    rw [F.compact ⟨(i,j),same_row hij⟩,map_smul]
    exact hcy.2 i j hij
  have he' : F.E.pure u x - F.ι w ∈ F.J.relations := he.2
  rw [← F.J.kernel,LinearMap.mem_ker,map_sub,sub_eq_zero] at he'
  exact he'.symm

theorem onto (h : A.Generated) (η : Dominant r s) :
    F.J.G.hw F.J.lift η ≤ (F.W.initial η).map (F.J.map.comp F.ι) := by
  let N := (F.W.initial η).map (F.J.map.comp F.ι)
  let M := ⨅ x, N.comap (eval (F := F) x)
  have hm : highest F.E.poly.E η ≤ M := by
    apply h
    · exact fun u hu ↦ (mem_iInf _).mpr (fun x ↦ A.harmonic_lift hu x)
    intro Z u hu
    refine (mem_iInf _).mpr fun x ↦ ?_
    rw [mem_comap,A.eval_lie]
    exact N.neg_mem ((mem_iInf _).mp hu _)
  exact Split.highest_images F.E.poly.rational (F.J.G.differential_decomposition F.J.lift).1 _ (eval_intertwines (F := F))
    eval_span η N (fun x u hu ↦ (mem_iInf _).mp (hm hu) x)

theorem reciprocity (h : A.Generated)
    (a b : ℤ) (η : Dominant r s) :
    Function.Injective ((F.fock a b).evaluation η (F.evaluates a b)).dualMap := by
  apply LinearMap.dualMap_injective_iff.mpr
  intro v
  obtain ⟨w,hw,he⟩ := A.onto h η v.property
  exact ⟨⟨w,hw⟩,Subtype.ext he⟩

end Actions
end Stage
end Upq.Oscillator
end
