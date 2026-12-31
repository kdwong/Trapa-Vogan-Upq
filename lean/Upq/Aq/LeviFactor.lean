import Upq.Aq.LeviLift
import Upq.Aq.RecognizeLine
import Upq.Aq.ScalarTwist

/-! # A single simple factor of a finite-dimensional Levi module -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Parabolic
open Angular
variable {p q n : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)
  {k : Fin I.length} (f : Fin n ≃ P.layout.fiber k)
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev factorSlot (i : Fin n) := (f i).val

def factorMatrix (x : P.levi) :=
  (G.coords.lie x.val).submatrix (P.factorSlot f) (P.factorSlot f)

theorem factor_exists {μ : Weight n} (h : Antitone μ) :
    ∃ L : Space n, L.Simple μ ∧ Defining.Lifts (P.factorMatrix f) P.pair L := by
  have := finiteTangent P.pair
  have he : P.toDiagonal.comp P.pair.inclusion = P.realized.levi.inclusion :=
    LieHom.ext fun D ↦ Subtype.ext (P.tangent_inclusion D)
  let X := P.realized.blockModule k
  let D := Representations.inflate P.toDiagonal he
    (GKCoordinates.inclusion_adjoint P.pair P.realized.levi P.realized.connected P.toDiagonal he) X
  have : FiniteDimensional ℂ D.V := inferInstanceAs (FiniteDimensional ℂ X.V)
  let d : D.V ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ f
  refine Defining.lift D d _ ?_ P.realized.connected h
  intro x v
  change (X.action (P.toDiagonal x) v) ∘ f =
    ((P.layout.cut k (G.coords.lie x.val)).submatrix f f).mulVec (v ∘ f)
  funext i
  change ∑ j, G.coords.lie x.val (f i).val j.val * v j = _
  exact (Equiv.sum_comp f (fun j ↦ G.coords.lie x.val (f i).val j.val * v j)).symm

theorem factor_apply {L : Space n} (hL : Defining.Lifts (P.factorMatrix f) P.pair L) :
    ∃ (Y : Representations.{0} P.pair) (e : Y.V ≃ₗ[ℂ] L.V),
      (∀ i j v, e (Y.action (P.unitAt ((f i).property.trans (f j).property.symm)) v) =
        L.E i j (e v)) ∧
      ∀ {a b : Fin (p+q)} (h : P.layout.block a = P.layout.block b),
        P.layout.block a ≠ k → Y.action (P.unitAt h) = 0 := by
  obtain ⟨Y,e,he⟩ := hL
  refine ⟨Y,e,?_,?_⟩
  · intro i j v
    rw [he]
    simp [factorMatrix,P.matrix_unit,Matrix.single_apply,factorSlot,
      Subtype.val_inj]
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro l _ hn; simp [Ne.symm hn]
  intro a b h hn
  apply LinearMap.ext
  intro v
  apply e.injective
  rw [he,LinearMap.zero_apply,map_zero]
  have ha (i : Fin n) : a ≠ (f i).val := fun h ↦ hn (h.symm ▸ (f i).property)
  simp [factorMatrix,P.matrix_unit,factorSlot,ha]

end Upq.Aq.Parabolic
end
