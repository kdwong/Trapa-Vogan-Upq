import Upq.Aq.RealChange
import Upq.Aq.RealInduced
import Upq.Aq.RealQuotient

/-! # The highest coefficient of the evaluation map -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

open scoped InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {a : Axial p q h} {M : Representations.{0} G.pair}
local notation "Mat" => UnitaryMatrixLie p q
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Mat)

theorem highest_functional (hx : Antitone (remaining p x)) (σ : Perm (Fin q)) :
    ∃ F : (residualSpace p x).V →ₗ[ℂ] ℂ, F ≠ 0 ∧
      (∀ i j, level σ i < level σ j → ∀ w, F (Fibre.standard p σ x i j w) = 0) ∧
      (∀ i j : Fin h, j < i → ∀ w, F (Fibre.standard p σ x (rest i) (rest j) w) = 0) ∧
      (∀ i w, F (Fibre.standard p σ x i i w) = (raw p σ x i : ℂ) * F w) := by
  have hl := residual_simple hx
  obtain ⟨u,hu,hn,hk⟩ := hl.highest
  refine ⟨innerₛₗ ℂ u,?_,?_,?_,?_⟩
  · intro he
    exact hn ((inner_self_eq_zero (𝕜 := ℂ)).mp (DFunLike.congr_fun he u))
  · rintro (i|i) (j|j) hij w
    · rw [Fibre.standard,Fibre.inflate,if_neg (fun h ↦ hij.ne (by rw [h]))]
      exact map_zero _
    · exact map_zero _
    · exact map_zero _
    · exact False.elim (lt_irrefl _ hij)
  · intro i j h w
    change ⟪u,(residualSpace p x).E i j w⟫_ℂ = _
    rw [← hl.rational.hermitian,hk j i h,inner_zero_left]
  rintro (i|i) w
  · simp [Fibre.standard,Fibre.inflate,Fibre.paired]
  change ⟪u,(residualSpace p x).E i i w⟫_ℂ = _
  rw [← hl.rational.hermitian,hu i,inner_smul_left,map_intCast]
  rfl

/-- The projection theorem computes the central character after
pairing evaluation with a highest vector in the residual module. -/
theorem Induced.central_coefficient (H : Induced a σ (Fibre.standard p σ x) M)
    (hx : Antitone (remaining p x)) :
    ∃ F : (residualSpace p x).V →ₗ[ℂ] ℂ, F ≠ 0 ∧ ∀ (z : Z) v,
      F (H.ev (lift (G.coords.matrixAction M) z.val v)) =
        Central.character (a.row σ x) z * F (H.ev v) := by
  obtain ⟨F,hn,hr,hl,hd⟩ := highest_functional hx σ
  refine ⟨F,hn,fun z v ↦ ?_⟩
  let e := a.order σ
  let d := (G.coords.matrixAction M).comp (a.conjugate e)
  have he (i j : AllSlots q h) : d (Matrix.single (e i) (e j) 1) = a.units G M i j := by
    rw [show d _ = G.coords.matrixAction M (a.conjugate e _) from rfl,a.conjugate_unit]
    rfl
  rw [← a.conjugate_center e]
  refine Central.matrix_coefficient (p+q) d (F.comp H.ev) (a.row σ x) ?_ ?_ z v
  · intro i j hij w
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [he,LinearMap.comp_apply]
    rcases a.lower σ hij with h | ⟨k,l,rfl,rfl,h⟩
    · rw [H.covariant i j h.le,hr i j h]
    · rw [H.covariant (rest k) (rest l) le_rfl,hl k l h]
  intro i w
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [he,LinearMap.comp_apply,H.covariant _ _ le_rfl,hd,a.row_diagonal]
  rfl


end Upq.Aq.Pf.Isotropic
end
