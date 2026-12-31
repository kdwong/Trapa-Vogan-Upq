import Upq.Aq.LeviOrder
import Upq.Aq.LeviProduct

/-! # The infinitesimal character of induction from a finite-dimensional Levi type -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.WeylTensor
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)
  {α : Type} (e : α ≃ Fin (p+q)) {r x : α → ℤ}
  {X : Representations.{0} P.pair}

local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- Remove the normalizing determinant before applying the normalized functor. -/
abbrev untwist (X : Representations.{0} P.pair) :=
  pairCharacterTwist (inversePairCharacter (detRadical P)) X

theorem unshift (X : Representations.{0} P.pair) :
    P.normalized (untwist P X) = X.action := by
  apply LieHom.ext
  intro z
  apply LinearMap.ext
  intro v
  change X.V at v
  refine (P.normalized_apply (untwist P X) z v).trans ?_
  refine (congrArg (· + P.N.determinant.differential (P.into z) • v)
    (pairCharacterTwist_action (inversePairCharacter (detRadical P)) X z v)).trans ?_
  rw [inversePairCharacter_differential]
  change X.action z v + (-P.N.determinant.differential (P.into z)) • v +
    P.N.determinant.differential (P.into z) • v = X.action z v
  rw [neg_smul,add_assoc]
  change X.action z v + (-(P.N.determinant.differential (P.into z) • v) +
    P.N.determinant.differential (P.into z) • v) = _
  rw [neg_add_cancel,add_zero]

theorem normalized_character [FiniteDimensional ℂ X.V] {F : RingOf α}
    (hF : IsCharacter (diagonal P e X) F) : inducing P e (untwist P X) = F := by
  have hz : FiniteDimensional ℂ (untwist P X).V := ‹FiniteDimensional ℂ X.V›
  have he : (fun i ↦ (P.N.normalizedInflationFunctor.obj (untwist P X)).action (coordinate P e i)) =
      diagonal P e X := by
    funext i
    rw [coordinate_unit]
    exact DFunLike.congr_fun (unshift P X) _
  have ht := inducing_weights P e _ hz
  unfold Weights at ht
  rw [he] at ht
  exact moment_ext fun l ↦ (ht l).trans (hF l).symm

local notation "C" => labels (blockAt P e)

/-- A highest matrix coefficient for an action of the Levi algebra. -/
def TopFor (r x : α → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : P.levi →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∃ (v : V) (φ : Module.Dual ℂ V),
    ScalarCommutant (fun u : Fin (p+q) × Fin (p+q) ↦ ρ (P.matrixUnit u.1 u.2)) v φ ∧
    (∀ i j, r i < r j → ∀ w, φ (ρ (P.matrixUnit (e i) (e j)) w) = 0) ∧
    ∀ i w, φ (ρ (P.matrixUnit (e i) (e i)) w) = (x i:ℂ) * φ w

theorem normalized_spectrum [Fintype α] (hr : chamber C r r)
    (Z : Representations.{0} P.pair) (h : TopFor P e r (x - chamberShift C r) (P.normalized Z))
    (j : ℕ) : Spectrum G ((P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z)
      (enum x) := by
  obtain ⟨τ,ht,hs⟩ := arrange e hr
  let σ := τ.trans e
  have ha : Antitone (P.layout.block ∘ σ) := by
    intro i j hij
    rcases hij.eq_or_lt with rfl|hij
    · exact le_rfl
    have hh := ht j i hij
    change P.layout.block (e (τ j)) ≤ P.layout.block (e (τ i))
    simp only [labels,blockAt,Nat.cast_lt,Nat.cast_inj,Fin.val_inj] at hh
    exact hh.elim le_of_lt (fun h ↦ h.1.le)
  obtain ⟨v,φ,hφ,hl,hd⟩ := h
  let d := lift (P.normalized Z)
  let μ := φ.comp ((LinearMap.applyₗ (R := ℂ) v).comp d.toLinearMap)
  rw [← enum_comp τ x,enum_ofFn]
  refine P.spectrum_by_functional Z (j := j) (Iso.refl _) μ ?_ ?_ σ ha _ ?_ ?_
  · change φ (d 1 v) = 1
    rw [map_one,Module.End.one_apply,hφ.value]
  · intro a w
    change (lift (P.normalized Z)) a.val w = φ (d a.val v) • w
    apply hφ.scalar (d a.val)
    intro ij u
    let z := P.matrixUnit ij.1 ij.2
    have hz := congrArg d (Subalgebra.mem_center_iff.mp a.property (ι z))
    rw [map_mul,map_mul,show d (ι z) = (P.normalized Z) z from UniversalEnvelopingAlgebra.lift_ι_apply ℂ (P.normalized Z) z] at hz
    exact DFunLike.congr_fun hz.symm u
  · intro i j hij he z
    change P.layout.block (e (τ i)) = P.layout.block (e (τ j)) at he
    have hh := ht i j hij
    have ha : C (τ i) = C (τ j) := congrArg (fun k : Fin I.length ↦ (k.val:ℤ)) he
    have hlt := (hh.resolve_left (not_lt_of_ge ha.ge)).2
    have hp : P.N.projection (P.root he.le) = P.matrixUnit (e (τ i)) (e (τ j)) := by
      rw [Parabolic.matrixUnit,dif_pos he]
      exact P.project_into (P.unitAt he)
    change φ (d (ι (P.N.projection (P.root he.le)) * z) v) = 0
    rw [map_mul,hp,Module.End.mul_apply]
    exact (congrArg φ (DFunLike.congr_fun (UniversalEnvelopingAlgebra.lift_ι_apply ℂ (P.normalized Z) _)
      (d z v))).trans (hl _ _ hlt _)
  intro i z
  have he : P.layout.block (e (τ i)) = P.layout.block (e (τ i)) := rfl
  have hp : P.N.projection (P.root (i := σ i) le_rfl) = P.matrixUnit (e (τ i)) (e (τ i)) := by
    rw [Parabolic.matrixUnit,dif_pos he]
    exact P.project_into (P.unitAt he)
  have hi : Central.highest (p+q) (x ∘ τ) i = ((x - chamberShift C r) (τ i):ℂ) := by
    rw [Central.highest_eq,Pi.sub_apply,hs,Function.comp_apply]
    push_cast
    ring
  change φ (d (_ * z) v) = Central.highest _ _ _ * φ (d z v)
  rw [map_mul,hp,Module.End.mul_apply,hi]
  exact (congrArg φ (DFunLike.congr_fun (UniversalEnvelopingAlgebra.lift_ι_apply ℂ (P.normalized Z) _)
    (d z v))).trans (hd _ _)

theorem induction_spectrum [Fintype α] (hr : chamber C r r)
    (h : TopCoefficient P e r (x - chamberShift C r) X) (j : ℕ) :
    Spectrum G ((P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj
      (untwist P X)) (enum x) := by
  apply normalized_spectrum P e hr
  rw [unshift]
  exact h

/-- Every regular shifted row is the normalized character of a
finite-dimensional inducing representation. Each derived degree
has the indicated infinitesimal character. -/
theorem basis_representation [Fintype α] [DecidableEq α] {c : α → ℤ}
    (he : ∀ i, ((P.layout.block (e i)).val : ℤ) = c i)
    (hr : chamber c r r) (hx : chamber c r x) :
    ∃ Z : Representations.{0} P.pair, FiniteDimensional ℂ Z.V ∧
      shiftedCharacter P e c r Z = numerator c x ∧
      ∀ j, Spectrum G ((P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z) (enum x) := by
  have hc : labels (blockAt P e) = c := funext he
  subst c
  obtain ⟨X,F,hX,_,ht,hf,hu⟩ := finite_levi P e hr hx univ
  have h : partialWeight P e r x univ = x - chamberShift C r := by
    ext i
    simp [partialWeight]
  rw [h] at ht hu
  refine ⟨untwist P X,hX,?_,induction_spectrum P e hr ht⟩
  rw [shiftedCharacter,normalized_character P e hf,hu,add_sub_cancel]

end Upq.Aq.Pf.WeylTensor
end
