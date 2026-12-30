import ClassicalFPP.CompactRealPoints
import ClassicalFPP.RationalRegularTensor
import ClassicalFPP.RationalComoduleExact
import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.RetainedCompactHaarMeasure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Finite-dimensional continuous representations of compact real points. -/

noncomputable section

open MeasureTheory WithConv
open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.RationalComodule

section Average

variable {K V A : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup A] [Module ℂ A]
  (μ : Measure K) [IsFiniteMeasure μ]

private def averageAgainst (f : C(K, V)) : C(K, ℂ) →L[ℂ] V := by
  have hi (a : C(K, ℂ)) : Integrable (fun k ↦ a k • f k) μ :=
    (a.continuous.smul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : C(K, ℂ) →ₗ[ℂ] V :=
    { toFun := fun a ↦ ∫ k, a k • f k ∂μ
      map_add' := fun a b ↦ by
        change (∫ k, (a k + b k) • f k ∂μ) = _
        simp only [add_smul, integral_add (hi a) (hi b)]
      map_smul' := fun c a ↦ by
        change (∫ k, (c * a k) • f k ∂μ) = c • (∫ k, a k • f k ∂μ)
        simp only [mul_smul, integral_smul] }
  refine L.mkContinuous (‖f‖ * μ.real Set.univ) fun a ↦ ?_
  change ‖∫ k, a k • f k ∂μ‖ ≤ ‖f‖ * μ.real Set.univ * ‖a‖
  rw [mul_comm _ ‖a‖, ← mul_assoc]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [] with k
  rw [norm_smul]
  exact mul_le_mul (a.norm_coe_le_norm k) (f.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _)

/-- A value of a continuous function with finite-dimensional target can be recovered
by integration against a scalar function from any dense linear subspace. -/
theorem exists_average_eq_value [Measure.IsOpenPosMeasure μ]
    (e : A →ₗ[ℂ] C(K, ℂ)) (he : DenseRange e) (f : C(K, V)) (k₀ : K) :
    ∃ a : A, (∫ k, e a k • f k ∂μ) = f k₀ := by
  let L := averageAgainst μ f
  let R := LinearMap.range (L.toLinearMap.comp e)
  have hR : IsClosed (R : Set V) := R.closed_of_finiteDimensional
  have hL : ∀ g, L g ∈ R :=
    isClosed_property he (hR.preimage L.continuous) fun a ↦ ⟨a, rfl⟩
  show f k₀ ∈ R
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff R (f k₀)).mp
  intro ℓ hℓ
  let l := ℓ.toContinuousLinearMap
  let h : K → ℂ := fun k ↦ l (f k)
  have hh : Continuous h := l.continuous.comp f.continuous
  let g : C(K, ℂ) := ⟨fun k ↦ star (h k), continuous_star.comp hh⟩
  have hz : l (L g) = 0 := (Submodule.mem_dualAnnihilator ℓ).mp hℓ _ (hL g)
  have hi : Integrable (fun k ↦ g k • f k) μ :=
    (g.continuous.smul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq : (∫ k, (Complex.normSq (h k) : ℂ) ∂μ) = 0 := by
    calc
      _ = ∫ k, l (g k • f k) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with k
        rw [map_smul]
        exact Complex.normSq_eq_conj_mul_self
      _ = l (L g) := l.integral_comp_comm hi
      _ = 0 := hz
  have hc : Continuous (fun k ↦ Complex.normSq (h k)) := Complex.continuous_normSq.comp hh
  have hci : Integrable (fun k ↦ (Complex.normSq (h k) : ℂ)) μ :=
    (Complex.continuous_ofReal.comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  by_contra hn
  have hpos : 0 < ∫ k, Complex.normSq (h k) ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun k ↦ Complex.normSq_nonneg _) (ne_of_gt (Complex.normSq_pos.mpr hn))
  have hre := integral_re hci
  simp only [heq] at hre
  exact (ne_of_gt hpos) hre

end Average

section Rationality

variable {A K V : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- A continuous finite-dimensional representation of compact points is rational
when their regular functions are dense and their evaluations separate the coordinate algebra. -/
theorem exists_comodule_of_compact_orbits
    (ε : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (e : A →ₗ[ℂ] C(K, ℂ)) (he : DenseRange e)
    (heval : ∀ a k, e a k = (ε k).ofConv a)
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [Measure.IsMulRightInvariant μ]
    (ρ : Representation ℂ K V) (hρ : ∀ v, Continuous (fun k ↦ ρ k v)) :
    ∃ d : TauCeti.Comodule ℂ A V, (pointRepresentation d).comp ε = ρ := by
  let T := V ⊗[ℂ] A
  let c := cofree (B := A) (H := V)
  let f (z : T) (k : K) := ρ k⁻¹ (LinearMap.tensorComponent (ε k).ofConv.toLinearMap z)
  have hc (z : T) : Continuous (f z) := by
    induction z using TensorProduct.induction_on with
    | zero => simpa only [f, map_zero] using (continuous_const : Continuous fun _ : K ↦ (0 : V))
    | add x y hx hy =>
      exact (hx.add hy).congr (fun k ↦ by simp only [Pi.add_apply, f, map_add])
    | tmul v a =>
      have h := (e a).continuous.smul ((hρ v).comp continuous_inv)
      refine h.congr fun k ↦ ?_
      change e a k • ρ k⁻¹ v = f (v ⊗ₜ[ℂ] a) k
      simp only [heval, f, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_smul]
  have hi (z : T) : Integrable (f z) μ :=
    (hc z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Q : T →ₗ[ℂ] V :=
    { toFun := fun z ↦ ∫ k, f z k ∂μ
      map_add' := fun x y ↦ by simp only [f, map_add, integral_add (hi x) (hi y)]
      map_smul' := fun a z ↦ by simp only [f, map_smul, integral_smul, RingHom.id_apply] }
  have hsurj : Function.Surjective Q := by
    intro v
    let F : C(K, V) := ⟨fun k ↦ ρ k⁻¹ v, (hρ v).comp continuous_inv⟩
    obtain ⟨a, ha⟩ := exists_average_eq_value μ e he F 1
    refine ⟨v ⊗ₜ[ℂ] a, ?_⟩
    change (∫ k, f (v ⊗ₜ[ℂ] a) k ∂μ) = v
    change (∫ k, e a k • ρ k⁻¹ v ∂μ) = ρ (1 : K)⁻¹ v at ha
    simpa only [f, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_smul, ← heval,
      F, inv_one, map_one, Module.End.one_apply] using ha
  have hQ (g : K) (z : T) : Q (atPoint (ε g).ofConv c z) = ρ g (Q z) := by
    let l := (ρ g).toContinuousLinearMap
    calc
      _ = ∫ k, l (f z (k * g)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with k
        change ρ k⁻¹ (LinearMap.tensorComponent (ε k).ofConv.toLinearMap
          (atPoint (ε g).ofConv c z)) = ρ g (ρ (k * g)⁻¹
            (LinearMap.tensorComponent (ε (k * g)).ofConv.toLinearMap z))
        rw [tensorComponent_atPoint_cofree, ← map_mul ε, ← Module.End.mul_apply, ← map_mul ρ]
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      _ = ∫ k, l (f z k) ∂μ := integral_mul_right_eq_self (fun k ↦ l (f z k)) g
      _ = _ := l.integral_comp_comm (hi z)
  let S := subcomoduleOfSeparatingPoints (fun k ↦ (ε k).ofConv) hε c (LinearMap.ker Q)
    (fun k z hz ↦ LinearMap.mem_ker.mpr (by rw [hQ, LinearMap.mem_ker.mp hz, map_zero]))
  let := c
  let d := quotient S
  let F : (T ⧸ S.carrier) ≃ₗ[ℂ] V := Q.quotKerEquivOfSurjective hsurj
  let D := transport d F.symm
  refine ⟨D, MonoidHom.ext fun k ↦ LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hsurj v
  let q := quotientMap S
  have hF (w : T) : F.symm (Q w) = q w := by
    apply F.injective
    exact F.apply_symm_apply (Q w)
  have hn := atPoint_natural (ε k).ofConv (transportHom d F.symm).toLinearMap
    (transportHom d F.symm).map_coact (Q z)
  have hq := atPoint_natural (ε k).ofConv q.toLinearMap q.map_coact z
  apply F.symm.injective
  change F.symm (atPoint (ε k).ofConv D (Q z)) = F.symm (ρ k (Q z))
  rw [← hQ, hF]
  change atPoint (ε k).ofConv d (F.symm (Q z)) =
    F.symm (atPoint (ε k).ofConv D (Q z)) at hn
  rw [← hn, hF]
  exact hq

end Rationality

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.CompactRealPoints

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open scoped ContDiff Manifold

variable (A₀ : Type) [CommRing A₀] [HopfAlgebra ℝ A₀]

local notation "X" => Spec (CommRingCat.of A₀)
local notation "K" => points ℝ X ℝ
local notation "A" => ℂ ⊗[ℝ] A₀

private local instance : TopologicalSpace K := realPointsTopology X
private local instance : IsTopologicalGroup K := realPoints_isTopologicalGroup (G := X)
private local instance : T2Space K := realPoints_t2Space X
private local instance : MeasurableSpace K := borel K
private local instance : BorelSpace K := ⟨rfl⟩

private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

/-- Finite-dimensional smooth representations of compact real spectrum points
are restrictions of rational representations on the same vector space. -/
theorem exists_comodule_of_smoothFinite
    [CompactSpace K] [SecondCountableTopology K]
    (hε : RationalComodule.SeparatingPointFamily fun k ↦ (pointHom A₀ k).ofConv)
    {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [ChartedSpace H K] (I : ModelWithCorners ℝ E H)
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
    (hV : Module.Finite ℂ V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    ∃ d : TauCeti.Comodule ℂ A V, (RationalComodule.pointRepresentation d).comp (pointHom A₀) = ρ := by
  let e := (Module.finBasis ℂ V).equivFun
  let _ : NormedAddCommGroup V := NormedAddCommGroup.induced V _ e.toAddMonoidHom e.injective
  let _ : NormedSpace ℂ V := NormedSpace.induced ℂ V _ e.toLinearMap
  have hc (v : V) : Continuous (fun k ↦ ρ k v) := by
    have h := (isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp hρ v
    exact (e.symm.toContinuousLinearEquiv.continuous.comp h.continuous).congr
      (fun k ↦ e.symm_apply_apply (ρ k v))
  let μ : Measure K := Measure.haar
  let _ : μ.IsMulRightInvariant := isMulRightInvariant_haar_of_compact
  exact RationalComodule.exists_comodule_of_compact_orbits
    (pointHom A₀) hε (regularEvaluation A₀).toLinearMap (denseRange_regularEvaluation A₀)
    (regularEvaluation_apply A₀) μ ρ hc

end ClassicalFPP.CompactRealPoints
