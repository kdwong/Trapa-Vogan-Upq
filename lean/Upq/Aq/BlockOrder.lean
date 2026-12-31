import Upq.Aq.BlockCharge
import Upq.Aq.CompactMaximum
import Upq.BlockEquality

/-! # Compact weight inequalities for the cohomologically induced block module -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p q : ℕ} {G : UnitaryPair p q} {d : UnitaryBlockDatum p q}
  {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : G.coords.BlockInductionCoordinates d B D)

open UnitaryBlockDatum UnitarySection LieCochain Finset
variable (z : Fin d.length → ℂ)
local notation "t" => z ∘ d.coordinateBlock
local notation "I" => stage (G := G) Q
local notation "ι" => Fin (p+q)

section
/-! ## The coinduced coefficient has no weights below the inducing weight -/

def opposite (G : UnitaryPair p q) (d : UnitaryBlockDatum p q) : Submodule ℂ G.g where
  carrier := {x | ∀ i j, ¬ d.coordinateBlock i < d.coordinateBlock j → G.coords.lie x i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i j h
    rw [map_add,Matrix.add_apply,hx i j h,hy i j h,zero_add]
  smul_mem' := by
    intro c x hx i j h
    rw [map_smul,Matrix.smul_apply,hx i j h,smul_zero]

local notation "R" => (fun i j ↦ d.coordinateBlock i < d.coordinateBlock j)

theorem support (G : UnitaryPair p q) (d : UnitaryBlockDatum p q) :
    Central.Entries G.coords.lie (fun i j ↦ d.coordinateBlock i < d.coordinateBlock j)
      (opposite G d) := fun _ ↦ Iff.rfl

theorem lower (hd : d.IsValid) (hz : Monotone fun i ↦ (z i).re)
    {Z : Representations.{0} Q.leviPair} {U : Representations.{0} Q.parabolicPair}
    (hZ : Q.IsPrincipalSeries Z) (hU : Q.IsNormalizedInflation Z U)
    (w : ℂ) (v : ((I).coinduction.obj U).V)
    (hv : ((I).coinduction.obj U).action (parabolic Q z).val v = w • v) (hn : v ≠ 0) :
    (d.compactSum (t)).re + (value z d.lowestWeight).re ≤ w.re := by
  let b := Central.basis G.coords.lie R _ (support G d)
  let a (i : Central.Slots R) := (t) i.val.1 - (t) i.val.2
  have ha (i) : (a i).re ≤ 0 := sub_nonpos.mpr (hz i.property.le)
  have hb (i) : ⁅(parabolic Q z).val,(b i).val⁆ = a i • (b i).val := by
    apply G.coords.lie.toLinearEquiv.injective
    change G.coords.lie ⁅(Rows.diag G (t)).val,(b i).val⁆ = G.coords.lie (a i • (b i).val)
    rw [G.coords.lie.map_lie,map_smul,Rows.diag_matrix,
      show G.coords.lie (b i).val = _ from Central.unit G.coords.lie R _ (support G d) i,
      Langlands.RealCoveringGroups.matrixDiagonal_lie_single]
  obtain ⟨l,hl,_⟩ := coinduced_weight Q.parabolic U Q.ambientPairPresentation.preservesBracket
    (Central.complementary G.coords.lie R (support G d) Q.parabolic_entries) b a
    (parabolic Q z) hb _ (inflated Q z hd hZ hU) w v hv hn
  rw [hl,Complex.sub_re,Complex.add_re]
  linarith [weight_sum_nonpos (d := a) ha l]

end

/-! ## Only the compact roots contribute to the exterior weight -/

theorem row_criterion (i : ι) : row p q i = false ↔ i.val < p := by
  obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := p) (n := q)).surjective i
  cases a <;> simp [row]

def weight (a : ι × ι) : ℂ :=
  if row p q a.1 = row p q a.2 then (t) a.1 - (t) a.2 else 0

theorem weight_sum (hz : Monotone fun i ↦ (z i).re) :
    (d.compactSum (t)).re = ∑ a, max 0 (weight z a).re := by
  rw [compactSum,Fintype.sum_prod_type,Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : row p q i = row p q j
  · simp only [h,true_and,weight,if_true,Function.comp_apply,Complex.sub_re]
    split
    · rename_i e
      rw [max_eq_right (sub_nonneg.mpr (hz e.le))]
      rfl
    rename_i e
    rw [max_eq_left (sub_nonpos.mpr (hz (le_of_not_gt e)))]
    rfl
  simp [weight,h]

abbrev quotient := (I).compactLeviImage.toSubmodule.mkQ.comp (Rows.project G)

theorem quotient_weight (a : ι × ι) :
    quotientAdjointLieHom (I).compactLeviImage (compact Q z)
      (quotient Q (Matrix.stdBasis ℂ (ι) (ι) a)) =
      weight z a • quotient Q (Matrix.stdBasis ℂ (ι) (ι) a) := by
  obtain ⟨i,j⟩ := a
  rw [Matrix.stdBasis_eq_single]
  change (I).compactLeviImage.toSubmodule.mkQ ⁅Rows.diag G (t),Rows.unit G i j⁆ =
    _ • (I).compactLeviImage.toSubmodule.mkQ (Rows.unit G i j)
  rw [Rows.unit_weight,map_smul]
  by_cases h : row p q i = row p q j
  · simp only [weight,h,if_true]
  have hn : ¬ (i.val < p ↔ j.val < p) := by
    rw [← row_criterion (q := q),← row_criterion (q := q)]
    revert h
    cases row p q i <;> cases row p q j <;> simp
  have he : Rows.unit G i j = 0 := by
    apply Subtype.ext
    apply G.coords.lie.injective
    change G.coords.lie (Rows.unit G i j).val = G.coords.lie 0
    rw [Rows.unit_single,if_neg hn,Matrix.single_zero]
    exact (map_zero G.coords.lie).symm
  rw [he,map_zero,smul_zero,smul_zero]

theorem exterior (hz : Monotone fun i ↦ (z i).re) (n : ℕ) :
    GradeBound (relativeExteriorAction (I).compactLeviImage n (compact Q z)) (d.compactSum (t)).re := by
  rw [weight_sum z hz]
  exact ExteriorWeight.exterior (B := quotientAdjointLieHom (I).compactLeviImage (compact Q z))
    (Matrix.stdBasis ℂ (ι) (ι)) (quotient Q) (weight z) (quotient_weight Q z)
    ((Submodule.Quotient.mk_surjective _).comp (Rows.project_onto G)) n

theorem ordered (hd : d.IsValid) (hz : Monotone fun i ↦ (z i).re) :
    Rows.Ordered (p := p) (q := q) (t) := by
  constructor
  · intro i j hij
    simpa [coordinateBlock,Rows.first] using hz (hd.2.2.2.2.1 hij)
  intro i j hij
  simpa [coordinateBlock,Rows.second] using hz (hd.2.2.2.2.2.1 hij)

theorem highest (μ : Dominant p q) : Rows.highestWeight μ (t) = value z μ.val := by
  rw [value,← Equiv.sum_comp (finSumFinEquiv (m := p) (n := q)), Fintype.sum_sum_type]
  simp [UnitaryWeight.matrixEntry,Rows.highestWeight,Rows.first,Rows.second]

/-- The compact exterior contribution cancels from the two weight bounds. -/
theorem bound (hd : d.IsValid) (hz : Monotone fun i ↦ (z i).re)
    {X : Representations.{0} G.pair} {μ : Dominant p q}
    (h : Q.Selects X) (ho : G.Occurs X μ) :
    (value z d.lowestWeight).re ≤ (value z μ.val).re := by
  obtain ⟨Z,U,T,hZ,hU,hT,f,hf,he⟩ := selected_cochain Q h ho
  have ht := hT.ordered _ (ordered z hd hz)
  rw [highest z μ] at ht
  have hb := ExteriorWeight.tensor (C := ((I).coinduction.obj U).action (parabolic Q z).val)
    (exterior Q z hz d.inductionDegree) ht f hf (he (compact Q z))
    _ (lower Q z hd hz hZ hU)
  exact le_of_add_le_add_left hb

private def indicator {n : ℕ} (k : ℕ) (i : Fin n) : ℂ := if k < i.val then 1 else 0

theorem partial_value (d : UnitaryBlockDatum p q) (k : ℕ) (μ : UnitaryWeight p q) :
    (value (d := d) (indicator k) μ).re = sumOn μ (above (Blocks.label d) k) := by
  rw [value,← Equiv.sum_comp (finSumFinEquiv (m := p) (n := q)),Complex.re_sum,sumOn,above,sum_filter]
  simp [indicator,coordinateBlock,UnitaryWeight.matrixEntry,Upq.entry,Blocks.label,apply_ite Complex.re]

theorem dominates (hd : d.IsValid) {X : Representations.{0} G.pair} {μ : Dominant p q}
    (h : G.coords.InInducedSeries d X) (ho : G.Occurs X μ) :
    Upq.Blocks.Dominates d μ.val := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := h
  intro k
  rw [← partial_value,← partial_value]
  apply bound Q _ hd _ hQ ho
  intro i j hij
  simp only [indicator]
  split_ifs <;> first | omega | simp

end Upq.Aq.BlockInduction
