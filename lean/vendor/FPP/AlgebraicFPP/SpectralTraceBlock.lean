import AlgebraicFPP.SpectralScalarMatrix
import AlgebraicFPP.SpectralAngularPolynomial

/-! The measured source and target traces of an actual pair of rows. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module ℝ Y]
local notation "EndY" => Module.End ℝ Y
local notation "Mat" => Matrix I I (Module.End ℝ Y)

def measure (v : Y) (t : Y →ₗ[ℝ] ℝ) : (EndY) →ₗ[ℝ] ℝ where
  toFun A := t (A v)
  map_add' A B := by rw [LinearMap.add_apply,map_add]
  map_smul' r A := by rw [LinearMap.smul_apply,map_smul]; rfl

theorem measure_apply (v : Y) (t : Y →ₗ[ℝ] ℝ) (A : EndY) :
    measure v t A = t (A v) := rfl

def partialTrace (E : Mat) (S : Finset I) (v : Y) (t : Y →ₗ[ℝ] ℝ) :
    ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := t (principalTrace E S p v)
  map_add' p q := by
    simp only [principalTrace,map_add,Matrix.add_apply,sum_add_distrib,LinearMap.add_apply]
  map_smul' r p := by
    simp only [principalTrace,map_smul,Matrix.smul_apply,← smul_sum,
      LinearMap.smul_apply,RingHom.id_apply]

def traceBlock (E : Mat) (S T : Finset I) (v : Y) (t : Y →ₗ[ℝ] ℝ) : Block where
  src := partialTrace E S v t
  dst := partialTrace E T v t
  square p := t (contraction E S T p p v)

theorem block_ext {B D : Block} (h : ∀ p, B.src p = D.src p) (h' : ∀ p, B.dst p = D.dst p)
    (hs : ∀ p, B.square p = D.square p) : B = D := by
  have h₁ := LinearMap.ext h
  have h₂ := LinearMap.ext h'
  have h₃ := funext hs
  cases B
  cases D
  congr

theorem traceBlock_shift (E : Mat) (S T : Finset I) (v : Y) (t : Y →ₗ[ℝ] ℝ) (c : ℝ) :
    traceBlock (E+c • 1) S T v t = (traceBlock E S T v t).translate c := by
  apply block_ext <;> intro p <;> simp only [traceBlock,partialTrace,Block.translate,
    LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,principalTrace,contraction,aeval_shift]

open BalancedTrace
variable {n m : ℕ} {L : Rows I n m} {E : Matrix I I (Module.End ℝ Y)} {x : ℕ → ℝ} {a : ℝ} {t : Y →ₗ[ℝ] ℝ} {v : Y}

theorem Rows.Angular.block (h : L.Angular E x a t v) (he : Covariant E E) :
    traceBlock E L.sources L.targets v t =
      rowBlock (fun i : Fin n ↦ x i) (fun i : Fin m ↦ x i) a :=
  block_ext (h.trace he) (h.swap.trace he) (h.square he)

theorem Rows.Angular.translated {c : ℝ}
    (h : L.Angular (E+(-c) • 1) x a t v) (he : Covariant E E) :
    traceBlock E L.sources L.targets v t =
      (rowBlock (fun i : Fin n ↦ x i) (fun i : Fin m ↦ x i) a).translate c := by
  rw [← h.block (he.translate _),← traceBlock_shift,add_assoc,← add_smul,
    neg_add_cancel,zero_smul,add_zero]

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
