import ClassicalFPP.BlockUnitriangularHopf
import ClassicalFPP.MatrixSupportedLie
import Upq.Aq.Adjoint

/-! # Block triangular matrices and the Levi projection -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

/-- Matrix multiplication composes the two support relations. -/
theorem mul_support {I : Type} [Fintype I] {R S T : I → I → Prop}
    (ht : ∀ ⦃i j k⦄, R i j → S j k → T i k) {x y : Matrix I I ℂ}
    (hx : ∀ i j, ¬ R i j → x i j = 0) (hy : ∀ i j, ¬ S i j → y i j = 0) :
    ∀ i j, ¬ T i j → (x*y) i j = 0 := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : R i k
  · rw [hy k j (fun he ↦ h (ht hk he)),mul_zero]
  rw [hx i k hk,zero_mul]

theorem matrixSupported_mul {I : Type} [Fintype I] [DecidableEq I]
    (R : I → I → Prop) (ht : ∀ ⦃i j k⦄, R i j → R j k → R i k) {x y : Matrix I I ℂ}
    (hx : x ∈ matrixSupportedLie R ht) (hy : y ∈ matrixSupportedLie R ht) :
    x*y ∈ matrixSupportedLie R ht :=
  mul_support ht (x := x) (y := y) hx hy

namespace Layout
variable (d : Layout J p q)
local notation "𝓜" => UnitaryMatrixLie p q
local notation "𝓘" => Fin J.length
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀


def supported (R : 𝓘 → 𝓘 → Prop) (x : 𝓜) : Prop :=
  ∀ i j, ¬ R (d.block i) (d.block j) → x i j = 0

variable {d} {R : Fin J.length → Fin J.length → Prop} {x y : UnitaryMatrixLie p q}

theorem supported.comp {S T : Fin J.length → Fin J.length → Prop}
    (hx : d.supported R x) (hy : d.supported S y) (ht : ∀ {i j k}, R i j → S j k → T i k) :
    d.supported T (x*y) :=
  mul_support (R := fun i j ↦ R (d.block i) (d.block j))
    (S := fun i j ↦ S (d.block i) (d.block j)) (T := fun i j ↦ T (d.block i) (d.block j))
    (fun _ _ _ ↦ ht) (x := x) (y := y) hx hy

theorem supported.extend (hr : ∀ i, R i i) (hx : d.supported Eq x) : d.supported R x :=
  fun i j hij ↦ hx i j fun he ↦ hij (he ▸ hr _)

variable (d) (G : UnitaryPair p q)

def blocks (R : 𝓘 → 𝓘 → Prop) (ht : ∀ {i j k}, R i j → R j k → R i k) :
    LieSubalgebra ℂ G.g :=
  (matrixSupportedLie (fun i j ↦ R (d.block i) (d.block j)) (fun _ _ _ a b ↦ ht a b)).comap
    G.coords.lie.toLieHom

abbrev diag := (matrixBlockLie d.block).comap G.coords.lie.toLieHom
abbrev upper := d.blocks G (· ≤ ·) (fun h k ↦ le_trans h k)

theorem mem_upper (x : G.g) : x ∈ d.upper G ↔
    ∀ i j, d.block j < d.block i → G.coords.lie x i j = 0 := by
  change d.supported (· ≤ ·) (G.coords.lie x) ↔ _
  simp only [supported,not_le]

/-- The linear map underlying FPP's projection to equal-weight blocks. -/
def blockPart {Γ : Type} [LinearOrder Γ] (w : Fin (p+q) → Γ) : 𝓜 →ₗ[ℂ] 𝓜 where
  toFun := equalWeightBlockPart w
  map_add' a b := by
    ext i j
    simp only [equalWeightBlockPart,Matrix.of_apply,Matrix.add_apply]
    split <;> simp
  map_smul' a b := by
    ext i j
    simp only [equalWeightBlockPart,Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

abbrev truncate : 𝓜 →ₗ[ℂ] 𝓜 := blockPart (p := p) (q := q) d.block

theorem truncate_apply (x : 𝓜) (i j) :
    d.truncate x i j = if d.block i = d.block j then x i j else 0 := rfl

theorem truncate_mem (x : 𝓜) : d.supported Eq (d.truncate x) := by
  intro i j hij
  exact if_neg hij

theorem truncate_eq (hx : d.supported Eq x) : d.truncate x = x := by
  ext i j
  rw [truncate_apply]
  split
  · rfl
  · exact (hx _ _ ‹_›).symm

theorem truncate_mul (hx : d.supported (· ≤ ·) x) (hy : d.supported (· ≤ ·) y) :
    d.truncate (x*y) = d.truncate x * d.truncate y :=
  equalWeightBlockPart_mul d.block (X := x) (Y := y)
    (fun i j h ↦ hx i j (not_le.mpr h)) (fun i j h ↦ hy i j (not_le.mpr h))

theorem truncate_lie (hx : d.supported (· ≤ ·) x) (hy : d.supported (· ≤ ·) y) :
    d.truncate ⁅x,y⁆ = ⁅d.truncate x,d.truncate y⁆ := by
  rw [LieRing.of_associative_ring_bracket,LieRing.of_associative_ring_bracket,map_sub,
    d.truncate_mul hx hy,d.truncate_mul hy hx]

def project (x : d.upper G) : d.diag G :=
  ⟨G.coords.lie.symm (d.truncate (G.coords.lie x.val)), by
    change d.supported Eq (G.coords.lie _)
    rw [G.coords.lie.apply_symm_apply]
    exact d.truncate_mem _⟩

theorem project_matrix (x : d.upper G) :
    G.coords.lie (d.project G x).val = d.truncate (G.coords.lie x.val) :=
  G.coords.lie.apply_symm_apply _

def projection : d.upper G →ₗ⁅ℂ⁆ d.diag G where
  toLinearMap := ((G.coords.lie.symm.toLinearMap.comp
    (d.truncate.comp G.coords.lie.toLinearMap)).comp (d.upper G).incl.toLinearMap).codRestrict
      (d.diag G).toSubmodule (fun x ↦ (d.project G x).property)
  map_lie' {x y} := by
    apply Subtype.ext
    change G.coords.lie.symm (d.truncate (G.coords.lie ⁅x.val,y.val⁆)) =
      ⁅G.coords.lie.symm (d.truncate (G.coords.lie x.val)),
       G.coords.lie.symm (d.truncate (G.coords.lie y.val))⁆
    rw [G.coords.lie.map_lie,
      d.truncate_lie (x := G.coords.lie x.val) (y := G.coords.lie y.val) x.property y.property,
      G.coords.lie.symm.map_lie]

end Layout

end Upq.Aq

end
