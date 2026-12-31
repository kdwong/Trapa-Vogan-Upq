import Upq.Aq.LeviFactor
import Upq.Aq.TensorSchur

/-! # Highest coefficients on products of Levi factors -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations Finset
open scoped Classical TensorProduct InnerProductSpace
namespace Upq.Aq.Pf.WeylTensor
open Angular
variable {p q n : ℕ} {G : UnitaryPair p q} {I : Columns} {P : Parabolic G I}
  {α : Type} {e : α ≃ Fin (p+q)} {r x y : α → ℤ}
  {X Y : Representations.{0} P.pair}
local notation "Index" => Fin (p+q)

abbrev units (P : Parabolic G I) (U : Representations.{0} P.pair) (u : Index × Index) :=
  U.action (P.matrixUnit u.1 u.2)

/-- The matrix coefficient of a highest vector for the order r within each block. -/
def TopCoefficient (P : Parabolic G I) (e : α ≃ Fin (p+q)) (r x : α → ℤ)
    (X : Representations.{0} P.pair) : Prop :=
  ∃ (v : X.V) (φ : Module.Dual ℂ X.V), ScalarCommutant (units P X) v φ ∧
    (∀ i j, r i < r j → ∀ w, φ (units P X (e i,e j) w) = 0) ∧
    ∀ i w, φ (units P X (e i,e i) w) = (x i:ℂ) * φ w

abbrev times (P : Parabolic G I) (X Y : Representations.{0} P.pair) :=
  tensorProduct X Y P.leviPresentation.separates

open ScalarCommutant

theorem TopCoefficient.tensor (hx : TopCoefficient P e r x X)
    (hy : TopCoefficient P e r y Y) (hs : ∀ i, units P X i = 0 ∨ units P Y i = 0) :
    TopCoefficient P e r (x+y) (times P X Y) := by
  obtain ⟨v,a,ha,la,da⟩ := hx
  obtain ⟨w,b,hb,lb,db⟩ := hy
  let Z := times P X Y
  let U : Index × Index → Module.End ℂ (X.V ⊗[ℂ] Y.V) := units P Z
  have ht (i) (u : X.V) (t : Y.V) : U i (u ⊗ₜ[ℂ] t) =
      units P X i u ⊗ₜ[ℂ] t + u ⊗ₜ[ℂ] units P Y i t := tensorProduct_action_tmul _ _ _ _ _ _
  refine ⟨v ⊗ₜ[ℂ] w,product a b,ha.tensor hb hs (U) ht,?_,?_⟩
  · intro i j hij z
    change X.V ⊗[ℂ] Y.V at z
    change product a b (U (e i,e j) z) = 0
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add u t hu hv => rw [map_add,map_add,hu,hv,add_zero]
    | tmul u t => rw [ht,map_add,product_tmul,product_tmul,la i j hij,lb i j hij,mul_zero,zero_mul,add_zero]
  intro i z
  change X.V ⊗[ℂ] Y.V at z
  change product a b (U (e i,e i) z) = ((x+y) i:ℂ) * product a b z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,mul_zero]
  | add u t hu hv => rw [map_add,map_add,hu,hv,map_add,mul_add]
  | tmul u t =>
    rw [ht,map_add,product_tmul,product_tmul,product_tmul,da,db,Pi.add_apply,Int.cast_add]
    ring

variable {L : Space n} {μ : Weight n}

theorem compact_coefficient (h : L.Simple μ) :
    ∃ (v : L.V) (φ : Module.Dual ℂ L.V),
      ScalarCommutant (fun i : Fin n × Fin n ↦ L.E i.1 i.2) v φ ∧
      (∀ i j, j < i → ∀ w, φ (L.E i j w) = 0) ∧
      ∀ i w, φ (L.E i i w) = (μ i:ℂ) * φ w := by
  obtain ⟨v,hv,hn,ht⟩ := h.highest
  let φ := (⟪v,v⟫_ℂ)⁻¹ • innerₛₗ ℂ v
  have he : φ v = 1 := inv_mul_cancel₀ (mt (inner_self_eq_zero (𝕜 := ℂ)).mp hn)
  refine ⟨v,φ,⟨he,fun A hA w ↦ ?_⟩,?_,?_⟩
  · have hm : A v ∈ L.weight μ := fun i ↦ by
      rw [← show A (L.E i i v) = L.E i i (A v) from hA (i,i) v,hv i,map_smul]
    let a : L.weight μ := ⟨v,hv⟩
    have hne : a ≠ 0 := fun e ↦ hn (congrArg Subtype.val e)
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' a hne).mp (Space.External.highestLine h) ⟨_,hm⟩
    have hh : A v = c • v := congrArg Subtype.val hc.symm
    have hg : A = c • LinearMap.id := h.morphism_ext (E := L.E) hn hA
      (fun ij u ↦ (map_smul (L.E ij.1 ij.2) c u).symm) hh
    rw [hh,map_smul,he,smul_eq_mul,mul_one,hg]
    rfl
  · intro i j hij w
    change (⟪v,v⟫_ℂ)⁻¹ * ⟪v,L.E i j w⟫_ℂ = 0
    rw [← h.rational.hermitian,ht j i hij,inner_zero_left,mul_zero]
  intro i w
  change (⟪v,v⟫_ℂ)⁻¹ * ⟪v,L.E i i w⟫_ℂ = (μ i:ℂ) * ((⟪v,v⟫_ℂ)⁻¹ * ⟪v,w⟫_ℂ)
  rw [← h.rational.hermitian,hv i,inner_smul_left,map_intCast,mul_left_comm]

end Upq.Aq.Pf.WeylTensor
end
