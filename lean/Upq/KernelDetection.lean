import Upq.DerivativeSign
import Upq.CompressedBlock
import Upq.ShiftedRegularity
import Upq.DiagonalResidue

/-! # Detection of the kernel by the compressed inverse -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
open Filter Topology Hermitian
variable {δ : Weight n} {b t : ℤ} {s : ℝ}

theorem off_sequence (s : ℝ) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ k, r k ≠ 0) ∧
      ∀ k, OffLattice (s+r k) := by
  obtain ⟨r,hr,hp,hu⟩ := Opposition.approach
  let d := (⌊s⌋:ℝ)+1-s
  have hd : 0 < d := sub_pos.mpr (Int.lt_floor_add_one s)
  refine ⟨fun k ↦ d*r k,by simpa using (tendsto_const_nhds (x := d)).mul hr,
    fun k ↦ (mul_pos hd (hp k)).ne',?_⟩
  intro k i he
  have hi : ⌊s⌋ < i := Int.floor_lt.mpr (he ▸ lt_add_of_pos_right s (mul_pos hd (hp k)))
  have hh : (⌊s⌋:ℝ)+1 ≤ i := by exact_mod_cast (show ⌊s⌋+1 ≤ i by omega)
  have h := mul_lt_mul_of_pos_left (hu k) hd
  dsimp only [d] at *
  linarith

def restrictedHK (A : Order n) (hl : L.Rational) (b : ℤ) :
    Module.End ℂ (L.defining.weight A.γ) :=
  (A.H L.defining * L.K b).restrict
    (fun _ hv ↦ A.H_weight hl.defining (Space.K_weight hl hv b))

variable (ha : A.Presents D) (hl : L.Rational)
include ha hl

theorem restrictedHK_symm (b : ℤ) : (A.restrictedHK hl b).IsSymmetric :=
  fun u v ↦ HK_symmetric ha hl u.property v.property b

theorem restrictedHK_detects (hb : AtMost b D) (s : ℝ) :
    Detects (A.restrictedP hl s) (A.restricted hl.defining) (A.restrictedHK hl b) := by
  intro v hv he
  have hz : A.restrictedHK hl b v = 0 := by
    apply ext_inner_left ℂ
    intro u
    rw [inner_zero_right,← restrictedHK_symm ha hl b]
    exact he u
  apply Subtype.ext
  apply common_kernel ha hl hb s 0 v.property (congrArg Subtype.val hz)
  rw [Complex.ofReal_zero,zero_smul,add_zero]
  exact congrArg Subtype.val hv

theorem derivative_symm (s : ℝ) : (A.derivative hl s).IsSymmetric :=
  ((restrictedP_symm ha hl (s+1)).sub (restrictedP_symm ha hl s)).sub
    (restricted_symm ha hl.defining)

theorem restrictedHK_radical (b : ℤ) (u v : L.defining.weight A.γ)
    (hv : A.restricted hl.defining v = 0) : ⟪A.restrictedHK hl b u,v⟫_ℂ = 0 := by
  rw [restrictedHK_symm ha hl b]
  have hh : A.restrictedHK hl b v = 0 := by
    apply Subtype.ext
    change A.H L.defining (L.K b v.val) = 0
    rw [Space.K_opposition hl,show A.H L.defining v.val = 0 from congrArg Subtype.val hv,
      map_zero]
  rw [hh,inner_zero_right]

end Order
end Upq.Angular
