import Upq.Aq.Corner

/-! # Evaluating the polynomial at a generic symmetric matrix -/

noncomputable section
open Finset Equiv
namespace Upq.Aq.Pf
open Angular
variable {q n : ℕ} {I J U V : Columns} {c d : Column}
  {D S T : Rows} {t a b : ℤ} {α β γ : Type}
open scoped Classical
variable {s v : Table q} {m : Multiset ℤ}
variable {Z W : Angular.Row → ℂ} {B : ℤ → ℤ → ℂ}

def weight (Z : Angular.Row → ℂ) (D : Rows) := (D.map Z).prod
def valAt (Z : Angular.Row → ℂ) (x y : ℤ) := Z (pair x y)

theorem valAt_symm (Z : Angular.Row → ℂ) (x y) : valAt Z x y = valAt Z y x := by
  rw [valAt,valAt,pair_symm]

theorem weight_labels (Z : Angular.Row → ℂ) (s : Table q) :
    weight Z (labels s) = ∏ i, valAt Z (upperAt s i).2 (lowerAt s i).2 := by
  rw [weight,labels,enum,Multiset.map_map]
  rfl

abbrev Middle (c : Column) := {x : ℤ // x ∈ c.entries.toFinset}

theorem mid_mem (i : Middle c) : c.low ≤ i.val ∧ i.val ≤ c.high :=
  Column.mem_entries.mp (Multiset.mem_toFinset.mp i.property)

def block (c : Column) (Z : Angular.Row → ℂ) : Matrix (Middle c) (Middle c) ℂ :=
  Matrix.of fun i j ↦ valAt Z i.val j.val

theorem block_symm (c : Column) (Z : Angular.Row → ℂ) : (block c Z).transpose = block c Z := by
  ext i j
  exact valAt_symm _ _ _

def diagonal (x : Angular.Row) : ℂ := if x.u = x.v then 1 else 0

theorem block_diagonal (c : Column) : block c diagonal = 1 := by
  ext i j
  rw [block,Matrix.of_apply,valAt,diagonal,Matrix.one_apply]
  have he : (pair i.val j.val).u = (pair i.val j.val).v ↔ i = j := by
    rw [Subtype.ext_iff]
    simp only [pair]; omega
  simp only [he]

section
open MvPolynomial
abbrev Poly := MvPolynomial Angular.Row ℂ

def determinant (c : Column) : Poly :=
  (Matrix.of fun i j : Middle c ↦ (X (pair i.val j.val) : Poly)).det

theorem eval_det (c : Column) (Z : Angular.Row → ℂ) :
    eval Z (determinant c) = (block c Z).det := by
  rw [determinant,RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply,block,valAt]

theorem det_ne (c : Column) : determinant c ≠ 0 := by
  intro h
  have he := eval_det c diagonal
  rw [h,map_zero,block_diagonal,Matrix.det_one] at he
  exact zero_ne_one he

def polynomial (m : Multiset ℤ) (s : Table q) : Poly :=
  ∑ D ∈ family s, monomial (Multiset.toFinsupp D) (Pf.coeff m s D)

theorem eval_single (D : Rows) (a : ℂ) (Z : Angular.Row → ℂ) :
    eval Z (monomial (Multiset.toFinsupp D) a) = a * weight Z D := by
  induction D using Multiset.induction_on with
  | empty => simp [weight]
  | @cons x D ih =>
    rw [← Multiset.singleton_add,add_comm {x} D]
    rw [map_add,Multiset.toFinsupp_singleton,monomial_add_single,map_mul,ih,pow_one,eval_X]
    simp [weight,mul_assoc]

theorem eval_poly (Z : Angular.Row → ℂ) :
    eval Z (polynomial m s) = moment m s (weight Z) := by
  rw [polynomial,map_sum,moment_sum]
  exact sum_congr rfl (fun _ _ ↦ eval_single _ _ _)

theorem exists_generic (h : Pf.coeff m s D ≠ 0) (c : Column) :
    ∃ Z, (block c Z).det ≠ 0 ∧ moment m s (weight Z) ≠ 0 := by
  by_contra! hn
  have he : determinant c * polynomial m s = 0 := by
    apply MvPolynomial.funext
    intro Z
    rw [map_mul,eval_det,eval_poly,map_zero]
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hn Z))
  have hp := (mul_eq_zero.mp he).resolve_left (det_ne _)
  obtain ⟨σ,_,rfl⟩ := coeff_witness h
  apply h
  have hf := congrArg (MvPolynomial.coeff (Multiset.toFinsupp (labels (s ∘ σ)))) hp
  rw [polynomial,coeff_sum] at hf
  simpa only [coeff_monomial,AddEquiv.apply_eq_iff_eq,coeff_zero,sum_ite_eq',
    mem_family,if_true] using hf

end

/-! ## Substitution of the projections onto a middle column -/

def kernel (c : Column) (Z : Angular.Row → ℂ) (x y : ℤ) : ℂ :=
  if hx : x ∈ c.entries.toFinset then
    if hy : y ∈ c.entries.toFinset then (block c Z)⁻¹ ⟨x,hx⟩ ⟨y,hy⟩ else 0
  else 0

theorem kernel_apply (i j : Middle c) :
    kernel c Z i.val j.val = (block c Z)⁻¹ i j := by simp [kernel]

theorem kernel_symm (c : Column) (Z : Angular.Row → ℂ) (x y) : kernel c Z x y = kernel c Z y x := by
  have he : ((block c Z)⁻¹).transpose = (block c Z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,block_symm]
  unfold kernel
  split_ifs with h g
  · exact congrArg (fun M ↦ M ⟨y,g⟩ ⟨x,h⟩) he
  all_goals rfl

def project (c : Column) (Z : Angular.Row → ℂ) (x y : ℤ) : ℂ :=
  ∑ i : Middle c, ∑ j : Middle c, valAt Z x i.val * kernel c Z i.val j.val * valAt Z j.val y

theorem project_symm (c : Column) (Z : Angular.Row → ℂ) (x y) : project c Z x y = project c Z y x := by
  unfold project
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [valAt_symm Z x,valAt_symm Z i.val,kernel_symm c Z j.val]
  ring

theorem project_inside (hd : (block c Z).det ≠ 0) (x y : ℤ)
    (hy : y ∈ c.entries) : project c Z x y = valAt Z x y := by
  let k : Middle c := ⟨y,Multiset.mem_toFinset.mpr hy⟩
  have he (i : Middle c) :
      (∑ j : Middle c, valAt Z x i.val * kernel c Z i.val j.val * valAt Z j.val y) =
      valAt Z x i.val * (1 : Matrix (Middle c) (Middle c) ℂ) i k := by
    simp only [kernel_apply,mul_assoc,← mul_sum]
    rw [← Matrix.nonsing_inv_mul (block c Z) (isUnit_iff_ne_zero.mpr hd),Matrix.mul_apply]
    rfl
  simp only [project,he,Matrix.one_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
  rfl

def patched (c : Column) (Z : Angular.Row → ℂ) (x : Angular.Row) : ℂ :=
  if c.high < x.u ∧ x.v < c.low then project c Z x.u x.v else Z x

theorem patch_same (ha : Across D c.low c.high) :
    weight (patched c Z) D = weight Z D := by
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro x hx
  exact if_neg (fun h ↦ (not_lt.mpr (ha _ hx h.2)) h.1)

theorem patch_mid (x : ℤ) (i : Middle c) : valAt (patched c Z) x i.val = valAt Z x i.val := by
  have := mid_mem i
  unfold valAt patched
  exact if_neg (by simp only [pair]; omega)

theorem patch_cross (hd : (block c Z).det ≠ 0) (x y : ℤ)
    (hx : c.low ≤ x) (hy : y ≤ c.high) :
    valAt (patched c Z) x y =
      ∑ i : Middle c, ∑ j : Middle c,
        valAt (patched c Z) x i.val * kernel c Z i.val j.val * valAt (patched c Z) j.val y := by
  have hh (j : Middle c) : valAt (patched c Z) j.val y = valAt Z j.val y := by
    rw [valAt_symm,patch_mid,valAt_symm]
  simp only [hh,patch_mid]
  change patched c Z (pair x y) = project c Z x y
  unfold patched
  by_cases h : x ≤ c.high
  · rw [if_neg (by simp only [pair]; omega),project_symm,project_inside hd _ _
      (Column.mem_entries.mpr ⟨hx,h⟩),valAt_symm]
    rfl
  by_cases g : c.low ≤ y
  · rw [if_neg (by simp only [pair]; omega),project_inside hd _ _ (Column.mem_entries.mpr ⟨g,hy⟩)]
    rfl
  simp [pair,show y ≤ x by omega,lt_of_not_ge h,lt_of_not_ge g]

theorem Least.patch_moment (h : Least I D) (hs : Layout I s) (ha : Across D c.low c.high) :
    moment (opens 0 I) s (weight (patched c Z)) = moment (opens 0 I) s (weight Z) := by
  rw [moment_sum,moment_sum]
  apply sum_congr rfl
  intro S _
  by_cases he : coeff (opens 0 I) s S = 0
  · rw [he,zero_mul,zero_mul]
  rw [patch_same (h.across (hs.support.mpr he) (by have := c.le_high; omega) ha)]

end Upq.Aq.Pf

end
