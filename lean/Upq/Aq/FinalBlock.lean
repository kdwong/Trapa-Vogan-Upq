import Upq.Aq.MatchSigns

/-! # The partial fraction identity in the upper variable -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical

section
variable {p q n h : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J U V : Columns} {w c : Column} {D S T : Rows} {A : Order q} {s : Table q}
  {t a b k r z : ℤ} {f g : ℤ → ℤ} {α β : Type} {L E : Multiset ℤ}

section
variable {K : Type} [Field K] {y : Fin q → K}

def divisor (y : Fin q → K) (j : Fin q) :=
  ∏ i ∈ univ.erase j, (1 - y j / y i)

theorem divisor_ne (hn : ∀ i, y i ≠ 0) (hy : Function.Injective y) (j : Fin q) :
    divisor y j ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i hi ↦ ?_
  rw [one_sub_div (hn i)]
  exact div_ne_zero (sub_ne_zero.mpr (hy.ne (mem_erase.mp hi).1)) (hn i)

theorem basis_partition (hq : 0 < q) (hn : ∀ i, y i ≠ 0) (hy : Function.Injective y)
    (x : K) :
    ∑ j, (divisor y j)⁻¹ * ∏ i ∈ univ.erase j, (1 - x / y i) = 1 := by
  have hu : (univ : Finset (Fin q)).Nonempty := ⟨⟨0,hq⟩,mem_univ _⟩
  have he := congrArg (Polynomial.eval x) (Lagrange.sum_basis hy.injOn hu)
  rw [Polynomial.eval_finsetSum,Polynomial.eval_one] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro j _
  rw [Lagrange.basis,Polynomial.eval_prod,divisor,← prod_inv_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [Lagrange.basisDivisor,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C,one_sub_div (hn i),one_sub_div (hn i),
    ← div_eq_inv_mul,div_div_div_cancel_right₀ (hn i),← neg_sub x (y i),
    ← neg_sub (y j) (y i),neg_div_neg_eq,div_eq_inv_mul]

theorem sum_residues (hq : 0 < q) (hn : ∀ i, y i ≠ 0) (hy : Function.Injective y) :
    ∑ j, (divisor y j)⁻¹ = 1 := by
  simpa using basis_partition hq hn hy 0

theorem partial_fractions (hq : 0 < q) (hn : ∀ i, y i ≠ 0) (hy : Function.Injective y)
    (x : K) (hx : ∀ i, x ≠ y i) :
    ∏ i, (1 - x / y i)⁻¹ = ∑ j, (divisor y j)⁻¹ * (1 - x / y j)⁻¹ := by
  have hl (j) : 1 - x / y j ≠ 0 := sub_ne_zero.mpr fun he ↦
    hx j ((div_eq_one_iff_eq (hn j)).mp he.symm)
  rw [prod_inv_distrib]
  have hp : ∏ i, (1 - x / y i) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ hl _
  apply mul_left_cancel₀ hp
  rw [mul_inv_cancel₀ hp,mul_sum]
  refine Eq.trans (basis_partition hq hn hy x).symm ?_
  apply sum_congr rfl
  intro j _
  rw [← prod_erase_mul _ (fun i ↦ 1 - x / y i) (mem_univ j)]
  have := hl j
  field_simp

end

structure Torus (q : ℕ) where
  y : Fin q → ℂ
  nz : ∀ j, y j ≠ 0
  distinct : Function.Injective y

abbrev Rat := RatFunc ℂ
def geo (z : ℂ) : Rat := (1 - RatFunc.X / RatFunc.C z)⁻¹

theorem rat_ne (x : ℂ) : RatFunc.X ≠ RatFunc.C x := by
  rw [← RatFunc.algebraMap_X,← RatFunc.algebraMap_C]
  exact fun h ↦ Polynomial.X_ne_C _ (RatFunc.algebraMap_injective ℂ h)

theorem rat_nz {x : ℂ} (h : x ≠ 0) : (RatFunc.C x : Rat) ≠ 0 :=
  fun he ↦ h (RatFunc.C_injective (he.trans (map_zero _).symm))

theorem Torus.fractions (Y : Torus q) (hq : 0 < q) :
    (∏ i, geo (Y.y i)) = ∑ j, (divisor Y.y j)⁻¹ • geo (Y.y j) := by
  have h := partial_fractions (y := RatFunc.C ∘ Y.y) hq (fun i ↦ rat_nz (Y.nz i))
    (RatFunc.C_injective.comp Y.distinct) RatFunc.X (fun i ↦ rat_ne _)
  simpa only [Function.comp_apply,geo,divisor,Algebra.smul_def,RatFunc.algebraMap_eq_C,
    map_inv₀,map_prod,map_sub,map_one,map_div₀] using h

/-! ## Extraction in the specified annuli

For a cut B in the order of the lower variables, the contour encloses
the origin and the poles in B. Only Laurent monomials and the expansions
at simple poles are required. -/

structure Laurent (q : ℕ) where
  take : Torus q → (Fin q → Prop) → ℤ → Rat →ₗ[ℂ] ℂ
  one : ∀ Y B d, take Y B d 1 = if d = 0 then 1 else 0
  shift : ∀ Y B d k u, take Y B d (RatFunc.X ^ (k:ℤ) * u) = take Y B (d-k) u
  geometric : ∀ Y B d j, take Y B d (geo (Y.y j)) =
    (if 0 ≤ d then Y.y j ^ (-d) else 0) - (if B j then Y.y j ^ (-d) else 0)

def beforeAll (q : ℕ) : Fin q → Prop := fun _ ↦ False
def afterAll (q : ℕ) : Fin q → Prop := fun _ ↦ True

namespace Laurent
variable (P : Laurent q) (Y : Torus q)

def row (B : Fin q → Prop) (d : ℤ) := P.take Y B d (∏ i, geo (Y.y i))

theorem coeff (hq : 0 < q) (B : Fin q → Prop) (d : ℤ) :
    P.row Y B d = ∑ j, (divisor Y.y j)⁻¹ *
      ((if 0 ≤ d then Y.y j ^ (-d) else 0) - (if B j then Y.y j ^ (-d) else 0)) := by
  simp only [row,Y.fractions hq,map_sum,map_smul,smul_eq_mul,P.geometric]

theorem inside (d : ℤ) (hd : d ≤ 0) :
    P.row Y (beforeAll q) d = if d = 0 then 1 else 0 := by
  by_cases hq : 0 < q
  · rw [P.coeff Y hq]
    rcases hd.eq_or_lt with rfl|h
    · simpa [beforeAll] using sum_residues hq Y.nz Y.distinct
    simp [beforeAll,not_le.mpr h,h.ne]
  obtain rfl : q = 0 := by omega
  simp [row,P.one]

theorem difference (B : Fin q → Prop) (d : ℤ) :
    P.row Y B d - P.row Y (afterAll q) d =
      ∑ j, if B j then 0 else (divisor Y.y j)⁻¹ * Y.y j ^ (-d) := by
  by_cases hq : 0 < q
  · rw [P.coeff Y hq,P.coeff Y hq,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : B j <;> by_cases hd : 0 ≤ d <;> simp [afterAll,h,hd]
  obtain rfl : q = 0 := by omega
  simp [row,P.one]

def residue (Y : Torus q) (d : ℤ) (B : Fin q → Prop) (j : Fin q) :=
  if B j then (0:ℂ) else (divisor Y.y j)⁻¹ * Y.y j ^ (-d)

theorem row_diff (B : Fin q → Prop) (d n : ℤ) :
    P.row Y B (d-n) - P.row Y (afterAll q) (d-n) =
      ∑ j, residue Y d B j * Y.y j ^ n := by
  rw [P.difference]
  apply sum_congr rfl
  intro j _
  rw [show -(d-n) = -d+n by omega,zpow_add₀ (Y.nz j),residue]
  split <;> ring

end Laurent
end

section
variable {p q n h : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {I J U V : Columns} {w c : Column} {D S T : Rows} {A : Order q} {s : Table q}
  {t a b k r z : ℤ} {f g : ℤ → ℤ} {α β : Type} {L E : Multiset ℤ}
variable (P : Laurent q) (Y : Torus q) (u : Fin q → ℤ) (d : Fin h → ℤ)
  (B : Fin q → Fin q → Prop)

/-! ## Two block row operations on the upper alternant -/

namespace Laurent

def index (d : Fin h → ℤ) : Index q h → ℤ :=
  Sum.elim (fun j ↦ (h:ℤ) + 1 + j.val) d

def sample (u : Fin q → ℤ) (d : Fin h → ℤ) (B : Fin q → Fin q → Prop) :=
  Matrix.of (fun i (j : Index q h) ↦ P.row Y (B i) (u i - index d j))

def tailRows (d : Fin h → ℤ) (C : Fin q → Prop) :=
  Matrix.of (fun i (j : Index q h) ↦ P.row Y C (d i - index d j))

def powers (d : Fin h → ℤ) :=
  Matrix.of (fun i (j : Index q h) ↦ Y.y i ^ index d j)

def residues (u : Fin q → ℤ) (B : Fin q → Fin q → Prop) :=
  Matrix.of (fun i j ↦ residue Y (u i) (B i) j)

def selector (e : Fin q → Fin h) : Matrix (Fin q) (Fin h) ℂ :=
  Matrix.of fun i j ↦ if e i = j then 1 else 0

theorem eliminate (e : Fin q → Fin h) (he : ∀ i, u i = d (e i)) :
    P.sample Y u d B = residues Y u B * powers Y d +
      selector e * P.tailRows Y d (afterAll q) := by
  ext i j
  simp only [sample,Matrix.add_apply,Matrix.mul_apply,residues,powers,selector,tailRows,
    Matrix.of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  rw [← P.row_diff,he i,sub_add_cancel]

theorem factor (e : Fin q → Fin h) (he : ∀ i, u i = d (e i)) :
    (Matrix.fromRows (P.sample Y u d B) (P.tailRows Y d (afterAll q))).det =
      (residues Y u B).det *
      (Matrix.fromRows (powers Y d) (P.tailRows Y d (afterAll q))).det := by
  let A := Matrix.fromBlocks (residues Y u B) (selector e) 0 (1 : Matrix (Fin h) (Fin h) ℂ)
  have ha : A.det = (residues Y u B).det := by
    unfold A
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
  rw [← ha,← Matrix.det_mul]
  unfold A
  rw [Matrix.fromBlocks_mul_fromRows,Matrix.zero_mul,zero_add,Matrix.one_mul,P.eliminate _ _ _ _ e he]

theorem move_in :
    (Matrix.fromRows (powers Y d) (P.tailRows Y d (afterAll q))).det =
      (Matrix.fromRows (powers Y d) (P.tailRows Y d (beforeAll q))).det := by
  let R := Matrix.of (fun i j ↦ residue Y (d i) (beforeAll q) j)
  let A := Matrix.fromBlocks (1 : Matrix (Fin q) (Fin q) ℂ) 0 R (1 : Matrix (Fin h) (Fin h) ℂ)
  have ha : A.det = 1 := by
    unfold A
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,mul_one]
  have hr : R * powers Y d + P.tailRows Y d (afterAll q) = P.tailRows Y d (beforeAll q) := by
    ext i j
    simp only [R,powers,tailRows,Matrix.add_apply,Matrix.mul_apply,Matrix.of_apply]
    rw [← P.row_diff,sub_add_cancel]
  conv_lhs => rw [← one_mul (Matrix.det _),← ha,← Matrix.det_mul]
  unfold A
  rw [Matrix.fromBlocks_mul_fromRows,Matrix.one_mul,Matrix.one_mul,Matrix.zero_mul,add_zero,hr]

/-! ## The unit triangular block and the Vandermonde block -/

def triangular (d : Fin h → ℤ) : Matrix (Fin h) (Fin h) ℂ :=
  Matrix.of fun i j ↦ P.row Y (beforeAll q) (d i - d j)

theorem triangular_det (hd : StrictMono d) : (P.triangular Y d).det = 1 := by
  have hl : (P.triangular Y d).IsLowerTriangular := by
    intro i j h
    have he := sub_neg.mpr (hd (show i < j from h))
    rw [triangular,Matrix.of_apply,P.inside _ _ he.le,if_neg he.ne]
  rw [Matrix.det_of_isLowerTriangular _ hl]
  exact prod_eq_one (fun i _ ↦ by rw [triangular,Matrix.of_apply,sub_self,
    P.inside _ _ le_rfl,if_pos rfl])

def vand (h : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦ Y.y i ^ ((h:ℤ)+1+(j.val:ℤ))

theorem vand_det (h : ℕ) :
    (vand Y h).det = (∏ i, Y.y i ^ ((h:ℤ)+1)) * ∏ i, ∏ j > i, (Y.y j - Y.y i) := by
  have he : vand Y h = Matrix.diagonal (fun i ↦ Y.y i ^ ((h:ℤ)+1)) *
      Matrix.vandermonde Y.y := by
    ext i j
    rw [Matrix.diagonal_mul,Matrix.vandermonde_apply,vand,Matrix.of_apply,
      zpow_add₀ (Y.nz _),zpow_natCast]
  rw [he,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_vandermonde]

theorem blocks (hd : ∀ i, d i ≤ i.val + (1:ℤ)) :
    Matrix.fromRows (powers Y d) (P.tailRows Y d (beforeAll q)) =
      Matrix.fromBlocks (vand Y h) (Matrix.of fun i j ↦ Y.y i ^ d j) 0 (P.triangular Y d) := by
  ext (i|i) (j|j)
  · rfl
  · rfl
  · have hh : d i - ((h:ℤ)+1+j.val) < 0 := by have := hd i; omega
    change P.row Y _ (d i - ((h:ℤ)+1+j.val)) = (0:ℂ)
    rw [P.inside _ _ hh.le,if_neg hh.ne]
  rfl

theorem reduced (hd : StrictMono d) (hb : ∀ i, d i ≤ i.val + (1:ℤ))
    (he : ∀ i, ∃ j, u i = d j) :
    (Matrix.fromRows (P.sample Y u d B) (P.tailRows Y d (afterAll q))).det =
      (residues Y u B).det * (vand Y h).det := by
  choose e he using he
  rw [P.factor Y u d B e he,P.move_in,P.blocks Y d hb,
    Matrix.det_fromBlocks_zero₂₁,P.triangular_det Y d hd,mul_one]

end Laurent
end

end Upq.Aq.Pf

end
