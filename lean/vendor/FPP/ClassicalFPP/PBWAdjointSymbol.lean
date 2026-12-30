import ClassicalFPP.PBWLeadingMultiplication
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Tactic.NoncommRing

noncomputable section

open TauCeti.UniversalEnvelopingAlgebra MvPolynomial

namespace ClassicalFPP

variable {R L I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LinearOrder I]

local notation "U" => UniversalEnvelopingAlgebra R L

/-- The degree-`d` symbol in the polynomial coordinates of an ordered Lie algebra basis. -/
def pbwSymbol (b : Module.Basis I R L) (d : ℕ) : U →ₗ[R] MvPolynomial I R :=
  (homogeneousComponent d).comp b.pbwEval

theorem pbwSymbol_pbwBasis (b : Module.Basis I R L) (d : ℕ) (a : I →₀ ℕ) :
    pbwSymbol b d (b.pbwBasis a) = if a.degree = d then monomial a 1 else 0 := by
  change homogeneousComponent d (b.pbwEval (b.pbwBasis a)) = _
  rw [b.pbwEval_pbwBasis, homogeneousComponent_of_mem (isHomogeneous_monomial 1 rfl)]
  exact if_congr eq_comm rfl rfl

theorem pbwSymbol_eq_zero_of_mem_previous (b : Module.Basis I R L) {d : ℕ} {u : U}
    (hu : u ∈ pbwFiltrationPrevious R L d) : pbwSymbol b d u = 0 := by
  cases d with
  | zero =>
    rw [pbwFiltrationPrevious_zero, Submodule.mem_bot] at hu
    rw [hu, map_zero]
  | succ d =>
    rw [pbwFiltrationPrevious_succ, ← b.span_image_pbwBasis_eq_pbwFiltration] at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha, rfl⟩
      have h : a.degree ≠ d + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le ha)
      simp only [pbwSymbol_pbwBasis, h, if_false]
    | zero => exact map_zero _
    | add x y _ _ hx hy => simp only [map_add, hx, hy, add_zero]
    | smul r x _ hx => simp only [map_smul, hx, smul_zero]

private theorem coeff_pbwEval (b : Module.Basis I R L) (a : I →₀ ℕ) (u : U) :
    coeff a (b.pbwEval u) = b.pbwBasis.repr u a := by
  classical
  have h : (lcoeff R a).comp b.pbwEval = b.pbwBasis.coord a := by
    apply b.pbwBasis.ext
    intro c
    change coeff a (b.pbwEval (b.pbwBasis c)) = b.pbwBasis.repr (b.pbwBasis c) a
    rw [b.pbwEval_pbwBasis, coeff_monomial, Module.Basis.repr_self, Finsupp.single_apply]
  exact DFunLike.congr_fun h u

/-- An element in the degree-`d` filtration has zero symbol exactly when
it belongs to the preceding filtration. -/
theorem pbwSymbol_eq_zero_iff (b : Module.Basis I R L) {d : ℕ} {u : U}
    (hu : u ∈ pbwFiltration R L d) :
    pbwSymbol b d u = 0 ↔ u ∈ pbwFiltrationPrevious R L d := by
  constructor
  · intro hz
    have hzero (a : I →₀ ℕ) (ha : a.degree = d) : b.pbwBasis.repr u a = 0 := by
      have h := congrArg (coeff a) hz
      change coeff a (homogeneousComponent d (b.pbwEval u)) = coeff a 0 at h
      rwa [coeff_homogeneousComponent, if_pos ha, coeff_pbwEval b, coeff_zero] at h
    have hlt (a : I →₀ ℕ) (ha : a ∈ (b.pbwBasis.repr u).support) : a.degree < d :=
      lt_of_le_of_ne (b.mem_pbwFiltration_iff_pbwBasis_repr.mp hu a ha)
        (fun h ↦ Finsupp.mem_support_iff.mp ha (hzero a h))
    cases d with
    | zero =>
      rw [pbwFiltrationPrevious_zero, Submodule.mem_bot]
      apply b.pbwBasis.repr.injective
      rw [map_zero]
      ext a
      change b.pbwBasis.repr u a = 0
      by_contra h
      exact Nat.not_lt_zero _ (hlt a (Finsupp.mem_support_iff.mpr h))
    | succ d =>
      rw [pbwFiltrationPrevious_succ, b.mem_pbwFiltration_iff_pbwBasis_repr]
      exact fun a ha ↦ Nat.lt_succ_iff.mp (hlt a ha)
  · exact pbwSymbol_eq_zero_of_mem_previous b

private theorem pbwPrevious_mono : Monotone (pbwFiltrationPrevious R L) := by
  intro i j hij
  cases i with
  | zero => rw [pbwFiltrationPrevious_zero]; exact bot_le
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [pbwFiltrationPrevious_succ]
      exact pbwFiltration_mono R L (Nat.le_of_succ_le_succ hij)

private theorem pbwPrevious_mono_of_lt {i j : ℕ} (h : i < j) :
    pbwFiltration R L i ≤ pbwFiltrationPrevious R L j := by
  rw [← pbwFiltrationPrevious_succ]
  exact pbwPrevious_mono (Nat.succ_le_of_lt h)

private theorem pbwSymbol_mul_basis (b : Module.Basis I R L) {k l : ℕ}
    {a c : I →₀ ℕ} (ha : a.degree ≤ k) (hc : c.degree ≤ l) :
    pbwSymbol b (k + l) (b.pbwBasis a * b.pbwBasis c) =
      pbwSymbol b k (b.pbwBasis a) * pbwSymbol b l (b.pbwBasis c) := by
  have hm := pbwBasis_mul_leading b a c
  simp only [Finsupp.card_toMultiset_eq_degree] at hm
  have hz := pbwSymbol_eq_zero_of_mem_previous b
    (pbwPrevious_mono (Nat.add_le_add ha hc) hm)
  rw [map_sub, sub_eq_zero] at hz
  rw [hz, pbwSymbol_pbwBasis, pbwSymbol_pbwBasis, pbwSymbol_pbwBasis, map_add]
  by_cases h₁ : a.degree = k <;> by_cases h₂ : c.degree = l
  · simp [h₁, h₂, monomial_mul]
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · have h : a.degree + c.degree ≠ k + l := by omega
    simp [h₁, h₂, h]

/-- Multiplication in the PBW filtration is multiplication of the highest-degree polynomial
symbols in the associated graded algebra. -/
theorem pbwSymbol_mul (b : Module.Basis I R L) {k l : ℕ} {u v : U}
    (hu : u ∈ pbwFiltration R L k) (hv : v ∈ pbwFiltration R L l) :
    pbwSymbol b (k + l) (u * v) = pbwSymbol b k u * pbwSymbol b l v := by
  rw [← b.span_image_pbwBasis_eq_pbwFiltration] at hu hv
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨a, ha, rfl⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨c, hc, rfl⟩
      exact pbwSymbol_mul_basis b ha hc
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, hx, hy]
    | smul r x _ hx => simp [hx]
  | zero => simp
  | add x y _ _ hx hy => simp [add_mul, hx, hy]
  | smul r x _ hx => simp [hx]

local notation "ι" => UniversalEnvelopingAlgebra.ι R

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The symbol of a single Lie algebra generator, in the chosen basis. -/
def pbwLinearSymbol (b : Module.Basis I R L) : L →ₗ[R] MvPolynomial I R :=
  b.constr R X

theorem pbwSymbol_ι (b : Module.Basis I R L) (x : L) :
    pbwSymbol b 1 (ι x) = pbwLinearSymbol b x := by
  have h : (pbwSymbol b 1).comp (ι).toLinearMap = pbwLinearSymbol b := by
    apply b.ext
    intro i
    change pbwSymbol b 1 (ι (b i)) = b.constr R X (b i)
    rw [b.constr_basis, ← pow_one (ι (b i)), ← b.pbwBasis_single,
      pbwSymbol_pbwBasis, Finsupp.degree_single, if_pos rfl]
    rfl
  exact DFunLike.congr_fun h x

private theorem pbwSymbol_one (b : Module.Basis I R L) : pbwSymbol b 0 (1 : U) = 1 := by
  rw [← b.pbwBasis_zero, pbwSymbol_pbwBasis, map_zero, if_pos rfl]
  exact C_1

/-- The derivation on the polynomial symbols induced by the Lie bracket with `x`. -/
def pbwAdjointDerivation (b : Module.Basis I R L) (x : L) :
    Derivation R (MvPolynomial I R) (MvPolynomial I R) :=
  mkDerivation R fun i ↦ pbwLinearSymbol b ⁅x, b i⁆

omit [LinearOrder I] in
private theorem pbwAdjointDerivation_linearSymbol (b : Module.Basis I R L) (x y : L) :
    pbwAdjointDerivation b x (pbwLinearSymbol b y) = pbwLinearSymbol b ⁅x, y⁆ := by
  have h : (pbwAdjointDerivation b x).toLinearMap.comp (pbwLinearSymbol b) =
      (pbwLinearSymbol b).comp (LieAlgebra.ad R L x) := by
    apply b.ext
    intro i
    change pbwAdjointDerivation b x (b.constr R X (b i)) = pbwLinearSymbol b ⁅x, b i⁆
    rw [b.constr_basis, pbwAdjointDerivation, mkDerivation_X]
  exact DFunLike.congr_fun h y

/-- The commutator with the image of a Lie element in its enveloping algebra. -/
def envelopingAdjoint (x : L) : U →ₗ[R] U :=
  LinearMap.mulLeft R (ι x) - LinearMap.mulRight R (ι x)

@[simp] theorem envelopingAdjoint_apply (x : L) (u : U) :
    envelopingAdjoint x u = ι x * u - u * ι x := rfl

private theorem envelopingAdjoint_ι (x y : L) :
    envelopingAdjoint x (ι y) = ι ⁅x, y⁆ := by
  rw [envelopingAdjoint_apply, (ι).map_lie, Ring.lie_def]

private theorem envelopingAdjoint_mul (x : L) (u v : U) :
    envelopingAdjoint x (u * v) = envelopingAdjoint x u * v + u * envelopingAdjoint x v := by
  simp only [envelopingAdjoint_apply]
  noncomm_ring

private theorem pbwSymbol_adjoint_word (b : Module.Basis I R L) (x : L) (w : List L) :
    let u := (w.map ⇑(ι)).prod
    envelopingAdjoint x u ∈ pbwFiltration R L w.length ∧
      pbwSymbol b w.length (envelopingAdjoint x u) =
        pbwAdjointDerivation b x (pbwSymbol b w.length u) := by
  induction w with
  | nil =>
    simp [pbwSymbol_one]
  | cons y w ih =>
    let u := (w.map ⇑(ι)).prod
    have h := prod_map_ι_mem_pbwFiltration (R := R) (L := L) (l := w) le_rfl
    have he : (y :: w).length = 1 + w.length := by simp [Nat.add_comm]
    have hy := ι_mem_pbwFiltration_one R L y
    have hxy := ι_mem_pbwFiltration_one R L ⁅x, y⁆
    simp only [he, List.map_cons, List.prod_cons, envelopingAdjoint_mul, envelopingAdjoint_ι]
    refine ⟨(pbwFiltration R L (1 + w.length)).add_mem
      (mul_mem_pbwFiltration R L hxy h) (mul_mem_pbwFiltration R L hy ih.1), ?_⟩
    rw [map_add, pbwSymbol_mul b hxy h, pbwSymbol_mul b hy ih.1, pbwSymbol_mul b hy h]
    simp only [pbwSymbol_ι, Derivation.leibniz, pbwAdjointDerivation_linearSymbol, ih.2,
      smul_eq_mul]
    ring

/-- The enveloping adjoint action preserves the PBW filtration and induces the
derivation of the polynomial symbols given by the Lie bracket. -/
theorem pbwSymbol_envelopingAdjoint (b : Module.Basis I R L) (x : L)
    {d : ℕ} {u : U} (hu : u ∈ pbwFiltration R L d) :
    envelopingAdjoint x u ∈ pbwFiltration R L d ∧
      pbwSymbol b d (envelopingAdjoint x u) =
        pbwAdjointDerivation b x (pbwSymbol b d u) := by
  let T := (pbwSymbol b d).comp (envelopingAdjoint x) -
    (pbwAdjointDerivation b x).toLinearMap.comp (pbwSymbol b d)
  let W := (pbwFiltration R L d).comap (envelopingAdjoint x) ⊓ T.ker
  have hW : pbwFiltration R L d ≤ W := by
    apply (pbwFiltration_le_iff R L).mpr
    intro w hw
    have e := pbwSymbol_adjoint_word b x w
    refine ⟨pbwFiltration_mono R L hw e.1, LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)⟩
    change pbwSymbol b d (envelopingAdjoint x (w.map ⇑(ι)).prod) =
      pbwAdjointDerivation b x (pbwSymbol b d (w.map ⇑(ι)).prod)
    by_cases he : w.length = d
    · subst d
      exact e.2
    · have hlt : w.length < d := lt_of_le_of_ne hw he
      have hp := pbwPrevious_mono_of_lt (R := R) (L := L) hlt
      rw [pbwSymbol_eq_zero_of_mem_previous b (hp e.1),
        pbwSymbol_eq_zero_of_mem_previous b (hp (prod_map_ι_mem_pbwFiltration R L le_rfl)),
        map_zero]
  exact ⟨(hW hu).1, sub_eq_zero.mp (LinearMap.mem_ker.mp (hW hu).2)⟩

/-- The degree-`d` symbols of elements of an enveloping-algebra ideal. -/
def pbwIdealSymbols (b : Module.Basis I R L) (J : Ideal U) (d : ℕ) :
    Submodule R (MvPolynomial I R) :=
  ((J.restrictScalars R) ⊓ pbwFiltration R L d).map (pbwSymbol b d)

/-- For a two-sided ideal the symbol spaces are preserved by adjoint
derivations in every degree. -/
theorem pbwAdjointDerivation_mem_idealSymbols (b : Module.Basis I R L)
    (J : Ideal U) [J.IsTwoSided] (x : L) {d : ℕ} {f : MvPolynomial I R}
    (hf : f ∈ pbwIdealSymbols b J d) :
    pbwAdjointDerivation b x f ∈ pbwIdealSymbols b J d := by
  obtain ⟨u, ⟨hu, hF⟩, rfl⟩ := hf
  obtain ⟨hF', hs⟩ := pbwSymbol_envelopingAdjoint b x hF
  have hJ : envelopingAdjoint x u ∈ J :=
    J.sub_mem (J.mul_mem_left (ι x) hu) (Ideal.mul_mem_right (ι x) J hu)
  exact ⟨envelopingAdjoint x u, ⟨hJ, hF'⟩, hs⟩

/-- A nonzero enveloping-algebra ideal has a nonzero space of PBW symbols. -/
theorem exists_pbwIdealSymbols_ne_bot (b : Module.Basis I R L)
    (J : Ideal U) (hJ : J ≠ ⊥) : ∃ d, pbwIdealSymbols b J d ≠ ⊥ := by
  classical
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have hd := exists_mem_pbwFiltration R L u
  let d := Nat.find hd
  have hF : u ∈ pbwFiltration R L d := Nat.find_spec hd
  refine ⟨d, (Submodule.ne_bot_iff _).mpr ⟨pbwSymbol b d u, ⟨u, ⟨hu, hF⟩, rfl⟩, ?_⟩⟩
  intro hz
  have hp := (pbwSymbol_eq_zero_iff b hF).mp hz
  by_cases h0 : d = 0
  · rw [h0, pbwFiltrationPrevious_zero, Submodule.mem_bot] at hp
    exact hne hp
  · obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [he, pbwFiltrationPrevious_succ] at hp
    have hm : d ≤ e := Nat.find_min' hd hp
    omega

end ClassicalFPP

