import AlgebraicFPP.UnitaryAngularCost

/-! Weights of the product of the compact block groups and their central values. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- Compact weights of the direct product of the definite row groups. -/
abbrev BlockWeight :=
  ∀ k : Fin d.length, UnitaryWeight (d.block k).topSize (d.block k).bottomSize

/-- A row of the compact block in its original order. -/
def rowAxis {m n r : ℕ} (b : Fin m → Fin n) (k : Fin n)
    (hk : (Finset.univ.filter fun i ↦ b i = k).card = r) : Fin r → Fin m :=
  fun i ↦ ((Finset.univ.filter fun j ↦ b j = k).orderIsoOfFin hk i).val

theorem rowAxis_block {m n r : ℕ} (b : Fin m → Fin n) (k : Fin n)
    (hk : (Finset.univ.filter fun i ↦ b i = k).card = r) (i : Fin r) :
    b (rowAxis b k hk i) = k :=
  (Finset.mem_filter.mp
    (((Finset.univ.filter fun j ↦ b j = k).orderIsoOfFin hk) i).property).2

theorem sum_rowAxis {m n : ℕ} (b : Fin m → Fin n) (r : Fin n → ℕ)
    (hk : ∀ k, (Finset.univ.filter fun i ↦ b i = k).card = r k)
    (f : Fin m → ℂ) :
    (∑ k : Fin n, ∑ i : Fin (r k), f (rowAxis b k (hk k) i)) = ∑ i, f i := by
  have he (k : Fin n) : (∑ i : Fin (r k), f (rowAxis b k (hk k) i)) =
      ∑ i : Fin m, if b i = k then f i else 0 := by
    let S := Finset.univ.filter fun i ↦ b i = k
    rw [← Finset.sum_filter]
    rw [← Finset.sum_attach S f]
    exact Equiv.sum_comp (S.orderIsoOfFin (hk k)).toEquiv (fun j ↦ f j.val)
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

/-- Evaluation of a compact weight on an arbitrary diagonal element. -/
def blockWeightEval (hd : d.IsValid) (μ : d.BlockWeight) (x : Fin (p+q) → ℂ) : ℂ :=
  ∑ k, ((∑ i, ((μ k).top i : ℂ) *
      x (finSumFinEquiv (.inl (rowAxis d.topBlock k (hd.2.2.1 k) i)))) +
    ∑ j, ((μ k).bottom j : ℂ) *
      x (finSumFinEquiv (.inr (rowAxis d.bottomBlock k (hd.2.2.2.1 k) j))))

/-- The scalar infinitesimal central direction of the indicated block. -/
def centralAxis (k : Fin d.length) (i : Fin (p+q)) : ℂ :=
  if d.coordinateBlock i = k then 1 else 0

theorem blockWeightEval_centre (hd : d.IsValid) (μ : d.BlockWeight) (k : Fin d.length) :
    d.blockWeightEval hd μ (d.centralAxis k) = (coordinateSum (μ k) : ℂ) := by
  unfold blockWeightEval
  rw [Finset.sum_eq_single k]
  · simp [centralAxis,coordinateBlock,rowAxis_block,coordinateSum]
  · intro l _ h
    simp [centralAxis,coordinateBlock,rowAxis_block,h]
  · simp

end UnitaryBlockDatum

end ClassicalFPP
