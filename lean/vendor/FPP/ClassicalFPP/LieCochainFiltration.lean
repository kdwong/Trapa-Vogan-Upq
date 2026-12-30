import ClassicalFPP.LieCochainDifferential

noncomputable section

namespace ClassicalFPP.LieCochain

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

open scoped Classical in
private def outsideIndicator (L : Submodule ℂ W) (x : W) : ℕ :=
  if x ∈ L then 0 else 1

/-- The number of arguments of a tuple lying outside the indicated subspace. -/
def outsideCount (L : Submodule ℂ W) {n : ℕ} (v : Fin n → W) : ℕ :=
  ∑ i, outsideIndicator L (v i)

open scoped Classical in
theorem outsideCount_eq_card (L : Submodule ℂ W) {n : ℕ} (v : Fin n → W) :
    outsideCount L v = Fintype.card {i : Fin n // v i ∉ L} := by
  classical
  simp [outsideCount, outsideIndicator, Fintype.card_subtype, Finset.sum_ite]

theorem outsideCount_le_length (L : Submodule ℂ W) {n : ℕ} (v : Fin n → W) :
    outsideCount L v ≤ n := by
  classical
  calc
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ by unfold outsideIndicator; split <;> omega
    _ = n := by simp

theorem outsideCount_comp_equiv (L : Submodule ℂ W) {n m : ℕ}
    (e : Fin n ≃ Fin m) (v : Fin m → W) : outsideCount L (v ∘ e) = outsideCount L v :=
  Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

private theorem outsideCount_removeNth (L : Submodule ℂ W) {n : ℕ}
    (v : Fin (n + 1) → W) (i : Fin (n + 1)) :
    outsideCount L v = outsideIndicator L (v i) + outsideCount L (i.removeNth v) :=
  Fin.sum_univ_succAbove _ i

theorem outsideCount_lt_length_of_mem (L : Submodule ℂ W) {n : ℕ}
    (v : Fin n → W) (i : Fin n) (hi : v i ∈ L) : outsideCount L v < n := by
  classical
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [outsideCount_removeNth L v i, outsideIndicator, if_pos hi, zero_add]
    exact Nat.lt_succ_of_le (outsideCount_le_length L (i.removeNth v))

private theorem outsideCount_cons (L : Submodule ℂ W) {n : ℕ} (x : W) (v : Fin n → W) :
    outsideCount L (Matrix.vecCons x v) = outsideIndicator L x + outsideCount L v := by
  unfold outsideCount
  rw [Fin.sum_univ_succ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]

theorem outsideCount_append_of_mem (L : Submodule ℂ W) {a c : ℕ}
    (v : Fin a → W) (w : Fin c → W) (hv : ∀ i, v i ∈ L) :
    outsideCount L (Fin.append v w) = outsideCount L w := by
  classical
  unfold outsideCount
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, outsideIndicator, hv, if_true,
    Finset.sum_const_zero, zero_add]

theorem outsideCount_append_le_right (L : Submodule ℂ W) {a c : ℕ}
    (v : Fin a → W) (w : Fin c → W) (hv : ∀ i, v i ∈ L) :
    outsideCount L (Fin.append v w) ≤ c :=
  (outsideCount_append_of_mem L v w hv).trans_le (outsideCount_le_length L w)

/-- The descending filtration by the number of arguments transverse to a subspace. -/
def transverseCochainFiltration (L : Submodule ℂ W) (n p : ℕ) : Submodule ℂ (Cochain W V n) where
  carrier := {f | ∀ v, outsideCount L v < p → f v = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hf hg v hv ↦ by simp only [AlternatingMap.add_apply, hf v hv, hg v hv, add_zero]
  smul_mem' := fun c _ hf v hv ↦ by simp only [AlternatingMap.smul_apply, hf v hv, smul_zero]

theorem transverseCochainFiltration_antitone (L : Submodule ℂ W) (n : ℕ) :
    Antitone (transverseCochainFiltration (V := V) L n) :=
  fun _ _ hpq _ hf v hv ↦ hf v (hv.trans_le hpq)

theorem transverseCochainFiltration_eq_bot_of_gt (L : Submodule ℂ W) {n p : ℕ} (h : n < p) :
    transverseCochainFiltration (V := V) L n p = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  apply AlternatingMap.ext
  intro v
  exact hf v ((outsideCount_le_length L v).trans_lt h)

theorem insert_mem_transverseCochainFiltration
    (L : Submodule ℂ W) {x : W} (hx : x ∈ L) {n p : ℕ} {f : Cochain W V (n + 1)}
    (hf : f ∈ transverseCochainFiltration L (n + 1) p) :
    insert x f ∈ transverseCochainFiltration L n p := by
  classical
  intro v hv
  change f (Matrix.vecCons x v) = 0
  apply hf
  simpa only [outsideCount_cons, outsideIndicator, if_pos hx, zero_add] using hv

theorem domDomCongr_mem_transverseCochainFiltration (L : Submodule ℂ W)
    {n m p : ℕ} (e : Fin n ≃ Fin m) {f : Cochain W V n}
    (hf : f ∈ transverseCochainFiltration L n p) :
    f.domDomCongr e ∈ transverseCochainFiltration L m p := by
  intro v hv
  exact hf (v ∘ e) ((outsideCount_comp_equiv L e v).trans_lt hv)

private theorem actionDifferential_mem_transverseCochainFiltration
    (L : Submodule ℂ W) (ρ : W →ₗ[ℂ] Module.End ℂ V) {n p : ℕ}
    {f : Cochain W V n} (hf : f ∈ transverseCochainFiltration L n p) :
    actionDifferential ρ f ∈ transverseCochainFiltration L (n + 1) p := by
  intro v hv
  rw [actionDifferential_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi := outsideCount_removeNth L v i
  rw [hf (i.removeNth v) (by omega), map_zero, smul_zero]

private theorem bracketDifferential_mem_transverseCochainFiltration
    (L : Submodule ℂ W) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (hsk : ∀ x y, b y x = -b x y) (hL : ∀ {x y}, x ∈ L → y ∈ L → b x y ∈ L)
    {n p : ℕ} {f : Cochain W V (n + 1)}
    (hf : f ∈ transverseCochainFiltration L (n + 1) p) :
    bracketDifferential b f ∈ transverseCochainFiltration L (n + 2) p := by
  classical
  intro v hv
  rw [bracketDifferential_apply b hsk]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  have hi := outsideCount_removeNth L v i.castSucc
  have hj' := outsideCount_removeNth L (i.castSucc.removeNth v) j
  rw [Fin.removeNth_apply, Fin.succAbove_castSucc_of_le _ _ (Finset.mem_Ici.mp hj)] at hj'
  have hb : outsideIndicator L (b (v i.castSucc) (v j.succ)) ≤
      outsideIndicator L (v i.castSucc) + outsideIndicator L (v j.succ) := by
    by_cases hx : v i.castSucc ∈ L <;> by_cases hy : v j.succ ∈ L <;>
      simp [outsideIndicator, hx, hy, hL] <;> split <;> omega
  rw [hf _ (by rw [outsideCount_cons]; omega), smul_zero]

/-- The Chevalley–Eilenberg differential preserves the filtration associated to a
subspace closed under the bracket. -/
theorem differential_mem_transverseCochainFiltration
    (L : Submodule ℂ W) (ρ : W →ₗ[ℂ] Module.End ℂ V) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (hsk : ∀ x y, b y x = -b x y) (hL : ∀ {x y}, x ∈ L → y ∈ L → b x y ∈ L)
    {n p : ℕ} {f : Cochain W V n} (hf : f ∈ transverseCochainFiltration L n p) :
    differential ρ b n f ∈ transverseCochainFiltration L (n + 1) p := by
  cases n with
  | zero => exact actionDifferential_mem_transverseCochainFiltration L ρ hf
  | succ n =>
    exact (transverseCochainFiltration (V := V) L (n + 2) p).sub_mem
      (actionDifferential_mem_transverseCochainFiltration L ρ hf)
      (bracketDifferential_mem_transverseCochainFiltration L b hsk hL hf)

end ClassicalFPP.LieCochain
