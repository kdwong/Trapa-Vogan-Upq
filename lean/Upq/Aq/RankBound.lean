import Upq.Aq.ActionGram

/-! # Moving the first position to the coefficient space -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Aq
open Angular Angular.Space
variable {p q d : ℕ} {C : Coeff q} {A : Order q} {L M : Space q} {t : ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p q V}

section
variable {x y : (L.power (d+1)).V}

theorem rebase_equiv (d : ℕ) : L.rebase d ∈ (L.power (d+1)).intertwiners (L.defining.power d).E :=
  fun ij x ↦ (L.peel_equiv L.defining LinearMap.id (fun _ _ _ ↦ rfl) d ij.1 ij.2 x).symm

theorem rebase_inner (L : Space q) (x y : (L.power (d+1)).V) :
    ⟪L.rebase d x,L.rebase d y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [L.defining.power_inner,(L.power d).bundle_inner]
  simp_rw [L.rebase_entry,L.bundle_inner,L.column_apply,L.entry_cons,L.power_inner]
  rw [sum_comm]

theorem rebase_elementary (L : Space q) (J : Indices d q) (a : Fin q) (v : L.V) :
    adjoint (L.rebase d) (L.defining.elementary J (L.insertAt a v)) =
      L.elementary (Minor.head a J) v := by
  apply ext_inner_left ℂ
  intro z
  rw [adjoint_inner_right,elementary_inner,elementary_inner,rebase_entry,insert_inner,column_apply]

theorem rebase_signed (hx : L.Signed (d := d+1) (-1) x) :
    L.defining.Signed (d := d) (-1) (L.rebase d x) := by
  intro i j h
  unfold Space.rebase
  rw [← L.peel_swap,hx.negated ((Fin.succ_injective _).ne h),map_neg]
  simp

theorem rebase_P_signed (hx : L.Signed (d := d+1) (-1) x) (A : Order q) (z : ℝ) :
    L.defining.Signed (d := d) (-1) (L.rebase d (A.P (L.power d) z x)) := by
  intro i j h
  have he : swap i.succ j.succ 0 = 0 :=
    swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
  unfold Space.rebase
  rw [← L.peel_swap,L.shuffle_P he,hx.negated ((Fin.succ_injective _).ne h),map_neg,map_neg]
  simp

theorem rebase_product (A : Order q) (L : Space q) (a : ℤ) (x : (L.power (d+1)).V) :
    L.rebase d (A.others L a d x) =
      A.fused L.defining a (-1) d (L.rebase d x) := by
  exact A.peel_others L L.defining LinearMap.id (fun _ _ _ ↦ rfl) a x

theorem rebase_form (hl : L.Rational) (A : Order q) (a : ℤ)
    (hx : L.Signed (d := d+1) (-1) x) (hy : L.Signed (d := d+1) (-1) y) :
    ⟪A.H (L.power (d+1)) (A.fused L a (-1) (d+1) y),x⟫_ℂ =
    ⟪A.H (L.defining.power d) (A.fused L.defining a (-1) d
      (L.rebase d (A.P (L.power d) (a-d) y))),L.rebase d x⟫_ℂ := by
  rw [← L.shuffle_inner (finRotate _) _ x,← Order.shuffle_H hl,A.rotate_fused,
    hy.permuted,hx.permuted,map_smul,map_smul,map_smul,← rebase_product,
    opposition_map (hl.power _) (hl.defining.power _) _ (fun i j v ↦ (rebase_equiv d (L := L) (i,j) v).symm),rebase_inner]
  rcases parity_cases (finRotate (d+1)) with h|h <;> simp [h]
end

namespace Realization
variable {U : Realization A C E t} {S T : (L.power d).V →ₗ[ℂ] C.V} {x y : (L.power d).V}

/-! ## Trace on the compact multiplicity space of an exterior action -/

theorem pos (U : Realization A C E t) : C.Positive U.H := by
  intro x hx
  rw [U.metric]
  exact U.positive _ ((map_ne_zero_iff _ U.inj).mpr hx)

def array (U : Realization A C E t) (L : Space q) {d : ℕ}
    (S : (L.power d).V →ₗ[ℂ] C.V) (v : L.V) (J : Indices d q) :=
  U.ι (S (L.elementary J v))

theorem alternating (hl : L.Rational) (hs : U.represents (L.power d) S x)
    (hx : L.Signed (d := d) (-1) x) (v : L.V) : Minor.Alt (U.array L S v) := by
  intro i j h B
  let N := L.power d
  have hn := hl.power d
  have h₁ := U.toCorrespondence.push hn hn hs _ (fun ab v ↦ (L.shuffle_equiv (swap i j) ab.1 ab.2 v).symm)
  have he : adjoint (L.shuffle (swap i j)) = L.shuffle (swap i j) := by
    apply LinearMap.ext
    intro u
    apply ext_inner_right ℂ
    intro w
    rw [adjoint_inner_left,shuffle_adjoint,swap_inv]
  rw [he,hx.negated h] at h₁
  have hf : -LinearMap.id ∈ (L.power d).intertwiners (L.power d).E := by
    intro ij u
    simp only [LinearMap.neg_apply, LinearMap.id_apply, map_neg]
  have h₂ := U.natural hn hn _ _ hs _ hf
  rw [map_neg,adjoint_id,LinearMap.neg_apply,id_apply] at h₂
  have hh := U.toCorrespondence.coincide U.pos hn h₁ h₂
  have hw := LinearMap.congr_fun hh (L.elementary B v)
  rw [comp_apply,comp_apply,L.shuffle_elementary,swap_inv,LinearMap.neg_apply,id_apply,map_neg] at hw
  rw [array,array,hw,map_neg]

def minorMap (U : Realization A C E t) (L : Space q) (I : Indices d p)
    (S : (L.power d).V →ₗ[ℂ] C.V) : L.V →ₗ[ℂ] V :=
  Minor.act E I ∘ₗ LinearMap.pi (fun J ↦ U.ι ∘ₗ S ∘ₗ L.elementary J)

theorem minor_apply (U : Realization A C E t) (L : Space q) (I : Indices d p)
    (S : (L.power d).V →ₗ[ℂ] C.V) (v : L.V) :
    U.minorMap L I S v = Minor.act E I (U.array L S v) := rfl

def pairing (U : Realization A C E t) (L : Space q)
    (S T : (L.power d).V →ₗ[ℂ] C.V) :=
  ∑ I : Indices d p, tracePair L U.K (U.minorMap L I S) (U.minorMap L I T)

theorem pairing_sum (U : Realization A C E t) (L : Space q)
    (S T : (L.power d).V →ₗ[ℂ] C.V) :
    U.pairing L S T = ∑ i, Minor.gram E U.K
      (U.array L S (stdOrthonormalBasis ℂ L.V i)) (U.array L T (stdOrthonormalBasis ℂ L.V i)) := by
  simp only [pairing,tracePair_apply,minor_apply,Minor.gram]
  rw [sum_comm]

theorem pairing_zero (U : Realization A C E t) (L : Space q) (S T : L.V →ₗ[ℂ] C.V) :
    U.pairing (d := 0) L S T = tracePair L U.H S T := by
  rw [pairing]
  have : Unique (Indices 0 p) := inferInstance
  rw [Fintype.sum_unique]
  simp only [tracePair_apply,U.metric]
  rfl

/-! ## Proposition 24.1 for pure exterior powers -/

section

variable {S T : (L.power (d+1)).V →ₗ[ℂ] C.V} {x y : (L.power (d+1)).V}

def reduced (L : Space q) (S : (L.power (d+1)).V →ₗ[ℂ] C.V) :=
  S.comp (adjoint (L.rebase d))

theorem reduced_array (U : Realization A C E t) (L : Space q)
    (S : (L.power (d+1)).V →ₗ[ℂ] C.V) (v : L.V) (a : Fin q) :
    U.array L.defining (reduced L S) (L.insertAt a v) =
    fun B ↦ U.array L S v (Minor.head a B) := by
  funext B
  rw [array,reduced,comp_apply,rebase_elementary]
  rfl

theorem reduced_poly (U : Realization A C E t) (L : Space q)
    (T : (L.power (d+1)).V →ₗ[ℂ] C.V) (v : L.V) (a : Fin q) :
    U.array L.defining (reduced L (C.auxiliary (L.power d) (t-d) T)) (L.insertAt a v) =
    fun B ↦ ∑ b, quad E d a b (U.array L T v (Minor.head b B)) := by
  rw [reduced_array]
  funext B
  have he (b) : L.elementary (Minor.head b B) v = (L.power d).insertAt b (L.elementary B v) := by
    rw [elementary_next,Minor.head_zero,Minor.head,Fin.tail_cons]
  simp only [array,he,Coeff.auxiliary_apply,map_sum,U.coeff]

theorem pairing_step (hl : L.Rational) (ht : U.represents (L.power (d+1)) T y)
    (hy : L.Signed (d := d+1) (-1) y) (S : (L.power (d+1)).V →ₗ[ℂ] C.V) :
    U.pairing L S T =
      U.pairing L.defining (reduced L S) (reduced L (C.auxiliary (L.power d) (t-d) T)) := by
  rw [pairing_sum,pairing]
  have tensor (R T : L.defining.V →ₗ[ℂ] V) :
      tracePair L.defining U.K R T = ∑ a, tracePair L U.K (L.columns R a) (L.columns T a) :=
    trace_tensor L U.K R T
  simp only [tensor]
  simp only [tracePair_apply,Space.columns,comp_apply]
  have he (v : L.V) := Minor.gram_step U.units U.unitAdjoint (U.alternating hl ht hy v)
    (fun _ ↦ U.fixed _) (U.array L S v)
  simp only [he]
  simp only [Minor.gram]
  rw [sum_comm (s := (univ : Finset (Indices d p)))]
  simp_rw [sum_comm (s := (univ : Finset (Indices d p)))]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro I _
  rw [minor_apply,minor_apply,reduced_array,reduced_poly]

end

theorem gram_formula (hl : L.Rational)
    (hs : U.represents (L.power d) S x) (ht : U.represents (L.power d) T y)
    (hx : L.Signed (d := d) (-1) x) (hy : L.Signed (d := d) (-1) y) :
    U.pairing L S T = ⟪A.H (L.power d) (A.fused L t (-1) d y),x⟫_ℂ := by
  induction d generalizing L with
  | zero =>
    rw [pairing_zero]
    exact U.trace hl hs ht
  | succ d ih =>
    rw [pairing_step hl ht hy,rebase_form hl A t hx hy]
    exact ih hl.defining
      (U.toCorrespondence.push (hl.power _) (hl.defining.power _) hs _ (rebase_equiv d))
      (U.toCorrespondence.push (hl.power (d+1)) (hl.defining.power d) (U.poly (hl.power _) ht (t-d))
        _ (rebase_equiv d))
      (rebase_signed hx) (rebase_P_signed hy A _)

theorem above (hl : L.Rational) (hd : p < d) (hx : x ∈ (L.power d).weight A.γ)
    (hs : L.Signed (d := d) (-1) x) (U : Realization A C E t) :
    ⟪A.H (L.power d) (A.fused L t (-1) d x),x⟫_ℂ = 0 := by
  obtain ⟨S,hS⟩ := U.realize _ (hl.power _) _ hx
  rw [← U.gram_formula hl hS hS hs hs,pairing_sum]
  exact sum_eq_zero fun i _ ↦ Minor.gram_zero U.units (U.alternating hl hS hs _) hd _ _

end Realization

section
/-! ## The number of unused rows is at most the upper rank -/

open Opposition
theorem Realization.rank_bound {B : Order q} {D R : Rows}
    (U : Realization A C E t) (ha : A.Presents D) (hb : B.Presents R)
    (hp : Opposition.positive D) (ht : polynomial D t) (S : Order.Shift A B t d) : d ≤ p := by
  by_contra! h
  obtain ⟨L,hl⟩ := Space.External.simple hb.2.1
  obtain ⟨x,hx,hn,hs,hk⟩ := exterior_pieri ha.2.1 S.marks.ordered (S.simple hl)
  obtain ⟨c,hc,he⟩ := S.initial_nonzero ha hp ht hl hx hs hk hn
  rw [Order.Shift.form_apply,U.above (hl.rational.twist (-1)) h hx hs] at he
  exact hc.ne (by exact_mod_cast he)
end

end Upq.Aq

end
