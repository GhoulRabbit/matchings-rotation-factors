import MatchMoment
import MatchSchedule
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! Move a single height across the incidence operator and sum over
all labels. The right hand side vanishes because the height is centered.
The common tests then separate the labels, one at a time. -/

def inc (s : Bool) (c : Plan) (E : Set Space) (x : Space) : ℝ :=
  bit E ((back c).limit x) + sgn s * bit E x

theorem adjoint {E : Set Space} (he : MeasurableSet E) (c : Plan) (n : ℕ) :
    (∫ x, bit E x * H n ((forth c).limit x) ∂law) =
      ∫ x, bit E ((back c).limit x) * H n x ∂law := by
  have h := changeVar (forth c).limit_mp
    (((bit_meas he).comp (back c).limit_meas).mul (H_meas n))
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [inv_forth c] with x hx
  simp only [Function.comp_apply, hx]

theorem inc_int {E : Set Space} (he : MeasurableSet E) (s : Bool)
    (c : Plan) (n : ℕ) :
    Integrable (fun x => inc s c E x * H n x) law := by
  refine (H_int n).bdd_mul ?_ ⟨2, fun x => ?_⟩
  · exact (((bit_meas he).comp (back c).limit_meas).add
      (measurable_const.mul (bit_meas he))).aestronglyMeasurable
  · have e : |sgn s| = 1 := by cases s <;> simp [sgn]
    rw [Real.norm_eq_abs]
    unfold inc
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,e,one_mul]
    exact (add_le_add (bit_norm _ _) (bit_norm _ _)).trans (by norm_num)

theorem adjoint_delta {E : Set Space} (he : MeasurableSet E) (s)
    (c : Plan) (n) (hs : (c n).1 = s) :
    (∫ x, bit E x * delta c n x ∂law) = ∫ x, inc s c E x * H n x ∂law := by
  have I₁ : Integrable (fun x => bit E x * H n ((forth c).limit x)) law :=
    bit_mul_int he (((forth c).limit_mp.integrable_comp
       (H_meas n).aestronglyMeasurable).mpr (H_int n))
  have I₂ : Integrable (fun x => bit E ((back c).limit x) * H n x) law :=
    (H_int n).bdd_mul ((bit_meas he).comp (back c).limit_meas).aestronglyMeasurable
      ⟨1,fun x => (Real.norm_eq_abs _).trans_le (bit_norm _ _)⟩
  have I₃ := (bit_mul_int he (H_int n)).const_mul (sgn s)
  have e (x : Space) : bit E x * delta c n x =
      bit E x * H n ((forth c).limit x) + sgn s * (bit E x * H n x) := by
    unfold delta
    rw [hs]
    ring
  simp_rw [e, inc, add_mul, mul_assoc (sgn s)]
  rw [integral_add I₁ I₃, integral_add I₂ I₃, adjoint he]

variable {I : Type*} [Fintype I] {c : I → Plan} {E : I → Set Space}

def Equation (s : Bool) (c : I → Plan) (E : I → Set Space) (b : ℝ) : Prop :=
  ∀ᵐ x ∂law, (∑ i, inc s (c i) (E i) x) = b

theorem annihilate {s b} (hm : ∀ i, MeasurableSet (E i)) (he : Equation s c E b)
    (n) (hs : ∀ i, (c i n).1 = s) :
    (∑ i, ∫ x, bit (E i) x * delta (c i) n x ∂law) = 0 := by
  calc
    _ = ∑ i, ∫ x, inc s (c i) (E i) x * H n x ∂law :=
      Finset.sum_congr rfl fun i _ => adjoint_delta (hm i) s (c i) n (hs i)
    _ = ∫ x, ∑ i, inc s (c i) (E i) x * H n x ∂law :=
      (integral_finset_sum _ (fun i _ => inc_int (hm i) s (c i) n)).symm
    _ = ∫ x, b * H n x ∂law := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [← Finset.sum_mul, hx]
    _ = 0 := by rw [integral_const_mul, H_zero, mul_zero]

theorem test_bound {s b} (hm : ∀ i, MeasurableSet (E i)) (he : Equation s c E b)
    {i t n} (hr : Runs c i s t n) :
    |∫ x, bit (E i) x * t.test x ∂law| ≤ ((Fintype.card I : ℝ) * 14) * (side n : ℝ)⁻¹ := by
  classical
  let A (j : I) := ∫ x, bit (E j) x * delta (c j) n x ∂law
  let B (j : I) := ∫ x, bit (E j) x * Task.cost (c j n).2 x ∂law
  have ha : ∑ j, A j = 0 := annihilate hm he n hr.1
  have hb : ∑ j, B j = ∫ x, bit (E i) x * t.test x ∂law := by
    rw [Finset.sum_eq_single i]
    · simp only [B,hr.2.1]
    · intro j _ hj
      simp [B,hr.2.2 j hj]
    · simp
  have h : |∑ j, (A j - B j)| ≤ ∑ _j : I, 14 * (side n : ℝ)⁻¹ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => moment_diff (hm j) (c j) n)
  rw [Finset.sum_sub_distrib, ha, hb, zero_sub, abs_neg] at h
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using h

theorem rigidity (hc : Universal c) {s b} (hm : ∀ i, MeasurableSet (E i))
    (he : Equation s c E b) (i : I) :
    ∃ a : ℝ, (a = 0 ∨ a = 1) ∧ ∀ᵐ x ∂law, bit (E i) x = a := by
  refine constant_bit (hm i) (fun t => ?_)
  by_contra h
  have hl := (rate_lim ((Fintype.card I : ℝ)*14)).eventually
    (gt_mem_nhds (abs_pos.mpr h))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hl
  obtain ⟨n,hn,hr⟩ := hc i s t N
  exact (not_lt_of_ge (test_bound hm he hr)) (hN n hn)

theorem translated_bit {E : Set Space} {a : ℝ} (c : Plan)
    (h : ∀ᵐ x ∂law, bit E x = a) : ∀ᵐ x ∂law, bit E ((back c).limit x) = a :=
  (back c).limit_mp.quasiMeasurePreserving.ae (p := fun x => bit E x = a) h

theorem no_unit (hc : Universal c) (hm : ∀ i, MeasurableSet (E i)) :
    ¬ Equation true c E 1 := by
  intro he
  choose a ha ha' using rigidity hc hm he
  have ht := ae_all_iff.mpr fun i => translated_bit (c i) (ha' i)
  obtain ⟨x, hx, h₁, h₂⟩ := (he.and ((ae_all_iff.mpr ha').and ht)).exists
  have heq (i : I) : inc true (c i) (E i) x = a i + a i := by
    simp [inc,sgn,h₁ i,h₂ i]
  simp_rw [heq] at hx
  by_cases hz : ∀ i, a i = 0
  · simp [hz] at hx
  push_neg at hz
  obtain ⟨i,hi⟩ := hz
  have hn (j : I) (_ : j ∈ Finset.univ) : 0 ≤ a j + a j := by
    rcases ha j with hj|hj <;> norm_num [hj]
  have hb := Finset.single_le_sum hn (Finset.mem_univ i)
  rw [(ha i).resolve_left hi,hx] at hb
  norm_num at hb

end Matching

#print axioms Matching.adjoint
#print axioms Matching.inc_int
#print axioms Matching.adjoint_delta
#print axioms Matching.annihilate
#print axioms Matching.test_bound
#print axioms Matching.rigidity
#print axioms Matching.translated_bit
#print axioms Matching.no_unit
