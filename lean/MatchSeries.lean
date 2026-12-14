import MatchIncidence
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! Passing to infinitely many generators. The common exceptional set
matters: the bound multiplies by the degree, not by the size of the
finite truncation. All sums are unordered. -/
variable {I : Type*} {c : I → Plan} {E : I → Set Space} {b : ℝ}

def Degree (c : I → Plan) (E : I → Set Space) (b : ℝ) : Prop :=
  ∀ᵐ x ∂law, HasSum (fun i => inc true (c i) (E i) x) b

def partialInc (c : I → Plan) (E : I → Set Space) (A : Finset I) (x : Space) :=
  ∑ i ∈ A, inc true (c i) (E i) x

theorem inc_out (p : Plan) (D : Set Space) (x : Space) :
    bit D x ≤ inc true p D x := by
  simp only [inc, sgn, if_true, one_mul]
  exact le_add_of_nonneg_left (bit_nn _ _)

theorem inc_nn (p : Plan) (D : Set Space) (x : Space) :
    0 ≤ inc true p D x := (bit_nn _ _).trans (inc_out _ _ _)

theorem inc_cap {x : Space} (hx : HasSum (fun i => inc true (c i) (E i) x) b)
    (A : Finset I) : partialInc c E A x ≤ b := by
  exact (hx.summable.sum_le_tsum A (fun _ _ => inc_nn _ _ _)).trans_eq hx.tsum_eq

theorem bit_cap {x : Space} (hx : HasSum (fun i => inc true (c i) (E i) x) b)
    (A : Finset I) : (∑ i ∈ A, bit (E i) x) ≤ b :=
  (Finset.sum_le_sum (fun i _ => inc_out (c i) (E i) x)).trans (inc_cap hx A)

theorem total_zero [Countable I] (hm : ∀ i, MeasurableSet (E i))
    (he : Degree c E b) (n) (hs : ∀ j, (c j n).1 = true) :
    HasSum (fun i => ∫ x, bit (E i) x * delta (c i) n x ∂law) 0 := by
  let F (A : Finset I) (x : Space) := ∑ i ∈ A, inc true (c i) (E i) x * H n x
  have hF (A) : Integrable (F A) law :=
    integrable_finset_sum _ (fun i _ => inc_int (hm i) true (c i) n)
  have hl : Tendsto (fun A => ∫ x, F A x ∂law) atTop (𝓝 (∫ x, b * H n x ∂law)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => b * |H n x|) (Eventually.of_forall (fun A => (hF A).aestronglyMeasurable))
      (Eventually.of_forall (fun A => ?_)) ((H_int n).abs.const_mul b) ?_
    · filter_upwards [he] with x hx
      have hp : 0 ≤ partialInc c E A x := Finset.sum_nonneg (fun _ _ => inc_nn _ _ _)
      unfold partialInc at hp
      unfold F
      rw [← Finset.sum_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_right (inc_cap hx A) (abs_nonneg _)
    · filter_upwards [he] with x hx
      simp only [F,← Finset.sum_mul]
      exact hx.mul_const (H n x)
  rw [integral_const_mul, H_zero, mul_zero] at hl
  have eq (A : Finset I) : (∫ x, F A x ∂law) =
      ∑ i ∈ A, ∫ x, bit (E i) x * delta (c i) n x ∂law := by
    unfold F
    rw [integral_finset_sum _ (fun i _ => inc_int (hm i) true (c i) n)]
    exact Finset.sum_congr rfl fun i _ => (adjoint_delta (hm i) true (c i) n (hs i)).symm
  simp_rw [eq] at hl
  exact hl

theorem major_nn (n) (x) : 0 ≤ major n x :=
  add_nonneg (bit_nn _ _) (mul_nonneg (by positivity) (bit_nn _ _))

theorem truncation_bound (hm : ∀ i, MeasurableSet (E i)) (he : Degree c E b)
    (hb : 0 ≤ b) (A : Finset I) (n) :
    |(∑ i ∈ A, ∫ x, bit (E i) x * delta (c i) n x ∂law) -
      (∑ i ∈ A, ∫ x, bit (E i) x * Task.cost (c i n).2 x ∂law)| ≤
        (b * 14) * (side n : ℝ)⁻¹ := by
  have I₁ (i : I) (_ : i ∈ A) := bit_mul_int (hm i) (delta_int (c i) n)
  have I₂ (i : I) (_ : i ∈ A) := bit_mul_int (hm i) (cost_int (c i n).2)
  rw [← integral_finset_sum A I₁, ← integral_finset_sum A I₂,
      ← integral_sub (integrable_finset_sum A I₁) (integrable_finset_sum A I₂),
      ← Real.norm_eq_abs, mul_assoc]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hu : (∫ x, b * major n x ∂law) ≤ b * (14 * (side n : ℝ)⁻¹) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (major_mean n) hb
  refine le_trans ?_ hu
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
    ((major_int n).const_mul _) ?_
  filter_upwards [he] with x hx
  rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (bit_cap hx A) (major_nn n x))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i hi => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (bit_nn _ _)]
  exact mul_le_mul_of_nonneg_left (delta_bound (c i) n x) (bit_nn _ _)

theorem test_bound_all [Countable I] (hm : ∀ i, MeasurableSet (E i))
    (he : Degree c E b) (hb : 0 ≤ b) {i t n} (hr : Runs c i true t n) :
    |∫ x, bit (E i) x * t.test x ∂law| ≤ (b * 14) * (side n : ℝ)⁻¹ := by
  classical
  let z := ∫ x, bit (E i) x * t.test x ∂law
  have ht : Tendsto (fun A : Finset I => ∑ j ∈ A, ∫ x, bit (E j) x * delta (c j) n x ∂law)
      atTop (𝓝 0) := total_zero hm he n hr.1
  have hl := (ht.sub_const z).abs
  rw [zero_sub,abs_neg] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop ({i} : Finset I)] with A hA
  have h := truncation_bound hm he hb A n
  have hi : i ∈ A := (Finset.singleton_subset_iff.mp hA)
  have eq : (∑ j ∈ A, ∫ x, bit (E j) x * Task.cost (c j n).2 x ∂law) = z := by
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp only [hr.2.1,z]
    · intro j _ hj
      simp [hr.2.2 j hj]
  rw [eq] at h
  exact h

theorem rigidity_all [Countable I] (hc : Universal c)
    (hm : ∀ i, MeasurableSet (E i)) (he : Degree c E b) (i : I) :
    ∃ a : ℝ, (a = 0 ∨ a = 1) ∧ ∀ᵐ x ∂law, bit (E i) x = a := by
  have hb : 0 ≤ b := by
    obtain ⟨x,hx⟩ := he.exists
    simpa using bit_cap hx ∅
  apply constant_bit (hm i)
  intro t
  by_contra h
  have hl := (rate_lim (b*14)).eventually (gt_mem_nhds (abs_pos.mpr h))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hl
  obtain ⟨n,hn,hr⟩ := hc i true t N
  exact (not_lt_of_ge (test_bound_all hm he hb hr)) (hN n hn)

theorem no_unit_all [Countable I] (hc : Universal c)
    (hm : ∀ i, MeasurableSet (E i)) : ¬ Degree c E 1 := by
  intro he
  choose a ha hq using rigidity_all hc hm he
  have ht := ae_all_iff.mpr fun i => translated_bit (c i) (hq i)
  obtain ⟨x,hx,h₁,h₂⟩ := (he.and ((ae_all_iff.mpr hq).and ht)).exists
  have hz (i : I) : inc true (c i) (E i) x = 0 := by
    have hb := inc_cap hx {i}
    rcases ha i with e|e
    · simp [inc,h₁ i,h₂ i,e]
    · norm_num [partialInc,inc,sgn,h₁ i,h₂ i,e] at hb
  have hh : HasSum (fun i => inc true (c i) (E i) x) 0 := by
    simp only [hz]
    exact hasSum_zero
  exact one_ne_zero (hx.unique hh)

end Matching

#print axioms Matching.inc_out
#print axioms Matching.inc_nn
#print axioms Matching.inc_cap
#print axioms Matching.bit_cap
#print axioms Matching.total_zero
#print axioms Matching.major_nn
#print axioms Matching.truncation_bound
#print axioms Matching.test_bound_all
#print axioms Matching.rigidity_all
#print axioms Matching.no_unit_all
