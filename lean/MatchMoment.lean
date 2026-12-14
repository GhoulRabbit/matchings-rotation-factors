import MatchLimit
import MatchBalance
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! The n-th height tests the signed incidence equation.
At a wall the increment has error at most one, unless a later wall
moves this coordinate again. The latter exceptional set is much smaller. -/

def H (n : ℕ) (x : Space) : ℝ := height (x n)

theorem H_meas (n) : Measurable (H n) :=
  (Measurable.of_discrete (f := @height n)).comp (measurable_pi_apply n)

theorem H_int (n) : Integrable (H n) law := by
  refine (integrable_const (side n : ℝ)).mono' (H_meas n).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (height_le (x n))

theorem changeVar {f : Space → Space} (hf : MeasurePreserving f law law)
    {g : Space → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂law) = ∫ x, g x ∂law := by
  rw [← integral_map hf.aemeasurable hg.aestronglyMeasurable, hf.map_eq]

theorem H_zero (n) : (∫ x, H n x ∂law) = 0 := by
  let p : Equiv.Perm Space := ⟨reflect n, reflect n, reflect_twice n, reflect_twice n⟩
  have hp : MeasurePreserving (reflect n) law law :=
    mp_of_res p (n+1) (fun _ h => reflect_res h) (fun _ h => reflect_res h)
  have h := changeVar hp (H_meas n)
  have e : ∀ x, H n (reflect n x) = - H n x := fun x => by
    simp only [H, reflect_at, height_flip]
  simp_rw [e, integral_neg] at h
  linarith

def delta (c : Plan) (n : ℕ) (x : Space) :=
  H n ((forth c).limit x) + sgn (c n).1 * H n x

theorem delta_int (c) (n) : Integrable (delta c n) law :=
  ((MeasurePreserving.integrable_comp (forth c).limit_mp
    (H_meas n).aestronglyMeasurable).mpr (H_int n)).add ((H_int n).const_mul _)

theorem limit_digit (c : Plan) {n : ℕ} {x : Space} (h : x ∉ danger (n+1)) :
    (forth c).limit x n = step (c n).1 (c n).2 x n := by
  have e := front_eq.mp ((forth c).fixed h) n (Nat.lt_succ_self n)
  change (forth c).limit x n = stage c (n+1) x n at e
  rwa [stage, Equiv.trans_apply, far c le_rfl] at e

theorem delta_good (c : Plan) {n : ℕ} {x : Space} (h : x ∉ danger n) :
    delta c n x = Task.cost (c n).2 x := by
  have h' : x ∉ danger (n+1) := fun h' => h (danger_mono (Nat.le_succ n) h')
  unfold delta H
  rw [limit_digit c h', step_inside _ _ _ (no_wall h le_rfl)]

theorem bit_nn (E : Set Space) (x : Space) : 0 ≤ bit E x := by
  rcases bit_eq E x with he|he <;> simp [he]

def major (n : ℕ) (x : Space) :=
  bit (face n) x + (3 * (side n : ℝ)) * bit (danger (n+1)) x

theorem delta_bound (c : Plan) (n) (x) :
    |delta c n x - Task.cost (c n).2 x| ≤ major n x := by
  unfold major delta H
  by_cases h : x ∈ danger (n+1)
  · have hb : bit (danger (n+1)) x = 1 := by simp [bit,h]
    rw [hb,mul_one]
    have hc := abs_le.mp (Task.cost_le (c n).2 x)
    have hx := abs_le.mp (height_le (x n))
    have hy := abs_le.mp (height_le ((forth c).limit x n))
    have hn := side_bound n
    have hp := bit_nn (face n) x
    cases e : (c n).1 <;> simp only [sgn, Bool.false_eq_true, if_false, if_true] <;>
      apply abs_le.mpr <;> constructor <;> linarith
  · rw [limit_digit c h]
    have hb : bit (danger (n+1)) x = 0 := by simp [bit,h]
    rw [hb, mul_zero, add_zero]
    by_cases hw : wall (x n)
    · have he : bit (face n) x = 1 := by simp [bit,face,hw]
      rw [he]
      exact step_bound _ _ _
    · rw [step_inside _ _ _ hw,sub_self,abs_zero]
      exact bit_nn _ _

theorem major_int (n) : Integrable (major n) law :=
  (bit_int (face_meas n)).add ((bit_int (danger_meas (n+1))).const_mul _)

theorem major_mean (n) : (∫ x, major n x ∂law) ≤ 14 * (side n : ℝ)⁻¹ := by
  unfold major
  rw [integral_add (bit_int (face_meas n)) ((bit_int (danger_meas (n+1))).const_mul _),
    integral_const_mul, bit, bit, integral_indicator_one (face_meas n),
    integral_indicator_one (danger_meas (n+1))]
  refine le_trans (add_le_add (face_size n)
    (mul_le_mul_of_nonneg_left (danger_size (n+1)) (by positivity))) ?_
  rw [side_succ, Nat.cast_pow]
  have hn := side_bound n
  have hpos : (0:ℝ) < side n := by linarith
  generalize (side n : ℝ) = z at *
  field_simp
  apply (div_le_div_iff₀ (by positivity) hpos).mpr
  linarith [mul_nonneg (show 0 ≤ z^3 by positivity) (show 0 ≤ z - 1 by linarith)]

theorem bit_mul_int {E : Set Space} (h : MeasurableSet E)
    {g : Space → ℝ} (hg : Integrable g law) :
    Integrable (fun x => bit E x * g x) law :=
  hg.bdd_mul (bit_meas h).aestronglyMeasurable
    ⟨1, fun x => (Real.norm_eq_abs _).trans_le (bit_norm E x)⟩

theorem cost_int {n} (t : Task n) : Integrable (Task.cost t) law := by
  refine (integrable_const (1:ℝ)).mono' (Task.cost_meas t).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (Task.cost_le t x)

theorem moment_diff {E : Set Space} (h : MeasurableSet E) (c : Plan) (n) :
    |(∫ x, bit E x * delta c n x ∂law) - (∫ x, bit E x * Task.cost (c n).2 x ∂law)| ≤
    14 * (side n : ℝ)⁻¹ := by
  rw [← integral_sub (bit_mul_int h (delta_int c n)) (bit_mul_int h (cost_int _)),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (major_mean n))
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
    (major_int n) (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (bit_norm E x)).trans (delta_bound c n x)

end Matching

#print axioms Matching.H_meas
#print axioms Matching.H_int
#print axioms Matching.changeVar
#print axioms Matching.H_zero
#print axioms Matching.delta_int
#print axioms Matching.limit_digit
#print axioms Matching.delta_good
#print axioms Matching.bit_nn
#print axioms Matching.delta_bound
#print axioms Matching.major_int
#print axioms Matching.major_mean
#print axioms Matching.bit_mul_int
#print axioms Matching.cost_int
#print axioms Matching.moment_diff
