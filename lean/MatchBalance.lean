import MatchTurn
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-- Equal prefix-cell masses characterize the independent uniform law. -/
theorem uniform_ext (ν : Measure Space) [IsProbabilityMeasure ν]
    (eq : ∀ n, ∀ a b : Front n, ν (cell a) = ν (cell b)) : ν = law := by
  apply law_unique 0
  intro n _ a
  have norm (μ : Measure Space) [IsProbabilityMeasure μ]
      (e : ∀ b : Front n, μ (cell b) = μ (cell a)) :
      (Fintype.card (Front n) : ℝ≥0∞) * μ (cell a) = 1 := by
    have tot (t : Finset (Front n)) : ∑ b ∈ t, μ (cell b) = μ (front n ⁻¹' ↑t) :=
      sum_measure_preimage_singleton t (f := front n) (fun b _ => cell_meas b)
    have h := tot Finset.univ
    rw [Finset.sum_congr rfl (fun b _ => e b)] at h
    simpa [nsmul_eq_mul] using h
  apply (ENNReal.mul_right_inj (a := (Fintype.card (Front n) : ℝ≥0∞)) (by exact_mod_cast Fintype.card_ne_zero (α := Front n))
    (ENNReal.natCast_ne_top _)).mp
  rw [norm ν (fun b => eq n b a),norm law (fun b => by rw [mass,mass])]

def bit (E : Set Space) : Space → ℝ := E.indicator 1

theorem bit_eq (E : Set Space) (x : Space) : bit E x = 0 ∨ bit E x = 1 := by
  by_cases h : x ∈ E <;> simp [bit,h]

theorem bit_norm (E : Set Space) (x : Space) : |bit E x| ≤ 1 := by
  rcases bit_eq E x with h | h <;> simp [h]

theorem bit_meas {E : Set Space} (h : MeasurableSet E) : Measurable (bit E) :=
  measurable_const.indicator h

theorem bit_int {E : Set Space} (h : MeasurableSet E) :
    Integrable (bit E) law := (integrable_const (1:ℝ)).indicator h

theorem bit_test (E : Set Space) (t : Probe) (x : Space) :
    bit E x * t.test x = bit (cell t.a ∩ E) x - bit (cell t.b ∩ E) x := by
  by_cases he : x ∈ E
  · by_cases ha : front t.k x = t.a
    · simp [bit,he,Probe.test,Probe.value,cell,ha,t.ne]
    · by_cases hb : front t.k x = t.b
      · simp [bit,he,Probe.test,Probe.value,cell,hb,t.ne.symm]
      · simp [bit,he,Probe.test,Probe.value,cell,ha,hb]
  · simp [bit,he]

theorem test_measure {E : Set Space} (h : MeasurableSet E) (t : Probe) :
    (∫ x, bit E x * t.test x ∂law) =
      law.real (cell t.a ∩ E) - law.real (cell t.b ∩ E) := by
  simp_rw [bit_test]
  rw [integral_sub (bit_int ((cell_meas _).inter h)) (bit_int ((cell_meas _).inter h))]
  unfold bit
  rw [integral_indicator_one ((cell_meas _).inter h),integral_indicator_one ((cell_meas _).inter h)]

theorem zero_one {E : Set Space} (h : MeasurableSet E)
    (tests : ∀ t : Probe, (∫ x, bit E x * t.test x ∂law) = 0) :
    law E = 0 ∨ law Eᶜ = 0 := by
  by_cases h0 : law E = 0
  · exact .inl h0
  right
  let ν := (law E)⁻¹ • law.restrict E
  have hn : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)
  have he : ν = law := by
    apply uniform_ext ν
    intro n a b
    by_cases e : a = b
    · rw [e]
    have ht := tests ⟨n,a,b,e⟩
    rw [test_measure h,sub_eq_zero] at ht
    have hv : law (cell a ∩ E) = law (cell b ∩ E) :=
      (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp ht
    unfold ν
    rw [Measure.smul_apply,Measure.smul_apply,Measure.restrict_apply (cell_meas a),
        Measure.restrict_apply (cell_meas b),hv]
  have hv : ν Eᶜ = 0 := by
    unfold ν
    rw [Measure.smul_apply,Measure.restrict_apply h.compl]
    simp
  rwa [he] at hv

theorem constant_bit {E : Set Space} (h : MeasurableSet E)
    (tests : ∀ t : Probe, (∫ x, bit E x * t.test x ∂law) = 0) :
    ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ ∀ᵐ x ∂law, bit E x = b := by
  rcases zero_one h tests with h0|h1
  · refine ⟨0,Or.inl rfl,?_⟩
    have hi : ∀ᵐ x ∂law, x ∉ E := by simpa only [ae_iff,not_not,Set.setOf_mem_eq] using h0
    filter_upwards [hi] with x hx using by simp [bit,hx]
  · refine ⟨1,Or.inr rfl,?_⟩
    have hi : ∀ᵐ x ∂law, x ∈ E := ae_iff.mpr h1
    filter_upwards [hi] with x hx using by simp [bit,hx]

end Matching

#print axioms Matching.uniform_ext
#print axioms Matching.bit_eq
#print axioms Matching.bit_norm
#print axioms Matching.bit_meas
#print axioms Matching.bit_int
#print axioms Matching.bit_test
#print axioms Matching.test_measure
#print axioms Matching.zero_one
#print axioms Matching.constant_bit
